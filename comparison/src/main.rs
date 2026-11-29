//! Side-by-side benchmark of `windowed-cuckoo-filter` and other Rust
//! approximate-membership filters.
//!
//! ```text
//! cargo run --release                         # 1 000 000 keys
//! cargo run --release -- 100000 10000000      # explicit key counts
//! ```
//!
//! For every key count one Markdown table is printed, with one row per
//! filter: allocated bits per key, measured false-positive rate, and million
//! operations per second (single thread) for inserting all keys, looking up
//! present keys, looking up absent keys and removing all keys.
//!
//! # Methodology
//!
//! * **Keys.** `n` distinct pseudo-random `u64` keys are inserted ("present")
//!   and `n` other distinct keys are used for negative lookups ("absent").
//!   Both sets are generated up front; key generation is never timed.
//! * **API.** Every filter is driven through its ordinary public,
//!   one-key-at-a-time API with `&u64` keys. The only exception is the row
//!   marked `batch`, which uses this crate's prefetching batch methods.
//! * **Hashing.** Every filter that lets the caller choose a hasher gets the
//!   same one, [aHash](https://crates.io/crates/ahash) with fixed seeds, so
//!   that differences in the default hash functions do not masquerade as
//!   differences between filters. `xorf` takes `u64` keys and mixes them
//!   itself. One extra row shows this crate with its own default hasher.
//! * **Sizing.** Every filter is created for exactly `n` keys in the way its
//!   documentation prescribes (a capacity, or a capacity and a target
//!   false-positive rate). If it then cannot take all `n` keys, it is rebuilt
//!   from scratch 25% larger, as a user would have to do, and the notes
//!   column says so. A row is only printed for a filter that holds all `n`
//!   keys; that every present key is found is asserted.
//! * **Two accuracy classes**, because `cuckoofilter` has a fixed
//!   fingerprint size:
//!   1. a target false-positive rate of 0.94 / 255 = 0.37%, which is what
//!      this crate reaches with 8-bit fingerprints (10-bit slots). Filters
//!      that take a target rate get exactly this value; `xorf::BinaryFuse8`
//!      has a fixed rate of about 0.39%.
//!   2. 8-bit slots, which is what `cuckoofilter` uses, compared against
//!      this crate configured with 8-bit slots.
//! * **Space** is what the filter actually allocated, taken from its own
//!   accounting method (`memory_bytes`, `memory_usage`, `num_bits`; for
//!   `xorf` the length of its fingerprint array), divided by `n`.
//! * **Timing.** `std::time::Instant` around a whole pass over the keys, with
//!   the result passed through `black_box`. For `n <= 10 000 000` the whole
//!   cycle (build, fill, look up, remove) is repeated three times and the
//!   best throughput of each operation is reported; above that it runs once.
//!   Within a cycle the two lookup passes run twice (best taken), because the
//!   first pass over a freshly filled filter is measurably slower. Lookups
//!   never include building the filter. Everything is single-threaded, and
//!   the process spins for a moment before the first measurement so that the
//!   first filter is not measured on a core that is still ramping up.
//! * **Memory.** Filters are built, measured and dropped one at a time. The
//!   two key sets take `16 n` bytes; `xorf`'s construction transiently needs
//!   roughly another `25 n` bytes.
//!
//! What this does not measure: string or other variable-length keys (where
//! hashing dominates), concurrent access, and mixed workloads.

use std::hash::BuildHasher;
use std::hint::black_box;
use std::time::{Duration, Instant};

use ahash::RandomState;
use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};
use xorf::Filter as _;

/// The false-positive rate of this crate with 8-bit fingerprints at its
/// design load, and the target given to the filters that accept one.
const TARGET_FPR: f64 = 0.94 / 255.0;

/// Lookup passes per cycle; the best one counts.
const LOOKUP_PASSES: usize = 2;

/// Above this many keys the build-fill-lookup-remove cycle runs only once.
const REPEAT_BELOW: usize = 10_000_000;

/// Chunk size for the batch-API row.
const BATCH: usize = 1024;

/// How long to keep the CPU busy before the first measurement.
const WARM_UP: Duration = Duration::from_millis(500);

/// The hasher shared by every filter that accepts one.
fn ahash() -> RandomState {
    RandomState::with_seeds(
        0x243F_6A88_85A3_08D3,
        0x1319_8A2E_0370_7344,
        0xA409_3822_299F_31D0,
        0x082E_FA98_EC4E_6C89,
    )
}

/// Inserts all keys into a filter; `Err` says why it could not take them.
type Fill<F> = Box<dyn Fn(&mut F, &[u64]) -> Result<(), String>>;
/// Counts how many of the keys a filter reports as present.
type Count<F> = Box<dyn Fn(&F, &[u64]) -> usize>;
/// Removes all keys from a filter and returns how many removals succeeded.
type Remove<F> = Box<dyn Fn(&mut F, &[u64]) -> usize>;

/// One filter under test, as a set of closures over its concrete type `F`.
///
/// The closures loop over all keys themselves, so the dynamic dispatch
/// happens once per pass, not once per key.
struct Subject<F> {
    /// Row label.
    name: String,
    /// The data structure, in a few words.
    kind: &'static str,
    /// Caveats for the notes column (hashing, API used, ...).
    notes: Vec<String>,
    /// Creates an empty filter sized for the given number of keys. Not timed.
    new: Box<dyn Fn(usize) -> F>,
    /// Inserts all keys. `Err` if the filter could not take them all.
    fill: Fill<F>,
    /// Counts how many of the keys are reported as present.
    count: Count<F>,
    /// Removes all keys and returns how many removals succeeded, if the
    /// filter supports removal.
    remove: Option<Remove<F>>,
    /// Bits of memory allocated by the filter.
    bits: Box<dyn Fn(&F) -> usize>,
}

/// One line of the result table.
struct Row {
    name: String,
    kind: &'static str,
    bits_per_key: f64,
    fpr: f64,
    insert: f64,
    hit: f64,
    miss: f64,
    remove: Option<f64>,
    notes: String,
}

/// Keeps the core busy for [`WARM_UP`], so that frequency scaling and core
/// migration have settled before anything is timed.
fn warm_up() {
    let start = Instant::now();
    let mut x = 0u64;
    while start.elapsed() < WARM_UP {
        for _ in 0..10_000 {
            x = mix64(x.wrapping_add(1));
        }
    }
    black_box(x);
}

/// Runs `f` and returns its result and the elapsed seconds.
fn timed<R>(f: impl FnOnce() -> R) -> (R, f64) {
    let start = Instant::now();
    let result = black_box(f());
    (result, start.elapsed().as_secs_f64())
}

/// Million operations per second.
fn mops(operations: usize, seconds: f64) -> f64 {
    operations as f64 / seconds / 1e6
}

/// Measures one filter. See the module documentation for the procedure.
fn measure<F>(subject: Subject<F>, present: &[u64], absent: &[u64]) -> Row {
    let n = present.len();
    let cycles = if n <= REPEAT_BELOW { 3 } else { 1 };
    let mut notes = subject.notes.clone();
    let mut capacity = n;
    'sizing: loop {
        let (mut insert, mut hit, mut miss) = (0.0f64, 0.0f64, 0.0f64);
        let mut remove = None;
        let mut bits = 0;
        let mut false_positives = 0;
        for _ in 0..cycles {
            let mut filter = (subject.new)(capacity);
            let (filled, seconds) = timed(|| (subject.fill)(&mut filter, present));
            if let Err(why) = filled {
                // Too small: start over with 25% more, as a user would.
                let larger = capacity + capacity / 4;
                assert!(
                    larger <= 4 * n,
                    "{}: still failing at {capacity} keys of capacity",
                    subject.name
                );
                notes.push(format!(
                    "sized for {capacity} keys it failed ({why}); rebuilt for {larger}"
                ));
                capacity = larger;
                continue 'sizing;
            }
            insert = insert.max(mops(n, seconds));
            bits = (subject.bits)(&filter);

            for _ in 0..LOOKUP_PASSES {
                let (hits, seconds) = timed(|| (subject.count)(&filter, present));
                assert_eq!(hits, n, "{}: false negatives", subject.name);
                hit = hit.max(mops(n, seconds));
                let (hits, seconds) = timed(|| (subject.count)(&filter, absent));
                false_positives = hits;
                miss = miss.max(mops(n, seconds));
            }

            if let Some(remove_all) = &subject.remove {
                let (removed, seconds) = timed(|| remove_all(&mut filter, present));
                if removed != n {
                    let note = format!("only {removed} of {n} removals succeeded");
                    if !notes.contains(&note) {
                        notes.push(note);
                    }
                }
                remove = Some(remove.unwrap_or(0.0f64).max(mops(n, seconds)));
            }
        }
        return Row {
            name: subject.name,
            kind: subject.kind,
            bits_per_key: bits as f64 / n as f64,
            fpr: false_positives as f64 / absent.len() as f64,
            insert,
            hit,
            miss,
            remove,
            notes: notes.join("; "),
        };
    }
}

/// This crate, with `l`-slot windows, `k`-bit fingerprints and the given
/// key hasher, driven one key at a time or through the batch methods.
fn ours<S>(
    l: u32,
    k: u32,
    hasher: S,
    hasher_name: &str,
    batch: bool,
) -> Subject<WindowedCuckooFilter<S>>
where
    S: BuildHasher + Clone + 'static,
{
    let mut notes = vec![hasher_name.to_string()];
    let fill: Fill<WindowedCuckooFilter<S>>;
    let count: Count<WindowedCuckooFilter<S>>;
    if batch {
        notes.push("`insert_batch` / `contains_batch`".to_string());
        fill = Box::new(|filter, keys| {
            filter
                .insert_batch(keys)
                .map_err(|e| format!("full after {} keys", e.inserted))
        });
        count = Box::new(|filter, keys| {
            let mut out = [false; BATCH];
            let mut hits = 0;
            for chunk in keys.chunks(BATCH) {
                let out = &mut out[..chunk.len()];
                filter.contains_batch(chunk, out);
                hits += out.iter().filter(|&&present| present).count();
            }
            hits
        });
    } else {
        fill = Box::new(|filter, keys| {
            for (i, key) in keys.iter().enumerate() {
                filter
                    .insert(key)
                    .map_err(|_| format!("full after {i} keys"))?;
            }
            Ok(())
        });
        count = Box::new(|filter, keys| keys.iter().filter(|key| filter.contains(*key)).count());
    }
    Subject {
        name: format!(
            "windowed-cuckoo-filter, l={l}, k={k}{}",
            if batch { ", batch" } else { "" }
        ),
        kind: if l == 2 {
            "windowed cuckoo (2,2)"
        } else {
            "windowed cuckoo (2,4)"
        },
        notes,
        new: Box::new(move |capacity| {
            WindowedCuckooFilter::builder()
                .capacity(capacity)
                .window_size(l)
                .fingerprint_bits(k)
                .hasher(hasher.clone())
                .build()
                .expect("valid filter parameters")
        }),
        fill,
        count,
        remove: Some(Box::new(|filter, keys| {
            keys.iter().filter(|key| filter.remove(*key)).count()
        })),
        bits: Box::new(|filter| filter.memory_bytes() * 8),
    }
}

/// `fastbloom`: a classic Bloom filter, sized for the target rate.
fn fastbloom_subject() -> Subject<fastbloom::BloomFilter<RandomState>> {
    Subject {
        name: "fastbloom 0.17".to_string(),
        kind: "Bloom",
        notes: vec!["aHash".to_string(), "no removal".to_string()],
        new: Box::new(|capacity| {
            fastbloom::BloomFilter::with_false_pos(TARGET_FPR)
                .hasher(ahash())
                .expected_items(capacity)
        }),
        fill: Box::new(|filter, keys| {
            for key in keys {
                filter.insert(key);
            }
            Ok(())
        }),
        count: Box::new(|filter, keys| keys.iter().filter(|key| filter.contains(*key)).count()),
        remove: None,
        bits: Box::new(|filter| filter.num_bits()),
    }
}

/// `qfilter`: a rank-select quotient filter, sized for the target rate.
///
/// Keys are added with `insert_duplicated`, which stores one fingerprint per
/// insertion like the cuckoo filters do; its plain `insert` skips keys whose
/// fingerprint is already present, which would leave some keys unremovable.
fn qfilter_subject() -> Subject<qfilter::Filter<Box<[u8]>, RandomState>> {
    Subject {
        name: "qfilter 0.3".to_string(),
        kind: "quotient (RSQF)",
        notes: vec![
            "aHash".to_string(),
            "`insert_duplicated`".to_string(),
            "power-of-two table".to_string(),
        ],
        new: Box::new(|capacity| {
            qfilter::Filter::new_with_hasher(capacity as u64, TARGET_FPR, ahash())
                .expect("valid qfilter parameters")
        }),
        fill: Box::new(|filter, keys| {
            for (i, key) in keys.iter().enumerate() {
                filter
                    .insert_duplicated(key)
                    .map_err(|e| format!("{e} after {i} keys"))?;
            }
            Ok(())
        }),
        count: Box::new(|filter, keys| keys.iter().filter(|key| filter.contains(*key)).count()),
        remove: Some(Box::new(|filter, keys| {
            keys.iter().filter(|key| filter.remove(*key)).count()
        })),
        bits: Box::new(|filter| filter.memory_usage() * 8),
    }
}

/// `xorf::BinaryFuse8`: a static filter, built from all keys at once. The
/// "insert" column is its construction time; the filter is `None` until
/// then.
fn binary_fuse_subject() -> Subject<Option<xorf::BinaryFuse8>> {
    Subject {
        name: "xorf 0.13, BinaryFuse8".to_string(),
        kind: "binary fuse (static)",
        notes: vec![
            "hashes `u64` keys itself".to_string(),
            "immutable: insert = construction from all keys".to_string(),
        ],
        new: Box::new(|_capacity| None),
        fill: Box::new(|filter, keys| {
            *filter = Some(xorf::BinaryFuse8::try_from(keys).map_err(|e| e.to_string())?);
            Ok(())
        }),
        count: Box::new(|filter, keys| {
            let filter = filter.as_ref().expect("filter was built");
            keys.iter().filter(|key| filter.contains(key)).count()
        }),
        remove: None,
        bits: Box::new(|filter| filter.as_ref().expect("filter was built").len() * 8),
    }
}

/// `cuckoofilter`: the classic cuckoo filter with buckets of four 8-bit
/// fingerprints and a power-of-two number of buckets.
///
/// When its `add` fails it has already evicted (and lost) another key, so a
/// filter that reported `NotEnoughSpace` is discarded and rebuilt larger.
fn cuckoofilter_subject() -> Subject<cuckoofilter::CuckooFilter<ahash::AHasher>> {
    Subject {
        name: "cuckoofilter 0.5".to_string(),
        kind: "bucketed cuckoo (2,4)",
        notes: vec!["aHash".to_string(), "power-of-two table".to_string()],
        new: Box::new(cuckoofilter::CuckooFilter::with_capacity),
        fill: Box::new(|filter, keys| {
            for (i, key) in keys.iter().enumerate() {
                filter
                    .add(key)
                    .map_err(|_| format!("`NotEnoughSpace` after {i} keys, losing a stored key"))?;
            }
            Ok(())
        }),
        count: Box::new(|filter, keys| keys.iter().filter(|key| filter.contains(*key)).count()),
        remove: Some(Box::new(|filter, keys| {
            keys.iter().filter(|key| filter.delete(*key)).count()
        })),
        bits: Box::new(|filter| filter.memory_usage() * 8),
    }
}

/// Formats a rate as a percentage with about three significant digits.
fn percent(rate: f64) -> String {
    if rate >= 0.01 {
        format!("{:.2}%", rate * 100.0)
    } else {
        format!("{:.3}%", rate * 100.0)
    }
}

/// Formats `n` with thousands separators.
fn grouped(n: usize) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(digit);
    }
    out
}

fn print_table(n: usize, rows: &[Row]) {
    println!("### {} keys\n", grouped(n));
    println!(
        "| filter | kind | bits/key | FPR | insert | lookup hit | lookup miss | remove | notes |"
    );
    println!("|---|---|---:|---:|---:|---:|---:|---:|---|");
    for row in rows {
        let remove = row
            .remove
            .map_or_else(|| "n/a".to_string(), |mops| format!("{mops:.1}"));
        println!(
            "| {} | {} | {:.1} | {} | {:.1} | {:.1} | {:.1} | {} | {} |",
            row.name,
            row.kind,
            row.bits_per_key,
            percent(row.fpr),
            row.insert,
            row.hit,
            row.miss,
            remove,
            row.notes
        );
    }
    println!();
}

/// Benchmarks every filter with `n` keys and prints the table.
fn run(n: usize) {
    const PRESENT: u64 = 1 << 56;
    const ABSENT: u64 = 2 << 56;
    // `mix64` is a bijection, so distinct inputs give distinct keys and the
    // two sets are disjoint.
    let present: Vec<u64> = (0..n as u64).map(|i| mix64(i ^ PRESENT)).collect();
    let absent: Vec<u64> = (0..n as u64).map(|i| mix64(i ^ ABSENT)).collect();
    let (present, absent) = (&present[..], &absent[..]);
    let default_hasher = windowed_cuckoo_filter::DefaultHashBuilder;

    let rows = [
        // Accuracy class 1: a false-positive rate of about 0.37%.
        measure(ours(2, 8, ahash(), "aHash", false), present, absent),
        measure(
            ours(2, 8, default_hasher, "its default hasher", false),
            present,
            absent,
        ),
        measure(ours(2, 8, ahash(), "aHash", true), present, absent),
        measure(ours(4, 8, ahash(), "aHash", false), present, absent),
        measure(fastbloom_subject(), present, absent),
        measure(qfilter_subject(), present, absent),
        measure(binary_fuse_subject(), present, absent),
        // Accuracy class 2: 8-bit slots.
        measure(cuckoofilter_subject(), present, absent),
        measure(ours(4, 5, ahash(), "aHash", false), present, absent),
        measure(ours(2, 6, ahash(), "aHash", false), present, absent),
    ];
    print_table(n, &rows);
}

fn main() {
    let sizes: Vec<usize> = std::env::args()
        .skip(1)
        .map(|arg| {
            arg.replace('_', "")
                .parse()
                .unwrap_or_else(|_| panic!("not a key count: {arg}"))
        })
        .collect();
    let sizes = if sizes.is_empty() {
        vec![1_000_000]
    } else {
        sizes
    };
    println!(
        "Million operations per second, single thread. Bits per key as allocated. \
         FPR measured on as many absent keys as there are present ones.\n"
    );
    warm_up();
    for n in sizes {
        run(n);
    }
}
