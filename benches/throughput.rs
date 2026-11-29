//! Throughput benchmark (no external harness).
//!
//! ```text
//! cargo bench                       # default key counts
//! cargo bench -- 1000000 64000000   # explicit key counts
//! cargo bench -- 1000000000 l=2 k=8 # one shape only
//! cargo bench -- 1000000000 lookups # skip the single-insert and remove columns
//! ```
//!
//! For every configuration the filter is filled to its design capacity with
//! random 64-bit hashes. All numbers are million operations per second on one
//! thread; hash generation is excluded from the timings.
//!
//! * `insert`   one `insert_hash` per key
//! * `ins-bat`  `insert_hash_batch` (prefetching)
//! * `ins-key`  `insert(&u64)` through the default key hasher
//! * `pos`      `contains_hash` of present keys
//! * `neg`      `contains_hash` of absent keys
//! * `mixed`    `contains_hash`, random 50/50 mix of present and absent keys
//! * `batch`    `contains_hash_batch` on the same mix (prefetching)
//! * `pos-key`  `contains(&u64)` of present keys through the default hasher
//! * `remove`   `remove_hash` of every key

use std::hint::black_box;
use std::time::{Duration, Instant};

use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};

const CHUNK: usize = 1 << 14;
/// At most this many lookups are timed per measurement; larger filters are
/// sampled with a stride that still spans the whole key range.
const MAX_LOOKUPS: usize = 1 << 26;

#[derive(Clone, Copy)]
enum Stream {
    Present,
    Absent,
    Mixed,
}

#[inline]
fn hash_at(stream: Stream, i: u64) -> u64 {
    const PRESENT: u64 = 1 << 56;
    const ABSENT: u64 = 2 << 56;
    match stream {
        Stream::Present => mix64(i ^ PRESENT),
        Stream::Absent => mix64(i ^ ABSENT),
        Stream::Mixed => {
            if mix64(i ^ (3 << 56)) & 1 == 0 {
                mix64(i ^ PRESENT)
            } else {
                mix64(i ^ ABSENT)
            }
        }
    }
}

/// Feeds `count` hashes of `stream` (indices `0, stride, 2*stride, ..`) to
/// `f` in chunks and returns million operations per second spent inside `f`.
fn timed(count: usize, stride: usize, stream: Stream, mut f: impl FnMut(&[u64])) -> f64 {
    let mut buf = vec![0u64; CHUNK];
    let mut elapsed = Duration::ZERO;
    let mut done = 0usize;
    while done < count {
        let m = CHUNK.min(count - done);
        for (i, h) in buf[..m].iter_mut().enumerate() {
            *h = hash_at(stream, ((done + i) * stride) as u64);
        }
        let start = Instant::now();
        f(&buf[..m]);
        elapsed += start.elapsed();
        done += m;
    }
    count as f64 / elapsed.as_secs_f64() / 1e6
}

fn best_of(runs: usize, mut f: impl FnMut() -> f64) -> f64 {
    (0..runs).map(|_| f()).fold(0.0, f64::max)
}

fn bench(n: usize, l: u32, k: u32, lookups_only: bool) {
    let build = || {
        WindowedCuckooFilter::builder()
            .capacity(n)
            .window_size(l)
            .fingerprint_bits(k)
            .build()
            .unwrap()
    };
    let large = n > 200_000_000;
    // Small filters are quick to build, so take the best of three fills.
    let fills = if n > 20_000_000 { 1 } else { 3 };
    let runs = if n > 20_000_000 { 2 } else { 3 };
    let lookups = n.min(MAX_LOOKUPS);
    let stride = n / lookups;

    let mut filter = None;
    let mut insert = f64::NAN;
    if !lookups_only {
        for _ in 0..fills {
            let mut fresh = build();
            let mops = timed(n, 1, Stream::Present, |hashes| {
                for &h in hashes {
                    fresh.insert_hash(h).expect("filter full below capacity");
                }
            });
            insert = insert.max(mops);
            filter = Some(fresh);
        }
    }

    let mut insert_batch = f64::NAN;
    for _ in 0..fills {
        let mut fresh = build();
        let mops = timed(n, 1, Stream::Present, |hashes| {
            fresh
                .insert_hash_batch(hashes)
                .expect("filter full below capacity");
        });
        insert_batch = insert_batch.max(mops);
        if lookups_only {
            filter = Some(fresh);
        }
    }
    let mut filter = filter.expect("at least one fill");

    let (keyed_insert, keyed_pos) = if large {
        (f64::NAN, f64::NAN)
    } else {
        // Keyed API: u64 keys through the default hasher.
        let mut keyed = build();
        let mut keyed_insert = f64::NAN;
        for _ in 0..fills {
            keyed = build();
            let mut next_key = 0u64;
            let mops = timed(n, 1, Stream::Present, |hashes| {
                for _ in hashes {
                    keyed.insert(&next_key).expect("filter full below capacity");
                    next_key += 1;
                }
            });
            keyed_insert = keyed_insert.max(mops);
        }
        let keyed_pos = best_of(runs, || {
            let mut next_key = 0u64;
            timed(lookups, stride, Stream::Present, |hashes| {
                let mut hits = 0usize;
                for _ in hashes {
                    hits += keyed.contains(&next_key) as usize;
                    next_key += stride as u64;
                }
                assert_eq!(black_box(hits), hashes.len());
            })
        });
        (keyed_insert, keyed_pos)
    };

    let pos = best_of(runs, || {
        timed(lookups, stride, Stream::Present, |hashes| {
            let mut hits = 0usize;
            for &h in hashes {
                hits += filter.contains_hash(h) as usize;
            }
            assert_eq!(black_box(hits), hashes.len());
        })
    });
    let mut false_positives = 0usize;
    let neg = best_of(runs, || {
        false_positives = 0;
        timed(lookups, stride, Stream::Absent, |hashes| {
            let mut hits = 0usize;
            for &h in hashes {
                hits += filter.contains_hash(h) as usize;
            }
            false_positives += black_box(hits);
        })
    });
    let mixed = best_of(runs, || {
        timed(lookups, stride, Stream::Mixed, |hashes| {
            let mut hits = 0usize;
            for &h in hashes {
                hits += filter.contains_hash(h) as usize;
            }
            black_box(hits);
        })
    });
    let mut out = vec![false; CHUNK];
    let batch = best_of(runs, || {
        timed(lookups, stride, Stream::Mixed, |hashes| {
            let out = &mut out[..hashes.len()];
            filter.contains_hash_batch(hashes, out);
            black_box(&*out);
        })
    });

    let bits_per_key = filter.slots() as f64 * filter.slot_bits() as f64 / n as f64;
    let fpr = false_positives as f64 / lookups as f64;
    let load = filter.load_factor();

    let remove = if lookups_only {
        f64::NAN
    } else {
        let mops = timed(n, 1, Stream::Present, |hashes| {
            for &h in hashes {
                assert!(filter.remove_hash(h));
            }
        });
        assert!(filter.is_empty());
        mops
    };

    println!(
        "{n:>11} {l:>2} {k:>3} {bits_per_key:>6.2} {load:>6.3} {fpr:>9.2e} | {insert:>7.1} {insert_batch:>7.1} {keyed_insert:>7.1} | {pos:>7.1} {neg:>7.1} {mixed:>7.1} {batch:>7.1} {keyed_pos:>7.1} | {remove:>7.1}"
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let sizes: Vec<usize> = args
        .iter()
        .filter_map(|a| a.replace('_', "").parse().ok())
        .collect();
    let sizes = if sizes.is_empty() {
        vec![1_000_000, 100_000_000]
    } else {
        sizes
    };
    println!("million operations per second, single thread");
    println!(
        "{:>11} {:>2} {:>3} {:>6} {:>6} {:>9} | {:>7} {:>7} {:>7} | {:>7} {:>7} {:>7} {:>7} {:>7} | {:>7}",
        "keys", "l", "k", "bits/k", "load", "fpr", "insert", "ins-bat", "ins-key", "pos", "neg",
        "mixed", "batch", "pos-key", "remove"
    );
    // `l=2` / `k=8` arguments restrict the shapes that are run.
    let only = |name: &str| -> Option<u32> {
        args.iter()
            .find_map(|a| a.strip_prefix(name).and_then(|v| v.parse().ok()))
    };
    let (only_l, only_k) = (only("l="), only("k="));
    // `lookups` skips the single-insert and remove measurements (the filter
    // is filled with the batch insert), for quick lookup numbers on huge
    // filters.
    let lookups_only = args.iter().any(|a| a == "lookups");
    for &n in &sizes {
        for &(l, k) in &[(2u32, 8u32), (2, 14), (4, 8), (4, 13)] {
            if only_l.map_or(true, |x| x == l) && only_k.map_or(true, |x| x == k) {
                bench(n, l, k, lookups_only);
            }
        }
    }
}
