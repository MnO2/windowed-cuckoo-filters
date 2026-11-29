//! Differential test against the verified Lean model.
//!
//! The correctness theorems in `lean/WindowedCuckoo` are about a model of the
//! algorithm, not about this crate's code. This test ties the two together:
//! it replays random operation traces through the real filter and through
//! `wcf-model` (the Lean model compiled to a native executable) and requires
//! that after *every* operation both agree on the result, the number of
//! stored keys, the state of the eviction generator, the overflow count, and
//! a digest of the whole table, and at the end on every single slot.
//!
//! Build the model first:
//!
//! ```text
//! (cd lean && lake build)
//! cargo test --release --test lean_differential
//! ```
//!
//! If the executable is missing the test is skipped (it passes with a
//! notice), unless `WCF_REQUIRE_LEAN_MODEL=1` is set. `WCF_LEAN_MODEL` may
//! point to the executable explicitly.

use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};

fn model_path() -> Option<PathBuf> {
    let path = match std::env::var_os("WCF_LEAN_MODEL") {
        Some(path) => PathBuf::from(path),
        None => PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/.lake/build/bin/wcf-model"),
    };
    if path.is_file() {
        return Some(path);
    }
    if std::env::var_os("WCF_REQUIRE_LEAN_MODEL").is_some() {
        panic!("Lean model executable not found at {}", path.display());
    }
    eprintln!(
        "SKIPPED: Lean model executable not found at {} (run `lake build` in lean/)",
        path.display()
    );
    None
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        mix64(self.0)
    }
    fn below(&mut self, n: u64) -> u64 {
        ((self.next() >> 32) * n) >> 32
    }
}

fn digest(filter: &WindowedCuckooFilter) -> u64 {
    (0..filter.slots()).fold(0xcbf2_9ce4_8422_2325u64, |acc, i| {
        (acc ^ filter.debug_raw_slot(i) as u64).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

struct Shape {
    l: u32,
    k: u32,
    slots: usize,
    max_kicks: u32,
    ops: usize,
}

/// Generates a trace for `shape`, runs it through the Rust filter, and
/// returns the trace text, the expected model output, and how many inserts
/// failed and how many overflow copies were ever created.
fn make_trace(shape: &Shape, seed: u64) -> (String, String, usize, usize) {
    let mut filter = WindowedCuckooFilter::builder()
        .slots(shape.slots)
        .window_size(shape.l)
        .fingerprint_bits(shape.k)
        .max_kicks(shape.max_kicks)
        .seed(seed)
        .build()
        .unwrap();
    let params = filter.debug_params();
    let mut trace = format!(
        "{} {} {} {} {} {}\n",
        params.slots,
        params.window_size,
        params.fingerprint_bits,
        params.max_kicks,
        params.offset_seed,
        params.rng_state
    );
    let mut expected = String::new();
    let mut rng = Rng(seed ^ 0x5EED);
    // Small universe: duplicates, removals of present keys, full tables and
    // saturated fingerprints all occur.
    let universe = (shape.slots as u64 * 5 / 4).max(6);
    let mut failed_inserts = 0;
    let mut overflow_created = 0;
    for _ in 0..shape.ops {
        // One "popular" key in eight operations, to drive it into overflow.
        let key = if rng.below(8) == 0 {
            0
        } else {
            rng.below(universe)
        };
        let hash = mix64(key ^ (seed << 20));
        let before = filter.debug_overflow().iter().map(|e| e.2).sum::<u32>();
        let (op, result) = match rng.below(10) {
            0..=5 => {
                let ok = filter.insert_hash(hash).is_ok();
                failed_inserts += !ok as usize;
                ('i', ok)
            }
            6..=7 => ('d', filter.remove_hash(hash)),
            _ => ('c', filter.contains_hash(hash)),
        };
        let overflow = filter.debug_overflow().iter().map(|e| e.2).sum::<u32>();
        overflow_created += (overflow > before) as usize;
        writeln!(trace, "{op} {hash}").unwrap();
        writeln!(
            expected,
            "{} {} {} {} {}",
            result as u8,
            filter.len(),
            filter.debug_params().rng_state,
            digest(&filter),
            overflow
        )
        .unwrap();
    }
    expected.push_str("final");
    for i in 0..filter.slots() {
        write!(expected, " {}", filter.debug_raw_slot(i)).unwrap();
    }
    expected.push_str("\noverflow");
    for (window, fp, count) in filter.debug_overflow() {
        for _ in 0..count {
            write!(expected, " {window}:{fp}").unwrap();
        }
    }
    expected.push('\n');
    (trace, expected, failed_inserts, overflow_created)
}

#[test]
fn rust_filter_matches_lean_model() {
    let Some(model) = model_path() else {
        return;
    };
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let mut shapes = Vec::new();
    for &(l, k) in &[
        (2u32, 4u32),
        (2, 8),
        (2, 14),
        (2, 26),
        (2, 28),
        (4, 4),
        (4, 8),
        (4, 13),
        (4, 14),
        (4, 27),
    ] {
        for &(slots, max_kicks, ops) in &[
            (l as usize + 1, 20u32, 600usize),
            (11, 0, 800),
            (64, 7, 3000),
            (331, 60, 6000),
        ] {
            shapes.push(Shape {
                l,
                k,
                slots,
                max_kicks,
                ops,
            });
        }
    }
    // A few long, heavily loaded runs with the default eviction budget.
    for &(l, k) in &[(2u32, 10u32), (4, 9)] {
        shapes.push(Shape {
            l,
            k,
            slots: 2000,
            max_kicks: 2000,
            ops: 6_000,
        });
    }

    let mut total_ops = 0;
    let mut total_failed = 0;
    let mut total_overflow = 0;
    for (index, shape) in shapes.iter().enumerate() {
        let seed = 0xC0FFEE + index as u64;
        let (trace, expected, failed, overflow) = make_trace(shape, seed);
        total_ops += shape.ops;
        total_failed += failed;
        total_overflow += overflow;
        let path = dir.join(format!("wcf-trace-{index}.txt"));
        std::fs::write(&path, &trace).unwrap();
        let output = Command::new(&model)
            .arg(&path)
            .output()
            .expect("failed to run the Lean model");
        assert!(
            output.status.success(),
            "model failed on shape {index}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let actual = String::from_utf8(output.stdout).unwrap();
        if actual != expected {
            let line = actual
                .lines()
                .zip(expected.lines())
                .position(|(a, e)| a != e)
                .unwrap_or_else(|| actual.lines().count().min(expected.lines().count()));
            panic!(
                "Rust and Lean diverge on shape {index} (l={} k={} slots={} max_kicks={} seed={seed}) \
                 at output line {line}:\n  op:    {}\n  rust:  {}\n  lean:  {}\n  trace: {}",
                shape.l,
                shape.k,
                shape.slots,
                shape.max_kicks,
                trace.lines().nth(line + 1).unwrap_or("<end>"),
                expected.lines().nth(line).unwrap_or("<missing>"),
                actual.lines().nth(line).unwrap_or("<missing>"),
                path.display()
            );
        }
        let _ = std::fs::remove_file(&path);
    }
    // The traces must actually exercise the interesting paths.
    assert!(total_failed > 1000, "only {total_failed} failed inserts");
    assert!(
        total_overflow > 100,
        "only {total_overflow} overflow inserts"
    );
    eprintln!(
        "{} shapes, {total_ops} operations ({total_failed} failed inserts, {total_overflow} overflow inserts): Rust and Lean agree",
        shapes.len()
    );
}
