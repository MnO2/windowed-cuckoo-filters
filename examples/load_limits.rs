//! Measures the load at which insertions first fail, for different table
//! sizes, window sizes and eviction budgets.
//!
//! ```text
//! cargo run --release --example load_limits            # up to 2^24 slots, several minutes
//! cargo run --release --example load_limits -- --quick # up to 2^16 slots, seconds
//! ```
//!
//! Every table is filled with random keys until the first insertion fails,
//! and the load at that point is recorded; each line reports the minimum,
//! mean and maximum over a number of seeds.
//!
//! This is the experiment behind the default `max_load` values: the defaults
//! must sit safely below the first-failure loads printed here. The results
//! are discussed in `docs/design.md`.

use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};

fn first_failure_load(slots: usize, l: u32, k: u32, max_kicks: u32, seed: u64) -> f64 {
    let mut filter = WindowedCuckooFilter::builder()
        .slots(slots)
        .window_size(l)
        .fingerprint_bits(k)
        .max_kicks(max_kicks)
        .seed(seed)
        .build()
        .unwrap();
    let mut key = seed << 40;
    loop {
        key += 1;
        if filter.insert_hash(mix64(key)).is_err() {
            return filter.load_factor();
        }
    }
}

fn main() {
    let quick = std::env::args().any(|a| a == "--quick");
    let sizes: &[usize] = if quick {
        &[1 << 8, 1 << 12, 1 << 16]
    } else {
        &[
            1 << 6,
            1 << 8,
            1 << 10,
            1 << 12,
            1 << 14,
            1 << 16,
            1 << 20,
            1 << 24,
        ]
    };
    println!(
        "{:>2} {:>3} {:>9} {:>9} {:>5}   first-failure load (min / mean / max)",
        "l", "k", "slots", "max_kicks", "runs"
    );
    for &l in &[2u32, 4] {
        for &k in &[8u32, 14] {
            for &slots in sizes {
                for &max_kicks in &[500u32, 2_000, 10_000] {
                    let runs = (1usize << 22) / slots;
                    let runs = runs.clamp(3, 200);
                    let loads: Vec<f64> = (0..runs as u64)
                        .map(|seed| first_failure_load(slots, l, k, max_kicks, seed + 1))
                        .collect();
                    let min = loads.iter().cloned().fold(f64::INFINITY, f64::min);
                    let max = loads.iter().cloned().fold(0.0, f64::max);
                    let mean = loads.iter().sum::<f64>() / loads.len() as f64;
                    println!(
                        "{l:>2} {k:>3} {slots:>9} {max_kicks:>9} {runs:>5}   {min:.4} / {mean:.4} / {max:.4}"
                    );
                }
            }
        }
    }
}
