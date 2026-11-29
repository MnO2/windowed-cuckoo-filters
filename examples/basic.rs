//! A tour of the API.
//!
//! ```text
//! cargo run --release --example basic
//! ```

use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};

fn main() {
    // One million keys at a false-positive rate of at most 0.1%.
    let n = 1_000_000u64;
    let mut filter = WindowedCuckooFilter::with_false_positive_rate(n as usize, 0.001);
    println!(
        "{} slots of {} bits ({}-bit fingerprints): {:.2} bits per key, {:.1} MiB",
        filter.slots(),
        filter.slot_bits(),
        filter.fingerprint_bits(),
        (filter.slots() * filter.slot_bits() as usize) as f64 / n as f64,
        filter.memory_bytes() as f64 / (1 << 20) as f64
    );

    // Any `Hash` type works as a key.
    for id in 0..n {
        filter.insert(&id).expect("sized for n keys");
    }
    assert!(filter.contains(&123_456u64));

    // No false negatives; false positives at the configured rate.
    let probes = 5_000_000u64;
    let false_positives = (n..n + probes).filter(|id| filter.contains(id)).count();
    println!(
        "false-positive rate: {:.4}% measured, {:.4}% bound",
        100.0 * false_positives as f64 / probes as f64,
        100.0 * filter.false_positive_rate()
    );

    // Deletion (only of keys that were inserted).
    assert!(filter.remove(&123_456u64));
    println!("after removal: len = {}", filter.len());

    // Batch lookups prefetch and are the fast path for big filters.
    let queries: Vec<u64> = (0..1_000).map(|i| i * 2_003).collect();
    let mut answers = vec![false; queries.len()];
    filter.contains_batch(&queries, &mut answers);
    println!(
        "batch: {} of {} queries reported present",
        answers.iter().filter(|&&a| a).count(),
        queries.len()
    );

    // If you already have good 64-bit hashes (an LSM tree usually does), skip
    // key hashing entirely.
    let mut by_hash = WindowedCuckooFilter::builder()
        .capacity(1_000)
        .fingerprint_bits(14) // 16-bit slots
        .build()
        .unwrap();
    by_hash.insert_hash(mix64(7)).unwrap();
    assert!(by_hash.contains_hash(mix64(7)));

    // Filters serialize to a self-describing byte string.
    let bytes = filter.to_bytes();
    let restored = WindowedCuckooFilter::from_bytes(&bytes).unwrap();
    assert!(restored.contains(&42u64));
    println!("serialized: {} bytes", bytes.len());

    // Filling past capacity eventually fails cleanly, without losing keys.
    let mut tiny = WindowedCuckooFilter::new(100, 12);
    let mut inserted = 0u64;
    while tiny.insert(&inserted).is_ok() {
        inserted += 1;
    }
    assert!((0..inserted).all(|key| tiny.contains(&key)));
    println!(
        "a filter sized for 100 keys took {inserted} before reporting FilterFull (load {:.3})",
        tiny.load_factor()
    );
}
