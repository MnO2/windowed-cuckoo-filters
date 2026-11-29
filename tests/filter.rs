//! Black-box tests of the public API.

use std::collections::hash_map::RandomState;
use std::hash::{BuildHasherDefault, Hasher};

use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};

const SHAPES: &[(u32, u32)] = &[
    (2, 6),
    (2, 8),
    (2, 14),
    (2, 20),
    (4, 4),
    (4, 8),
    (4, 13),
    (4, 21),
];

#[test]
fn no_false_negatives_and_false_positive_rate_within_bound() {
    for &(l, k) in SHAPES {
        let n = 50_000usize;
        let mut filter = WindowedCuckooFilter::builder()
            .capacity(n)
            .window_size(l)
            .fingerprint_bits(k)
            .build()
            .unwrap();
        for i in 0..n {
            filter.insert(&format!("user:{i}")).unwrap();
        }
        assert_eq!(filter.len(), n);
        for i in 0..n {
            assert!(filter.contains(&format!("user:{i}")), "l={l} k={k} i={i}");
        }
        let probes = 400_000usize;
        let false_positives = (0..probes)
            .filter(|i| filter.contains(&format!("other:{i}")))
            .count();
        let bound = filter.false_positive_rate();
        let measured = false_positives as f64 / probes as f64;
        // The bound holds in expectation; allow for sampling noise.
        let slack = 4.0 * (bound / probes as f64).sqrt() + 1e-9;
        assert!(
            measured <= bound + slack,
            "l={l} k={k}: measured {measured:e} > bound {bound:e}"
        );
        // And it is tight: the measured rate is not far below it either.
        if bound * probes as f64 > 200.0 {
            assert!(
                measured >= 0.8 * bound,
                "l={l} k={k}: measured {measured:e} is suspiciously far below {bound:e}"
            );
        }
    }
}

#[test]
fn removal_keeps_all_other_keys() {
    for &(l, k) in SHAPES {
        let n = 20_000u64;
        let mut filter = WindowedCuckooFilter::builder()
            .capacity(n as usize)
            .window_size(l)
            .fingerprint_bits(k)
            .build()
            .unwrap();
        for key in 0..n {
            filter.insert(&key).unwrap();
        }
        for key in (0..n).filter(|key| key % 2 == 1) {
            assert!(filter.remove(&key), "l={l} k={k} key={key}");
        }
        assert_eq!(filter.len() as u64, n / 2);
        for key in (0..n).filter(|key| key % 2 == 0) {
            assert!(filter.contains(&key), "l={l} k={k} key={key}");
        }
        let still_reported = (0..n)
            .filter(|key| key % 2 == 1 && filter.contains(key))
            .count() as f64;
        let expected = filter.false_positive_rate() * (n / 2) as f64;
        assert!(
            still_reported <= 2.0 * expected + 10.0,
            "l={l} k={k}: {still_reported} removed keys still reported, expected ~{expected}"
        );
        // Freed slots are reusable.
        for key in n..n + n / 2 {
            filter.insert(&key).unwrap();
        }
        for key in (0..n).filter(|key| key % 2 == 0).chain(n..n + n / 2) {
            assert!(filter.contains(&key));
        }
    }
}

#[test]
fn any_capacity_works_and_space_matches_the_paper() {
    for &n in &[
        0usize, 1, 2, 3, 7, 10, 100, 1_000, 12_345, 100_003, 1_000_000,
    ] {
        for &(l, k) in &[(2u32, 10u32), (4, 9)] {
            let mut filter = WindowedCuckooFilter::builder()
                .capacity(n)
                .window_size(l)
                .fingerprint_bits(k)
                .build()
                .unwrap();
            assert_eq!(filter.capacity(), n);
            for key in 0..n as u64 {
                filter.insert_hash(mix64(key)).unwrap();
            }
            for key in 0..n as u64 {
                assert!(filter.contains_hash(mix64(key)));
            }
            if n >= 100_000 {
                // 1.06 * (k + 2) bits per key for windows of two slots (plus
                // the O(sqrt n) slack), 1.03 * (k + 3) for windows of four.
                let bits_per_key = (filter.slots() * filter.slot_bits() as usize) as f64 / n as f64;
                let (load, tag_bits) = if l == 2 { (0.94, 2) } else { (0.975, 3) };
                let ideal = (k + tag_bits) as f64 / load;
                assert!(
                    bits_per_key >= ideal && bits_per_key <= ideal * 1.01,
                    "n={n} l={l}: {bits_per_key} bits per key, ideal {ideal}"
                );
            }
        }
    }
}

#[test]
fn design_capacity_is_reachable() {
    for &(l, k) in &[(2u32, 7u32), (2, 12), (4, 5), (4, 12)] {
        for &n in &[10usize, 300, 5_000, 80_000] {
            for seed in 0..(400_000 / n).clamp(3, 300) as u64 {
                let mut filter = WindowedCuckooFilter::builder()
                    .capacity(n)
                    .window_size(l)
                    .fingerprint_bits(k)
                    .seed(seed)
                    .build()
                    .unwrap();
                for key in 0..n as u64 {
                    filter
                        .insert(&(key, seed))
                        .unwrap_or_else(|_| panic!("l={l} k={k} n={n} seed={seed} full at {key}"));
                }
            }
        }
    }
}

#[test]
fn batch_operations_agree_with_single_ones() {
    for &(l, k) in &[(2u32, 9u32), (4, 14)] {
        let n = 30_000usize;
        let keys: Vec<u64> = (0..n as u64).map(|i| i * 7 + 1).collect();
        let build = || {
            WindowedCuckooFilter::builder()
                .capacity(n)
                .window_size(l)
                .fingerprint_bits(k)
                .build()
                .unwrap()
        };
        let mut single = build();
        for key in &keys {
            single.insert(key).unwrap();
        }
        let mut batched = build();
        batched.insert_batch(&keys).unwrap();
        // Same keys in the same order: the two filters are identical.
        assert_eq!(single.to_bytes(), batched.to_bytes());

        let queries: Vec<u64> = (0..2 * n as u64 + 77).map(|i| i * 7 / 2).collect();
        let mut out = vec![false; queries.len()];
        batched.contains_batch(&queries, &mut out);
        for (query, &answer) in queries.iter().zip(&out) {
            assert_eq!(answer, single.contains(query));
        }
        let hashes: Vec<u64> = queries.iter().map(|q| single.hash_of(q)).collect();
        let mut out2 = vec![false; hashes.len()];
        single.contains_hash_batch(&hashes, &mut out2);
        assert_eq!(out, out2);

        // A batch that does not fit reports how far it got, and that prefix
        // is in the filter.
        let mut small = WindowedCuckooFilter::builder()
            .slots(64)
            .window_size(l)
            .fingerprint_bits(k)
            .build()
            .unwrap();
        let error = small.insert_batch(&keys).unwrap_err();
        assert!(error.inserted < 64 + 1);
        assert_eq!(small.len(), error.inserted);
        for key in &keys[..error.inserted] {
            assert!(small.contains(key));
        }
    }
}

/// A hasher that does no mixing at all: the worst case for the filter's own
/// finalizer.
#[derive(Default)]
struct IdentityHasher(u64);

impl Hasher for IdentityHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 << 8) | b as u64;
        }
    }
    fn write_u64(&mut self, i: u64) {
        self.0 = i;
    }
}

#[test]
fn works_with_other_hashers_even_weak_ones() {
    let n = 100_000u64;
    let check = |filter: &mut dyn FnMut(u64, bool) -> bool| {
        for key in 0..n {
            assert!(filter(key, true));
        }
        let false_positives = (n..3 * n).filter(|&key| filter(key, false)).count();
        // k = 10: about 0.94 / 1023 = 0.09%.
        assert!(false_positives < 300, "{false_positives} false positives");
    };

    let mut identity = WindowedCuckooFilter::builder()
        .capacity(n as usize)
        .fingerprint_bits(10)
        .hasher(BuildHasherDefault::<IdentityHasher>::default())
        .build()
        .unwrap();
    check(&mut |key, insert| {
        if insert {
            identity.insert(&key).unwrap();
        }
        identity.contains(&key)
    });

    let mut sip = WindowedCuckooFilter::builder()
        .capacity(n as usize)
        .fingerprint_bits(10)
        .hasher(RandomState::new())
        .build()
        .unwrap();
    check(&mut |key, insert| {
        if insert {
            sip.insert(&key).unwrap();
        }
        sip.contains(&key)
    });
}

#[test]
fn default_hasher_distinguishes_similar_keys() {
    let mut filter = WindowedCuckooFilter::new(10_000, 20);
    let long = "x".repeat(100);
    let keys: Vec<String> = (0..2_000)
        .flat_map(|i| {
            [
                format!("{i}"),
                format!("{i} "),
                format!("{long}{i}"),
                format!("{i}{long}"),
                "a".repeat(i % 70),
            ]
        })
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect();
    for key in keys.iter().step_by(2) {
        filter.insert(key.as_str()).unwrap();
    }
    for key in keys.iter().step_by(2) {
        assert!(filter.contains(key.as_str()));
    }
    // With 20-bit fingerprints essentially none of the others may match.
    let false_positives = keys
        .iter()
        .skip(1)
        .step_by(2)
        .filter(|key| filter.contains(key.as_str()))
        .count();
    assert!(false_positives <= 1, "{false_positives} false positives");
    // `str` and `String` hash alike, so either can be used for lookups.
    assert!(filter.contains(&keys[0]));
    assert!(filter.contains(keys[0].as_str()));
}

#[test]
fn insert_if_absent_does_not_duplicate() {
    let mut filter = WindowedCuckooFilter::new(1_000, 16);
    assert_eq!(filter.insert_if_absent("a"), Ok(true));
    assert_eq!(filter.insert_if_absent("a"), Ok(false));
    assert_eq!(filter.len(), 1);
    assert!(filter.remove("a"));
    assert!(!filter.contains("a"));
    assert!(filter.is_empty());
}

#[test]
fn seeds_give_independent_filters() {
    let n = 20_000u64;
    let build = |seed| {
        let mut filter = WindowedCuckooFilter::builder()
            .capacity(n as usize)
            .fingerprint_bits(8)
            .seed(seed)
            .build()
            .unwrap();
        for key in 0..n {
            filter.insert(&key).unwrap();
        }
        filter
    };
    let (a, b) = (build(1), build(2));
    assert_eq!(a.seed(), 1);
    // A key that is a false positive in one filter is (almost always) not one
    // in the other, so two filters in series multiply their error rates.
    let both = (n..40 * n)
        .filter(|key| a.contains(key) && b.contains(key))
        .count();
    let one = (n..40 * n).filter(|key| a.contains(key)).count();
    assert!(one > 1_000, "{one}");
    assert!(
        both < one / 50,
        "{both} of {one} false positives are shared"
    );
}

#[test]
fn concurrent_readers() {
    let n = 200_000u64;
    let mut filter = WindowedCuckooFilter::new(n as usize, 12);
    for key in 0..n {
        filter.insert(&key).unwrap();
    }
    let filter = &filter;
    std::thread::scope(|scope| {
        for thread in 0..4u64 {
            scope.spawn(move || {
                for key in (thread..n).step_by(4) {
                    assert!(filter.contains(&key));
                }
            });
        }
    });
}

#[test]
fn false_positive_rate_parameter_is_honoured() {
    for &rate in &[0.03, 0.01, 0.001, 1e-4] {
        for l in [2u32, 4] {
            let n = 100_000u64;
            let mut filter = WindowedCuckooFilter::builder()
                .capacity(n as usize)
                .window_size(l)
                .false_positive_rate(rate)
                .build()
                .unwrap();
            for key in 0..n {
                filter.insert(&key).unwrap();
            }
            assert!(filter.false_positive_rate() <= rate);
            let probes = 2_000_000u64;
            let false_positives = (n..n + probes).filter(|key| filter.contains(key)).count();
            let measured = false_positives as f64 / probes as f64;
            assert!(
                measured <= rate * 1.1 + 4.0 * (rate / probes as f64).sqrt(),
                "l={l} target {rate}: measured {measured}"
            );
        }
    }
}
