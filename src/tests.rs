//! Unit tests that need access to the filter's internals.

use crate::hash::{mix64, next_rand};
use crate::reference::Reference;
use crate::{BuildError, DecodeError, FilterFull, WindowedCuckooFilter, MAX_KICKS_LIMIT};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        next_rand(&mut self.0)
    }
    fn below(&mut self, n: u64) -> u64 {
        ((self.next() >> 32) * n) >> 32
    }
}

fn assert_same_state(filter: &WindowedCuckooFilter, reference: &Reference, context: &str) {
    assert_eq!(filter.len(), reference.len, "len differs {context}");
    for (i, &expected) in reference.slots.iter().enumerate() {
        assert_eq!(
            filter.debug_raw_slot(i),
            expected,
            "slot {i} differs {context}"
        );
    }
    assert_eq!(
        filter.debug_params().rng_state,
        reference.rng,
        "rng differs {context}"
    );
    let overflow: Vec<(usize, u32, u32)> = reference
        .overflow
        .iter()
        .map(|(&(window, fp), &count)| (window, fp, count))
        .collect();
    assert_eq!(
        filter.debug_overflow(),
        overflow,
        "overflow differs {context}"
    );
}

/// Runs a random operation sequence through the real filter and the naive
/// reference and requires identical results and identical tables throughout.
fn differential(l: u32, k: u32, slots: usize, max_kicks: u32, ops: usize, seed: u64) {
    let mut filter = WindowedCuckooFilter::builder()
        .slots(slots)
        .window_size(l)
        .fingerprint_bits(k)
        .max_kicks(max_kicks)
        .seed(seed)
        .build()
        .unwrap();
    let params = filter.debug_params();
    let mut reference = Reference::new(filter.geometry(), max_kicks, params.rng_state);
    let mut rng = Rng(seed ^ 0xABCD_EF01);
    // A key universe small enough that duplicates, removals of present keys
    // and full tables all occur.
    let universe = (slots as u64 * 5 / 4).max(8);
    let context = format!("(l={l} k={k} slots={slots} kicks={max_kicks} seed={seed})");
    let mut failed_inserts = 0;
    for step in 0..ops {
        let hash = mix64(rng.below(universe) ^ (seed << 32));
        match rng.below(10) {
            0..=5 => {
                let got = filter.insert_hash(hash).is_ok();
                let expected = reference.insert_hash(hash);
                assert_eq!(got, expected, "insert result, step {step} {context}");
                failed_inserts += !got as usize;
            }
            6..=7 => {
                let got = filter.remove_hash(hash);
                let expected = reference.remove_hash(hash);
                assert_eq!(got, expected, "remove result, step {step} {context}");
            }
            _ => {
                let got = filter.contains_hash(hash);
                let expected = reference.contains_hash(hash);
                assert_eq!(got, expected, "contains result, step {step} {context}");
            }
        }
        if step % 16 == 0 || step + 1 == ops {
            assert_same_state(&filter, &reference, &format!("after step {step} {context}"));
        }
    }
    assert!(
        failed_inserts > 0,
        "test did not exercise the failure path {context}"
    );
}

#[test]
fn matches_reference_model_narrow_windows() {
    for (i, &(l, k)) in [
        (2u32, 4u32),
        (2, 8),
        (2, 14),
        (2, 26),
        (4, 4),
        (4, 5),
        (4, 11),
    ]
    .iter()
    .enumerate()
    {
        for &slots in &[l as usize + 1, 9, 64, 257] {
            differential(l, k, slots, 30, 3000, 1000 * i as u64 + slots as u64);
        }
    }
}

#[test]
fn matches_reference_model_wide_windows() {
    for (i, &(l, k)) in [(2u32, 27u32), (2, 28), (4, 12), (4, 13), (4, 20), (4, 27)]
        .iter()
        .enumerate()
    {
        for &slots in &[l as usize + 1, 10, 63, 300] {
            differential(l, k, slots, 30, 3000, 77 + 1000 * i as u64 + slots as u64);
        }
    }
}

#[test]
fn matches_reference_model_every_slot_width() {
    for l in [2u32, 4] {
        let max_k = crate::max_fingerprint_bits(l).unwrap();
        for k in crate::MIN_FINGERPRINT_BITS..=max_k {
            differential(l, k, 131, 12, 1500, (l as u64) << 8 | k as u64);
        }
    }
}

#[test]
fn matches_reference_model_long_walks() {
    differential(2, 10, 2048, 2000, 12_000, 5);
    differential(4, 9, 2048, 2000, 12_000, 6);
}

#[test]
fn failed_insert_leaves_table_untouched() {
    for l in [2u32, 4] {
        let mut filter = WindowedCuckooFilter::builder()
            .slots(500)
            .window_size(l)
            .fingerprint_bits(12)
            .max_kicks(200)
            .build()
            .unwrap();
        let mut inserted = Vec::new();
        let mut key = 0u64;
        let mut failures = 0;
        while failures < 50 {
            key += 1;
            let hash = mix64(key);
            let before: Vec<u32> = (0..filter.slots())
                .map(|i| filter.debug_raw_slot(i))
                .collect();
            let len_before = filter.len();
            match filter.insert_hash(hash) {
                Ok(()) => {
                    inserted.push(hash);
                    assert_eq!(filter.len(), len_before + 1);
                }
                Err(FilterFull) => {
                    failures += 1;
                    let after: Vec<u32> = (0..filter.slots())
                        .map(|i| filter.debug_raw_slot(i))
                        .collect();
                    assert_eq!(before, after, "failed insert modified the table");
                    assert_eq!(filter.len(), len_before);
                }
            }
        }
        // Even after many failed insertions, no earlier key was lost.
        for &hash in &inserted {
            assert!(filter.contains_hash(hash));
        }
        // The table really is close to full.
        assert!(filter.load_factor() > 0.9, "load {}", filter.load_factor());
    }
}

#[test]
fn stored_entries_are_well_formed() {
    // Every occupied slot must lie inside the window it claims to belong to;
    // this is the invariant `WF` of the Lean model.
    for l in [2u32, 4] {
        let mut filter = WindowedCuckooFilter::builder()
            .slots(1000)
            .window_size(l)
            .fingerprint_bits(9)
            .build()
            .unwrap();
        let mut rng = Rng(l as u64);
        for _ in 0..3000 {
            let hash = mix64(rng.below(1500));
            if rng.below(3) == 0 {
                filter.remove_hash(hash);
            } else {
                let _ = filter.insert_hash(hash);
            }
        }
        let geo = filter.geometry();
        let mut occupied = 0;
        for position in 0..geo.slots {
            let slot = filter.debug_raw_slot(position);
            if slot == 0 {
                continue;
            }
            occupied += 1;
            let (fp, _, j) = geo.decode(slot);
            assert!(fp != 0);
            assert!((j as usize) <= position && position - (j as usize) < geo.windows);
        }
        let overflow: usize = filter
            .debug_overflow()
            .iter()
            .map(|&(_, _, count)| count as usize)
            .sum();
        assert_eq!(occupied + overflow, filter.len());
    }
}

#[test]
fn a_key_can_be_inserted_any_number_of_times() {
    for l in [2u32, 4] {
        let mut filter = WindowedCuckooFilter::builder()
            .capacity(1000)
            .window_size(l)
            .fingerprint_bits(8)
            .build()
            .unwrap();
        for other in 0..500u64 {
            filter.insert(&other).unwrap();
        }
        let before: Vec<u32> = (0..filter.slots())
            .map(|i| filter.debug_raw_slot(i))
            .collect();
        let copies = 25usize;
        for i in 0..copies {
            filter.insert("popular").unwrap();
            assert_eq!(filter.len(), 500 + i + 1);
        }
        // 2 * l copies live in the table, the rest is counted on the side.
        let overflow = filter.debug_overflow();
        assert_eq!(overflow.len(), 1);
        assert_eq!(overflow[0].2 as usize, copies - 2 * l as usize);

        // The serialized form carries the counts.
        let bytes = filter.to_bytes();
        let mut restored = WindowedCuckooFilter::from_bytes(&bytes).unwrap();
        assert_eq!(restored.to_bytes(), bytes);
        assert_eq!(restored.debug_overflow(), overflow);
        let mut truncated = bytes.clone();
        truncated.truncate(bytes.len() - 16);
        assert_eq!(
            WindowedCuckooFilter::from_bytes(&truncated).unwrap_err(),
            DecodeError::Length
        );
        let mut bad_count = bytes.clone();
        let at = bytes.len() - 4;
        bad_count[at] ^= 1;
        assert_eq!(
            WindowedCuckooFilter::from_bytes(&bad_count).unwrap_err(),
            DecodeError::Corrupt
        );

        for filter in [&mut filter, &mut restored] {
            for i in 0..copies {
                assert!(filter.contains("popular"), "lost after {i} removals");
                assert!(filter.remove("popular"));
            }
            assert!(!filter.remove("popular"));
            assert!(filter.debug_overflow().is_empty());
            assert_eq!(filter.len(), 500);
            let after: Vec<u32> = (0..filter.slots())
                .map(|i| filter.debug_raw_slot(i))
                .collect();
            // Everything else is still there. (The table itself may differ
            // from `before`: inserting the copies may have moved other keys.)
            assert_eq!(
                before.iter().filter(|&&s| s != 0).count(),
                after.iter().filter(|&&s| s != 0).count()
            );
            for other in 0..500u64 {
                assert!(filter.contains(&other));
            }
        }
    }
}

/// The copies of one fingerprint are counted in a `u32`. Random traces cannot
/// get anywhere near its limit, so this starts from a serialized filter whose
/// count is one short of it.
#[cfg(target_pointer_width = "64")] // `len` exceeds `u32::MAX`
#[test]
fn insertion_fails_cleanly_once_the_overflow_count_is_exhausted() {
    for l in [2u32, 4] {
        let mut filter = WindowedCuckooFilter::builder()
            .capacity(100)
            .window_size(l)
            .fingerprint_bits(8)
            .build()
            .unwrap();
        let hash = mix64(1);
        let mut reference =
            Reference::new(filter.geometry(), 2000, filter.debug_params().rng_state);
        for _ in 0..2 * l + 1 {
            filter.insert_hash(hash).unwrap();
            assert!(reference.insert_hash(hash));
        }
        assert_eq!(filter.debug_overflow().len(), 1);

        let almost = u32::MAX - 1;
        let len = 2 * l as usize + almost as usize;
        let mut bytes = filter.to_bytes();
        let count_at = bytes.len() - 4;
        bytes[count_at..].copy_from_slice(&almost.to_le_bytes());
        bytes[16..24].copy_from_slice(&(len as u64).to_le_bytes());
        let mut filter = WindowedCuckooFilter::from_bytes(&bytes).unwrap();
        for count in reference.overflow.values_mut() {
            *count = almost;
        }
        reference.len = len;
        assert_same_state(&filter, &reference, "below the limit");

        // The last countable copy is accepted, the next ones are refused
        // without any effect.
        filter.insert_hash(hash).unwrap();
        assert!(reference.insert_hash(hash));
        assert_same_state(&filter, &reference, "at the limit");
        let full = filter.to_bytes();
        for _ in 0..3 {
            assert_eq!(filter.insert_hash(hash), Err(FilterFull));
            assert!(!reference.insert_hash(hash));
            assert_same_state(&filter, &reference, "beyond the limit");
        }
        assert_eq!(filter.insert_hash_batch(&[hash]).unwrap_err().inserted, 0);
        assert_eq!(filter.to_bytes(), full);
        assert!(filter.contains_hash(hash));

        // Such a filter can still be reloaded, take other keys, and count
        // again after a removal.
        let mut filter = WindowedCuckooFilter::from_bytes(&full).unwrap();
        filter.insert_hash(mix64(2)).unwrap();
        assert!(filter.remove_hash(hash));
        filter.insert_hash(hash).unwrap();
        assert_eq!(filter.insert_hash(hash), Err(FilterFull));
        assert_eq!(filter.debug_overflow()[0].2, u32::MAX);
        assert_eq!(filter.len(), len + 2);
    }
}

#[test]
fn overflow_entries_must_have_a_copy_in_the_table() {
    let mut filter = WindowedCuckooFilter::new(100, 8);
    for _ in 0..5 {
        filter.insert(&1u8).unwrap();
    }
    let good = filter.to_bytes();
    assert!(WindowedCuckooFilter::from_bytes(&good).is_ok());
    // Point the overflow entry at another fingerprint, which has no copy in
    // the table: lookups of it would be false negatives.
    let mut bad = good.clone();
    let fp_at = good.len() - 8;
    bad[fp_at] ^= 1;
    assert_eq!(
        WindowedCuckooFilter::from_bytes(&bad).unwrap_err(),
        DecodeError::Corrupt
    );
}

#[test]
fn serialization_round_trips_and_rejects_corruption() {
    for (l, k) in [(2u32, 8u32), (2, 13), (4, 7), (4, 20), (2, 28)] {
        let mut filter = WindowedCuckooFilter::builder()
            .capacity(777)
            .window_size(l)
            .fingerprint_bits(k)
            .seed(99)
            .build()
            .unwrap();
        for key in 0..777u64 {
            filter.insert(&key).unwrap();
        }
        let bytes = filter.to_bytes();
        let mut restored = WindowedCuckooFilter::from_bytes(&bytes).unwrap();
        assert_eq!(restored.len(), filter.len());
        assert_eq!(restored.capacity(), filter.capacity());
        assert_eq!(restored.slots(), filter.slots());
        assert_eq!(restored.to_bytes(), bytes);
        for key in 0..777u64 {
            assert!(restored.contains(&key));
        }
        // The restored filter is fully functional.
        assert!(restored.remove(&5u64));
        restored.insert(&5u64).unwrap();

        assert_eq!(
            WindowedCuckooFilter::from_bytes(&bytes[..bytes.len() - 1]).unwrap_err(),
            DecodeError::Length
        );
        assert_eq!(
            WindowedCuckooFilter::from_bytes(&bytes[..10]).unwrap_err(),
            DecodeError::Length
        );
        let mut bad = bytes.clone();
        bad[0] ^= 1;
        assert_eq!(
            WindowedCuckooFilter::from_bytes(&bad).unwrap_err(),
            DecodeError::Magic
        );
        let mut bad = bytes.clone();
        bad[4] = 3; // window size
        assert_eq!(
            WindowedCuckooFilter::from_bytes(&bad).unwrap_err(),
            DecodeError::Parameters
        );
        let mut bad = bytes.clone();
        bad[16] ^= 1; // len
        assert_eq!(
            WindowedCuckooFilter::from_bytes(&bad).unwrap_err(),
            DecodeError::Corrupt
        );
    }
}

#[test]
fn deserialization_rejects_malformed_slots() {
    let filter = WindowedCuckooFilter::builder()
        .slots(10)
        .window_size(4)
        .fingerprint_bits(5)
        .build()
        .unwrap();
    let geo = filter.geometry();
    let q = geo.q as usize;
    let write_slot = |bytes: &mut Vec<u8>, position: usize, value: u32| {
        let bit = position * q;
        for i in 0..q {
            let byte = 48 + (bit + i) / 8;
            let mask = 1u8 << ((bit + i) % 8);
            if value >> i & 1 == 1 {
                bytes[byte] |= mask;
            } else {
                bytes[byte] &= !mask;
            }
        }
    };
    let with_slot = |position: usize, value: u32| {
        let mut bytes = filter.to_bytes();
        write_slot(&mut bytes, position, value);
        bytes[16] = 1; // len = 1
        WindowedCuckooFilter::from_bytes(&bytes)
    };
    // A well-formed entry is accepted.
    assert!(with_slot(3, geo.encode(7, 1, 2)).is_ok());
    // Window offset larger than the position: the window would start before
    // slot 0.
    assert_eq!(
        with_slot(1, geo.encode(7, 0, 2)).unwrap_err(),
        DecodeError::Corrupt
    );
    // The window would start after the last window (windows = 7).
    assert_eq!(
        with_slot(9, geo.encode(7, 0, 1)).unwrap_err(),
        DecodeError::Corrupt
    );
    assert!(with_slot(9, geo.encode(7, 0, 3)).is_ok());
    // Zero fingerprint with non-zero tag bits.
    assert_eq!(
        with_slot(3, geo.encode(0, 1, 0)).unwrap_err(),
        DecodeError::Corrupt
    );
}

#[test]
fn builder_validates_parameters() {
    let b = WindowedCuckooFilter::builder;
    assert_eq!(b().build().unwrap_err(), BuildError::MissingCapacity);
    assert_eq!(
        b().capacity(10).window_size(3).build().unwrap_err(),
        BuildError::InvalidWindowSize(3)
    );
    assert_eq!(
        b().capacity(10).fingerprint_bits(3).build().unwrap_err(),
        BuildError::InvalidFingerprintBits(3)
    );
    assert_eq!(
        b().capacity(10).fingerprint_bits(29).build().unwrap_err(),
        BuildError::InvalidFingerprintBits(29)
    );
    assert!(b().capacity(10).fingerprint_bits(28).build().is_ok());
    assert_eq!(
        b().capacity(10)
            .window_size(4)
            .fingerprint_bits(28)
            .build()
            .unwrap_err(),
        BuildError::InvalidFingerprintBits(28)
    );
    assert_eq!(b().slots(2).build().unwrap_err(), BuildError::InvalidSize);
    assert!(b().slots(3).build().is_ok());
    assert_eq!(
        b().capacity(10).max_load(0.0).build().unwrap_err(),
        BuildError::InvalidMaxLoad(0.0)
    );
    assert_eq!(
        b().capacity(10)
            .false_positive_rate(0.0)
            .build()
            .unwrap_err(),
        BuildError::InvalidFalsePositiveRate(0.0)
    );
    assert_eq!(
        b().capacity(10)
            .false_positive_rate(1e-12)
            .build()
            .unwrap_err(),
        BuildError::InvalidFalsePositiveRate(1e-12)
    );
    assert!(b().capacity(0).build().is_ok());
    assert!(b().capacity(usize::MAX).build().is_err());

    // 1% needs 7 fingerprint bits at load 0.94: 0.94 / 127 = 0.74%.
    let f = b()
        .capacity(1000)
        .false_positive_rate(0.01)
        .build()
        .unwrap();
    assert_eq!(f.fingerprint_bits(), 7);
    assert_eq!(f.slot_bits(), 9);
    let f = b()
        .capacity(1000)
        .window_size(4)
        .false_positive_rate(0.001)
        .build()
        .unwrap();
    assert_eq!(f.fingerprint_bits(), 10);
    assert_eq!(f.slot_bits(), 13);
}

/// The undo log of an eviction walk grows with the budget, so an unlimited
/// budget would let a few hundred serialized bytes make a single insertion
/// allocate gigabytes.
#[test]
fn the_eviction_budget_is_limited() {
    let build = |max_kicks: u32| {
        WindowedCuckooFilter::builder()
            .slots(100)
            .max_kicks(max_kicks)
            .build()
    };
    let largest = build(MAX_KICKS_LIMIT).unwrap();
    for max_kicks in [MAX_KICKS_LIMIT + 1, u32::MAX] {
        assert_eq!(
            build(max_kicks).unwrap_err(),
            BuildError::InvalidMaxKicks(max_kicks)
        );
        let mut bytes = largest.to_bytes();
        assert!(WindowedCuckooFilter::from_bytes(&bytes).is_ok());
        bytes[40..44].copy_from_slice(&max_kicks.to_le_bytes());
        assert_eq!(
            WindowedCuckooFilter::from_bytes(&bytes).unwrap_err(),
            DecodeError::Parameters
        );
    }
}

/// Both ways to obtain a filter must agree on which parameters are valid:
/// whatever `build` accepts can be reloaded, and `from_bytes` accepts nothing
/// that `build` refuses.
#[test]
fn builder_and_deserialization_accept_the_same_parameters() {
    let mut accepted = 0;
    for l in 0..=9u32 {
        for k in 0..=33u32 {
            for slots in [0usize, 1, 2, 3, 4, 5, 6, 100, usize::MAX / 8, usize::MAX] {
                for max_kicks in [0, 1, MAX_KICKS_LIMIT, MAX_KICKS_LIMIT + 1, u32::MAX] {
                    let context = format!("l={l} k={k} slots={slots} max_kicks={max_kicks}");
                    let built = WindowedCuckooFilter::builder()
                        .slots(slots)
                        .window_size(l)
                        .fingerprint_bits(k)
                        .max_kicks(max_kicks)
                        .build();
                    // An empty filter with these parameters, serialized by
                    // hand. (Oversized tables are refused for their
                    // parameters before the missing payload is noticed.)
                    let q = k as usize + 1 + l.max(1).ilog2() as usize;
                    let payload = if slots <= 100 {
                        (slots * q).div_ceil(8)
                    } else {
                        0
                    };
                    let mut bytes = vec![0u8; 48 + payload];
                    bytes[..4].copy_from_slice(b"WCF\x01");
                    bytes[4] = l as u8;
                    bytes[5] = k as u8;
                    bytes[8..16].copy_from_slice(&(slots as u64).to_le_bytes());
                    bytes[40..44].copy_from_slice(&max_kicks.to_le_bytes());
                    match (built, WindowedCuckooFilter::from_bytes(&bytes)) {
                        (Ok(mut built), Ok(decoded)) => {
                            built.clear();
                            bytes[24..32].copy_from_slice(&(built.capacity() as u64).to_le_bytes());
                            assert_eq!(built.to_bytes(), bytes, "{context}");
                            assert_eq!(decoded.slot_bits(), built.slot_bits(), "{context}");
                            accepted += 1;
                        }
                        (Err(_), Err(e)) => assert_eq!(e, DecodeError::Parameters, "{context}"),
                        (built, decoded) => panic!(
                            "build: {:?}, from_bytes: {:?}, {context}",
                            built.err(),
                            decoded.err()
                        ),
                    }
                }
            }
        }
    }
    // l = 2: 25 fingerprint sizes, 5 table sizes; l = 4: 24 and 3. Three of
    // the budgets are valid.
    assert_eq!(accepted, (25 * 5 + 24 * 3) * 3);
}

/// `build` is the fallible constructor: a table that cannot be allocated is
/// an error, not an abort. The sizes are beyond the address space, so that no
/// system can hand out the memory lazily.
#[cfg(target_pointer_width = "64")]
#[test]
fn a_table_that_does_not_fit_in_memory_is_an_error() {
    let b = WindowedCuckooFilter::builder;
    for builder in [
        b().slots(1 << 50),
        b().capacity(100_000_000_000_000_000),
        b().capacity(1).max_load(1e-16),
    ] {
        assert_eq!(builder.build().unwrap_err(), BuildError::InvalidSize);
    }
}

/// Windows of two slots are unreliable in large filters with fingerprints
/// shorter than 6 bits, so a false-positive rate never selects those. An
/// explicit `fingerprint_bits` is taken as given, and windows of four have no
/// such floor.
#[test]
fn false_positive_rate_does_not_select_unreliable_fingerprints() {
    let bits = |l: u32, rate: f64| {
        WindowedCuckooFilter::builder()
            .capacity(1000)
            .window_size(l)
            .false_positive_rate(rate)
            .build()
            .unwrap()
            .fingerprint_bits()
    };
    // 0.94 / 15 = 6.3% would do with 4 bits, 0.94 / 31 = 3.0% with 5.
    for rate in [0.9, 0.5, 0.07, 0.04, 0.02] {
        assert_eq!(bits(2, rate), 6, "rate {rate}");
    }
    assert_eq!(bits(2, 0.01), 7);
    assert_eq!(bits(4, 0.5), 4);
    assert_eq!(bits(4, 0.07), 4);
    assert_eq!(bits(4, 0.04), 5);
    let explicit = WindowedCuckooFilter::builder()
        .capacity(1000)
        .fingerprint_bits(4)
        .build()
        .unwrap();
    assert_eq!(explicit.fingerprint_bits(), 4);
}

#[test]
fn clear_resets_everything() {
    let mut filter = WindowedCuckooFilter::new(100, 10);
    let fresh = filter.to_bytes();
    for key in 0..100u32 {
        filter.insert(&key).unwrap();
    }
    filter.clear();
    assert!(filter.is_empty());
    assert_eq!(filter.to_bytes(), fresh);
    assert!(!filter.contains(&1u32));
}
