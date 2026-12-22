# windowed-cuckoo-filter

[![crates.io](https://img.shields.io/crates/v/windowed-cuckoo-filter.svg)](https://crates.io/crates/windowed-cuckoo-filter)
[![docs.rs](https://img.shields.io/docsrs/windowed-cuckoo-filter)](https://docs.rs/windowed-cuckoo-filter)
[![CI](https://github.com/MnO2/windowed-cuckoo-filters/actions/workflows/ci.yml/badge.svg)](https://github.com/MnO2/windowed-cuckoo-filters/actions/workflows/ci.yml)
![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)
![MSRV 1.73](https://img.shields.io/badge/rustc-1.73%2B-orange)

**English** | [繁體中文](README.zh-TW.md)

A windowed cuckoo filter in Rust, with its algorithm proved correct in Lean 4.

A cuckoo filter is an approximate set, like a Bloom filter: it answers "is this
key in the set?" with no false negatives and a small, tunable false-positive
rate — but it also supports **deletion**. This crate implements the *windowed*
variant of Schmitz, Zentgraf and Rahmann, [*Smaller and More Flexible Cuckoo
Filters*](https://arxiv.org/abs/2505.05847) (ALENEX 2026), which removes the
two long-standing annoyances of cuckoo filters:

- **Any table size.** No rounding up to a power of two, which could waste
  almost half of the memory.
- **About `1.06 · (k + 2)` bits per key** for a false-positive rate of `2⁻ᵏ`,
  less than a Bloom filter (`1.44 · k`) and less than a classic cuckoo filter
  (`1.05 · (k + 3)`). At 0.37% that is 10.6 bits per key.

What this implementation adds:

- **Fast.** About 3 ns per lookup in cache; 50 million lookups per second on a
  filter of a billion keys, nearly 100 million per second with the batch API. See
  [Performance](#performance).
- **Robust insertion.** A failed insertion rolls back and leaves the filter
  untouched; a key can be inserted billions of times; eviction uses a one-step
  lookahead that makes insertion 1.6–1.9× faster than a plain random walk on
  large filters.
- **Verified algorithm.** A Lean 4 model of the algorithm is proved to have no
  false negatives (among other properties) for arbitrary operation sequences,
  and the Rust code is checked against that model state-for-state. See
  [Verification](#verification) for exactly what that does and does not mean.
- **No dependencies**, two small `unsafe` functions (the prefetch
  instruction and the allocation of the table).

## Quick start

```bash
cargo add windowed-cuckoo-filter
```

or, in `Cargo.toml`:

```toml
[dependencies]
windowed-cuckoo-filter = "0.1"
```

API documentation: [docs.rs/windowed-cuckoo-filter](https://docs.rs/windowed-cuckoo-filter).

```rust
use windowed_cuckoo_filter::WindowedCuckooFilter;

// One million keys, false-positive rate at most 0.1%: 12.8 bits per key.
let mut filter = WindowedCuckooFilter::with_false_positive_rate(1_000_000, 0.001);

filter.insert("alice").unwrap();
assert!(filter.contains("alice")); // never a false negative
assert!(filter.remove("alice"));   // deletion
assert!(!filter.contains("alice"));
```

More control through the builder, and the faster paths:

```rust
use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};

let mut filter = WindowedCuckooFilter::builder()
    .capacity(10_000_000)   // any number of keys
    .fingerprint_bits(8)    // k; or .false_positive_rate(0.004)
    .window_size(2)         // 2: smallest (default). 4: much faster inserts
    .build()
    .unwrap();

// Any `Hash` type is a key.
filter.insert(&42u64).unwrap();

// Already have well-mixed 64-bit hashes? Skip key hashing.
filter.insert_hash(mix64(7)).unwrap();
assert!(filter.contains_hash(mix64(7)));

// Large filters: the batch API prefetches, so cache misses overlap.
let keys: Vec<u64> = (0..1000).collect();
let mut present = vec![false; keys.len()];
filter.contains_batch(&keys, &mut present);

// Self-describing, validated serialization.
let bytes = filter.to_bytes();
let restored = WindowedCuckooFilter::from_bytes(&bytes).unwrap();
assert!(restored.contains(&42u64));
```

`cargo run --release --example basic` walks through the whole API.

## Guarantees

- A key that was inserted and not removed is always reported as present.
- `insert` either stores the key or returns `Err(FilterFull)` and leaves the
  filter **exactly** as it was. Earlier keys are never lost.
- A key can be inserted more than four billion (2³²) times and removed equally
  often.
- `contains` takes `&self`, and the filter is `Sync`: any number of threads can
  query concurrently. Mutation needs `&mut self`.
- Only remove keys that were inserted. (This holds for every cuckoo filter:
  removing a key that was never inserted may, on a fingerprint collision,
  remove another key's fingerprint.)

## Choosing parameters

| `k` (fingerprint bits) | bits per slot (`l = 2`) | bits per key | false-positive rate at capacity |
| ---: | ---: | ---: | ---: |
| 6 | 8 | 8.5 | 1.5% |
| 8 | 10 | 10.6 | 0.37% |
| 10 | 12 | 12.8 | 0.092% |
| 14 | 16 | 17.0 | 0.0057% |
| 20 | 22 | 23.4 | 0.00009% |

- **`window_size(2)`** (default): `k + 2` bits per slot, filled to 94%. The
  most compact layout.
- **`window_size(4)`**: `k + 3` bits per slot, filled to 97.5%. One more bit
  per slot, but insertions are 2–3× faster near capacity, and it stays
  reliable with very short fingerprints.
- With `window_size(2)`, use `k ≥ 7` for large filters. With only a handful of
  distinct fingerprints, groups of keys that compete for the same few slots
  become likely as the filter grows, and insertions fail below capacity (for
  `k = 4`, in about one filter in ten at two million keys). See
  [docs/design.md](docs/design.md#7-overflow-counts).

## Performance

Apple M4 Pro, one thread, million operations per second. Filters are filled to
their design capacity with random 64-bit hashes (`cargo bench`).

| keys | `l` | `k` | bits/key | insert | insert (batch) | lookup | lookup (batch) | remove |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10⁶ | 2 | 8 | 10.7 | 30 | 35 | 320 | 365 | 126 |
| 10⁶ | 4 | 8 | 11.3 | 58 | 69 | 315 | 383 | 159 |
| 10⁸ | 2 | 8 | 10.6 | 7.5 | 10.4 | 51 | 111 | 29 |
| 10⁸ | 4 | 8 | 11.3 | 14.9 | 26.8 | 51 | 109 | 33 |
| 10⁹ | 2 | 8 | 10.6 | 6.6 | 9.1 | 50 | 97 | 27 |
| 10⁹ | 4 | 8 | 11.3 | 13.3 | 24 | 48 | 97 | 29 |

A million keys fit in the cache; from 10⁸ keys on, every lookup is two cache
misses (issued together), and the batch API overlaps the misses of many keys.

### Compared with other Rust filters

At 100 million keys (the filter no longer fits in the cache); every filter
that accepts a hasher uses aHash:

| filter | bits/key | false-positive rate | insert | lookup | remove |
| --- | ---: | ---: | ---: | ---: | ---: |
| **this crate**, `l=2, k=8` | 10.6 | 0.37% | 7.1 | 44 | 27 |
| **this crate**, batch API | 10.6 | 0.37% | 10.4 | 97 | – |
| `fastbloom` 0.17 (Bloom) | 11.7 | 0.37% | 29.9 | 36–38 | n/a |
| `qfilter` 0.3 (quotient) | 14.9 | 0.15% | 13.3 | 19–26 | 12 |
| `xorf` 0.13 `BinaryFuse8` (static) | 9.0 | 0.39% | built once | 112–116 | n/a |
| `cuckoofilter` 0.5 (classic cuckoo, 8-bit slots) | 10.7 | 2.3% | 20.1 | 28–40 | 28 |
| **this crate**, `l=4, k=5` (8-bit slots) | 8.2 | 3.1% | 14.1 | 44 | 30 |

- Among the filters that support insertion **and** removal, it is the smallest
  and has the fastest lookups measured.
- A Bloom filter inserts about four times faster (it never evicts), but is 9%
  larger and cannot delete.
- A static binary fuse filter is smaller and faster to query. Use one if the
  key set never changes.
- The classic cuckoo filter pays for its power-of-two table: 10.7 bits per key
  here, against 8.2 for the same slot width.

Methodology, the full tables, the comparison with the numbers reported in the
paper, and how to reproduce all of it: [docs/benchmarks.md](docs/benchmarks.md).

## How it works

Each slot holds a `k`-bit fingerprint, one *choice bit* and `log2(l)`
*window-offset bits*, packed back to back in a bit array.

```text
 slots   0     1     2     3     4     5     6    ...
       +-----+-----+-----+-----+-----+-----+-----+
       |     |     |     |     |     |     |     |
       +-----+-----+-----+-----+-----+-----+-----+
 window 0 [---------]
 window 1       [---------]            a window starts at every slot (l = 2)
 window 2             [---------]
```

- A key hashes to a fingerprint and a first window `w0`. Its second window is
  `(w0 + offset(fingerprint)) mod W`; going back subtracts the offset, and the
  choice bit records which of the two a stored fingerprint is in. That works
  for every number of windows `W`, hence any table size.
- Windows overlap, which lets the table fill to 96.5% with windows of only two
  slots (disjoint buckets of two reach 89.7%). Only four slots are compared
  per lookup instead of eight, which saves a fingerprint bit.
- A lookup loads each window with a single 64-bit read and compares all of its
  slots at once with a bit-parallel zero-field test; the two windows are
  handled without branching, so both cache lines are fetched in parallel.
- An insertion that finds all its candidate slots taken evicts an occupant,
  preferring one that can move to a free slot right away (the one-step
  lookahead) and otherwise a random one. If the eviction budget runs out, an
  undo log restores the table bit for bit.

[docs/design.md](docs/design.md) has the details, including two problems that
are not discussed in the paper and that were found by measurement while
building this: an offset hash that must not be multiplicative, and a failure
mode of large filters with short fingerprints that the overflow counts fix.

## Verification

The `lean/` directory contains an executable Lean 4 model of the algorithm
and machine-checked proofs about it (core Lean only, no Mathlib; `lake build`
takes about ten seconds). For every state reachable by **any** sequence of
insertions and removals:

| Theorem | Statement |
| --- | --- |
| `no_false_negatives` | Every key inserted and not removed is reported as present. |
| `contains_iff_bag` | A lookup succeeds **iff** a stored key has the same fingerprint and first window. False positives arise only from such collisions. |
| `insert_ok` | A successful insertion adds exactly one copy of that key and changes nothing else — including across the whole eviction walk. |
| `insert_fail` | A failed insertion leaves the table unchanged (the rollback itself is proved). |
| `bwd_fwd`, `slot_lt`, … | Moving between the two windows is an involution, and every slot access is in bounds, for arbitrary table sizes. |
| `accepted_le_occupied_reach` | At most `occupied` distinct (fingerprint, window) pairs are accepted: the counting fact behind the false-positive bound. |
| `swar_zero_*`, `swar_match_*` | The bit-parallel comparison is correct for all 84 supported slot shapes. |

No `sorry`; the build fails if a headline theorem depends on anything but
Lean's three standard axioms.

**What this does not mean.** The proofs are about the model, not about the Rust
code. The two are connected by *differential testing*: the model is compiled
to an executable, and random operation traces (116 000 operations over 42
table shapes, including 44 625 failed insertions that roll back) must produce
identical results, identical generator states and identical tables — every
slot — after every single operation. That is strong evidence, but it is
testing. The bit-packed storage layer, hashing of keys, batch operations and
serialization are covered by Rust tests only.

[docs/verification.md](docs/verification.md) lists every theorem with its
exact statement, the axioms, and the trust boundary.

```bash
./scripts/verify.sh
```

rebuilds the proofs, audits the axioms, and runs all Rust tests including the
differential test.

## Repository layout

| Path | Contents |
| --- | --- |
| [`src/`](src) | The library. `filter.rs` (operations), `params.rs` (parameters and their limits), `geometry.rs` (hash → windows, slot encoding), `swar.rs` (bit-parallel comparison), `table.rs` (bit-packed storage), `hash.rs` (mixer, default hasher), `reference.rs` (naive test oracle). |
| [`tests/`](tests) | Black-box tests of the public API; the differential test against the Lean model. |
| [`benches/`](benches) | Throughput benchmark (`cargo bench`), no external harness. |
| [`examples/`](examples) | `basic.rs`: API tour. `load_limits.rs`: how full the table can get. |
| [`lean/`](lean) | Lean 4 model, proofs, and the `wcf-model` executable. |
| [`comparison/`](comparison) | Separate package benchmarking this crate against other filter crates. |
| [`docs/`](docs) | [Design notes](docs/design.md), [verification](docs/verification.md), [benchmarks](docs/benchmarks.md). |
| [`scripts/verify.sh`](scripts/verify.sh) | Rebuilds and re-checks everything. |

## Limitations

- **Fixed capacity.** The filter does not grow. `insert` can return
  `FilterFull`, and callers must handle it (typically by rebuilding a larger
  filter from the original keys).
- **Single writer.** There is no built-in concurrent insertion. Shard by hash
  if you need it; the paper does exactly that with independent sub-filters.
- **At most 28 fingerprint bits** (27 with windows of four): slots are at most
  30 bits wide.
- **The default hasher is not flood-resistant.** It is fast and deterministic
  (serialized filters can be reloaded on other machines). If keys can be
  chosen by an adversary, use
  `.hasher(std::collections::hash_map::RandomState::new())`.
- **Integer-slice keys tie a serialized filter to its byte order.** The
  standard library hashes `[u32]`, `Vec<u16>` and the like as raw memory, so
  such filters cannot move between little-endian and big-endian machines.
- **Verified model, tested implementation**, as explained above.

## References

- J. E. Schmitz, J. Zentgraf, S. Rahmann. *Smaller and More Flexible Cuckoo
  Filters.* ALENEX 2026. [arXiv:2505.05847](https://arxiv.org/abs/2505.05847)
- B. Fan, D. G. Andersen, M. Kaminsky, M. D. Mitzenmacher. *Cuckoo Filter:
  Practically Better Than Bloom.* CoNEXT 2014.
- S. Walzer. *Load Thresholds for Cuckoo Hashing with Overlapping Blocks.* ACM
  Transactions on Algorithms 19(3), 2023.
- E. Lehman, R. Panigrahy. *3.5-Way Cuckoo Hashing for the Price of
  2-and-a-Bit.* ESA 2009.

This is an independent implementation written from the paper; it shares no
code with the authors' [reference
implementation](https://gitlab.com/rahmannlab/cuckoo-filters).

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT license ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in this work by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms or
conditions.
