# Changelog

All notable changes to this project are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the
project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.2.0] - 2026-12-22

### Changed

- The eviction budget (`Builder::max_kicks`) is limited to the new constant
  `MAX_KICKS_LIMIT` (2^20, about 500 times the default). `build` returns the
  new `BuildError::InvalidMaxKicks` for larger values, and `from_bytes`
  returns `DecodeError::Parameters`: **filters that were serialized with a
  larger budget can no longer be loaded.**

### Fixed

- A serialized filter of a few hundred bytes could ask for an eviction budget
  that made a single insertion run for minutes and allocate up to 64 GiB.
- `Builder::build` aborted the process if the table could not be allocated.
  It now returns `BuildError::InvalidSize`, as documented.
- The documentation no longer claims that filters with the default hasher can
  be reloaded anywhere: for keys that contain slices or arrays of multi-byte
  integers, the hash depends on the byte order of the machine.

## [0.1.2] - 2026-12-21

### Fixed

- Inserting more than `2^32 - 1` copies of a key beyond those that fit in the
  slot table wrapped the 32-bit overflow count around (or panicked in debug
  builds). The filter could then no longer be reloaded from its serialized
  form, and removing copies of the key could lead to a false negative while
  others were still stored. Such an insertion now returns `FilterFull` and
  leaves the filter unchanged. The Lean model has the same limit, and the
  counts are proved to stay within 32 bits.

## [0.1.1] - 2026-11-29

First release on [crates.io](https://crates.io/crates/windowed-cuckoo-filter).
No change to the library itself.

### Changed

- The READMEs install the crate from crates.io instead of from the git
  repository, and link to the documentation on docs.rs.
- `Cargo.toml` declares the documentation URL.

## [0.1.0] - 2026-11-29

Initial release.

### Added

- `WindowedCuckooFilter`: a (2, l) windowed cuckoo filter with windows of two
  or four slots, 4 to 28 fingerprint bits, and any table size.
- Insertion, lookup and removal by key (`Hash`) or by precomputed 64-bit hash.
- Batch lookups and insertions with prefetching.
- Eviction walk with one-step lookahead and exact rollback on failure.
- Overflow counts for saturated fingerprints, which make duplicate insertions
  unlimited and remove a failure mode of large filters with short
  fingerprints.
- A validated, self-describing serialization format.
- A fast deterministic default hasher; any `BuildHasher` can be plugged in.
- Lean 4 model and proofs (`lean/`): no false negatives, exact
  characterisation of positives, eviction and rollback correctness, in-bounds
  arithmetic for arbitrary table sizes, slot encoding, and the bit-parallel
  window comparison for all supported shapes.
- Differential test of the Rust implementation against the Lean model.

[0.2.0]: https://github.com/MnO2/windowed-cuckoo-filters/releases/tag/v0.2.0
[0.1.2]: https://github.com/MnO2/windowed-cuckoo-filters/releases/tag/v0.1.2
[0.1.1]: https://github.com/MnO2/windowed-cuckoo-filters/releases/tag/v0.1.1
[0.1.0]: https://github.com/MnO2/windowed-cuckoo-filters/releases/tag/v0.1.0
