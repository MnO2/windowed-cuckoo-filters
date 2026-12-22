//! Windowed cuckoo filters.
//!
//! A [`WindowedCuckooFilter`] is an approximate set: it answers "is this key
//! in the set?" with no false negatives and a small, tunable false-positive
//! rate, supports deletion, and needs only about `1.06 * (k + 2)` bits per
//! key for a false-positive rate of `2^-k`.
//!
//! It implements the (2, l) *windowed* cuckoo filter of Schmitz, Zentgraf
//! and Rahmann, ["Smaller and More Flexible Cuckoo
//! Filters"](https://arxiv.org/abs/2505.05847) (ALENEX 2026), which improves
//! on the classic cuckoo filter in two ways:
//!
//! * **Any table size.** The alternative location of a fingerprint is found
//!   by adding or subtracting a fingerprint-dependent offset modulo the
//!   number of windows, with one *choice bit* per slot recording the
//!   direction. Tables no longer have to be a power of two, which in the
//!   worst case wasted almost half of the memory.
//! * **Overlapping windows instead of disjoint buckets.** A key may be
//!   stored in any slot of two windows of `l` *consecutive* slots. Windows
//!   of two slots reach the same load as buckets of four, but only `2 * 2`
//!   instead of `2 * 4` slots are searched per lookup, which saves one
//!   fingerprint bit: `k + 2` instead of `k + 3` bits per slot.
//!
//! # Example
//!
//! ```
//! use windowed_cuckoo_filter::WindowedCuckooFilter;
//!
//! // Room for 100 000 keys at a false-positive rate of at most 0.1%.
//! let mut filter = WindowedCuckooFilter::with_false_positive_rate(100_000, 0.001);
//!
//! for user_id in 0..100_000u64 {
//!     filter.insert(&user_id).unwrap();
//! }
//! assert!(filter.contains(&4242u64)); // never a false negative
//!
//! assert!(filter.remove(&4242u64));
//!
//! let false_positives = (1_000_000..1_100_000u64)
//!     .filter(|id| filter.contains(id))
//!     .count();
//! assert!(false_positives < 200);
//! ```
//!
//! # Guarantees
//!
//! * A key that was inserted and not removed is always reported as present.
//! * [`insert`](WindowedCuckooFilter::insert) either stores the key or fails
//!   with [`FilterFull`] and leaves the filter exactly as it was. A failed
//!   insertion never evicts an older key.
//! * Removing a key that was inserted removes exactly one copy of it. A key
//!   can be inserted, and later removed, more than four billion (2^32) times.
//!
//! These properties, and the fact that every slot access stays in bounds for
//! arbitrary table sizes, are proved in Lean 4 for a model of the algorithm
//! (see the `lean/` directory); the implementation is checked against that
//! model, operation by operation and slot by slot, by differential tests.
//!
//! # Hashing
//!
//! Keys are hashed with a [`BuildHasher`](core::hash::BuildHasher) (by
//! default the fast, deterministic [`DefaultHashBuilder`]), and the result
//! is passed through [`mix64`]. Callers that already have well-mixed 64-bit
//! hashes can skip key hashing with the `*_hash` methods.
//!
//! # Performance notes
//!
//! * A lookup inspects two windows, i.e. usually two cache lines, with a
//!   handful of branch-free word operations each.
//! * For filters larger than the CPU caches, use the batch methods
//!   ([`contains_batch`](WindowedCuckooFilter::contains_batch),
//!   [`contains_hash_batch`](WindowedCuckooFilter::contains_hash_batch),
//!   [`insert_batch`](WindowedCuckooFilter::insert_batch)): they prefetch,
//!   so the cache misses of many keys overlap.
//! * Lookups take `&self` and the filter is `Sync`, so any number of threads
//!   can query one filter concurrently.

#![deny(unsafe_code)]
#![warn(missing_docs)]

mod filter;
mod geometry;
mod hash;
mod params;
mod swar;
mod table;

#[cfg(test)]
mod reference;
#[cfg(test)]
mod tests;

#[doc(hidden)]
pub use filter::DebugParams;
pub use filter::{
    BatchInsertError, BuildError, Builder, DecodeError, FilterFull, WindowedCuckooFilter,
};
pub use hash::{mix64, DefaultHashBuilder, FoldHasher};
pub use params::{max_fingerprint_bits, DEFAULT_MAX_KICKS, MAX_KICKS_LIMIT, MIN_FINGERPRINT_BITS};

/// Compiles and runs the code blocks of the READMEs as doc tests, so that
/// the examples shown there cannot go stale.
#[cfg(doctest)]
mod readme {
    #[doc = include_str!("../README.md")]
    struct English;

    #[doc = include_str!("../README.zh-TW.md")]
    struct TraditionalChinese;
}
