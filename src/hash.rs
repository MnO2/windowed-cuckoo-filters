//! Hashing helpers: the 64-bit finalizer used by the filter, the generator
//! that drives eviction walks, and the default (fast, deterministic) hasher.

use core::hash::{BuildHasher, Hasher};

/// The SplitMix64 finalizer: a fast bijective 64-bit mixer with full avalanche.
///
/// The filter applies it to the output of the key hasher, so that even weak
/// hashers (identity, FxHash, ...) yield well-distributed windows and
/// fingerprints. It is also a convenient way to turn integer keys into
/// hashes for the `*_hash` methods:
///
/// ```
/// use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};
///
/// let mut filter = WindowedCuckooFilter::new(1000, 12);
/// filter.insert_hash(mix64(42)).unwrap();
/// assert!(filter.contains_hash(mix64(42)));
/// ```
#[inline(always)]
pub fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Increment of the SplitMix64 sequence that drives eviction walks.
pub(crate) const RNG_GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

/// Advances a SplitMix64 state and returns the next output.
#[inline(always)]
pub(crate) fn next_rand(state: &mut u64) -> u64 {
    *state = state.wrapping_add(RNG_GAMMA);
    mix64(*state)
}

const FOLD_INIT: u64 = 0x243F_6A88_85A3_08D3;
const FOLD_K: u64 = 0x9E37_79B9_7F4A_7C15;
const FOLD_LEN: u64 = 0xD6E8_FEB8_6659_FD93;

/// 64x64 -> 128 bit multiplication, folded back to 64 bits.
#[inline(always)]
fn fold(a: u64, b: u64) -> u64 {
    let p = (a as u128) * (b as u128);
    (p as u64) ^ ((p >> 64) as u64)
}

/// The default [`BuildHasher`] of
/// [`WindowedCuckooFilter`](crate::WindowedCuckooFilter).
///
/// It is deterministic (no per-process randomness), so a filter built with it
/// can be serialized and reloaded by another process or on another machine,
/// and its algorithm is fixed: it will not change in a way that invalidates
/// serialized filters without a format version bump.
///
/// There is one exception: the standard library hashes slices and arrays of
/// multi-byte integers (`[u32]`, `Vec<u16>`, ...) as raw memory, so filters
/// with such keys cannot be exchanged between little-endian and big-endian
/// machines. Strings, byte slices and single integers are not affected.
///
/// It is a small folded-multiply hasher that is deliberately cheap, because
/// the filter runs [`mix64`] over every hash anyway. It is **not** resistant
/// to hash flooding; if keys can be chosen by an adversary, plug in a keyed
/// hasher such as `std::collections::hash_map::RandomState` through
/// [`Builder::hasher`](crate::Builder::hasher).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DefaultHashBuilder;

impl BuildHasher for DefaultHashBuilder {
    type Hasher = FoldHasher;

    #[inline(always)]
    fn build_hasher(&self) -> FoldHasher {
        FoldHasher { state: FOLD_INIT }
    }
}

/// The [`Hasher`] produced by [`DefaultHashBuilder`].
#[derive(Clone, Copy, Debug)]
pub struct FoldHasher {
    state: u64,
}

impl FoldHasher {
    #[inline(always)]
    fn absorb(&mut self, x: u64) {
        self.state = fold(self.state ^ x, FOLD_K);
    }
}

impl Hasher for FoldHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.state
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        // Mix the length in first, so that zero-padding the tail is harmless.
        let mut s = self
            .state
            .wrapping_add((bytes.len() as u64).wrapping_mul(FOLD_LEN));
        let mut chunks = bytes.chunks_exact(16);
        for chunk in &mut chunks {
            let a = u64::from_le_bytes(chunk[..8].try_into().unwrap());
            let b = u64::from_le_bytes(chunk[8..].try_into().unwrap());
            s = fold(s ^ a, FOLD_K ^ b);
        }
        let rest = chunks.remainder();
        if !rest.is_empty() {
            let mut buf = [0u8; 16];
            buf[..rest.len()].copy_from_slice(rest);
            let a = u64::from_le_bytes(buf[..8].try_into().unwrap());
            let b = u64::from_le_bytes(buf[8..].try_into().unwrap());
            s = fold(s ^ a, FOLD_K ^ b);
        }
        self.state = s;
    }

    #[inline(always)]
    fn write_u8(&mut self, i: u8) {
        self.absorb(i as u64);
    }

    #[inline(always)]
    fn write_u16(&mut self, i: u16) {
        self.absorb(i as u64);
    }

    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.absorb(i as u64);
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.absorb(i);
    }

    #[inline(always)]
    fn write_u128(&mut self, i: u128) {
        self.absorb(i as u64);
        self.absorb((i >> 64) as u64);
    }

    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.absorb(i as u64);
    }
}
