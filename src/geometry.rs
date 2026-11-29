//! Table geometry: how a 64-bit key hash is turned into a fingerprint and two
//! candidate windows, and how entries are encoded into slots.
//!
//! This is the arithmetic that the Lean model in `lean/WindowedCuckoo`
//! mirrors one to one (`Concrete.lean`); the two are kept in lock-step by the
//! differential test in `tests/lean_differential.rs`.

use crate::hash::mix64;

/// Largest supported slot width in bits.
pub(crate) const MAX_SLOT_BITS: u32 = 30;

/// The static shape of a filter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Geometry {
    /// Number of slots `s`.
    pub(crate) slots: usize,
    /// Number of windows `W = s - l + 1`. Window `w` covers slots `w..w + l`.
    pub(crate) windows: usize,
    /// Window size `l` (2 or 4).
    pub(crate) l: u32,
    /// `log2(l)`: the number of window-offset bits per slot.
    pub(crate) log_l: u32,
    /// Fingerprint bits `k`.
    pub(crate) k: u32,
    /// Slot bits `q = k + 1 + log2(l)`.
    pub(crate) q: u32,
    /// Number of distinct fingerprints, `2^k - 1` (zero is reserved for
    /// "empty").
    pub(crate) fp_range: u64,
    /// Seed of the offset hash.
    pub(crate) off_seed: u64,
}

impl Geometry {
    pub(crate) fn new(slots: usize, l: u32, k: u32, off_seed: u64) -> Self {
        debug_assert!(l.is_power_of_two() && slots > l as usize);
        let log_l = l.trailing_zeros();
        Geometry {
            slots,
            windows: slots - l as usize + 1,
            l,
            log_l,
            k,
            q: k + 1 + log_l,
            fp_range: (1u64 << k) - 1,
            off_seed,
        }
    }

    #[inline(always)]
    pub(crate) fn slot_mask(&self) -> u64 {
        (1u64 << self.q) - 1
    }

    /// Splits a key hash into its fingerprint (in `1..=2^k - 1`) and its
    /// first window (in `0..W`).
    ///
    /// The window comes from the high bits of the hash (multiply-shift range
    /// reduction) and the fingerprint from the low 32 bits.
    #[inline(always)]
    pub(crate) fn derive(&self, hash: u64) -> (u32, usize) {
        let window = ((hash as u128 * self.windows as u128) >> 64) as usize;
        let fp = (((hash & 0xFFFF_FFFF) * self.fp_range) >> 32) as u32 + 1;
        (fp, window)
    }

    /// The signed offset between the two windows of fingerprint `fp`, in
    /// `1..=W - 1`: the second window is `offset` windows after the first
    /// one, cyclically.
    ///
    /// The fingerprint goes through a full-avalanche mixer first. A cheaper
    /// multiplicative hash `fp * a` is not good enough here: its offsets are
    /// additively structured (`offset(f + g) ~ offset(f) + offset(g)`), and
    /// when `a / 2^64` happens to be close to a fraction with a small
    /// denominator `d`, all offsets collapse onto multiples of `W / d`. The
    /// table then decomposes into small closed groups of windows that
    /// overflow independently, far below the load threshold.
    #[inline(always)]
    pub(crate) fn offset(&self, fp: u32) -> usize {
        let g = mix64(fp as u64 ^ self.off_seed);
        ((g as u128 * (self.windows as u128 - 1)) >> 64) as usize + 1
    }

    /// First window -> second window: `(w + offset) mod W`.
    #[inline(always)]
    pub(crate) fn forward(&self, w: usize, offset: usize) -> usize {
        let t = w + offset;
        if t >= self.windows {
            t - self.windows
        } else {
            t
        }
    }

    /// Second window -> first window: `(w - offset) mod W`.
    #[inline(always)]
    pub(crate) fn backward(&self, w: usize, offset: usize) -> usize {
        if w >= offset {
            w - offset
        } else {
            w + self.windows - offset
        }
    }

    /// Slot value of fingerprint `fp` stored through its window `choice`
    /// (0 = first, 1 = second) at in-window offset `j`.
    #[inline(always)]
    pub(crate) fn encode(&self, fp: u32, choice: u32, j: u32) -> u32 {
        fp | (choice << self.k) | (j << (self.k + 1))
    }

    /// Inverse of [`encode`](Self::encode): `(fp, choice, j)`.
    #[inline(always)]
    pub(crate) fn decode(&self, slot: u32) -> (u32, u32, u32) {
        (
            slot & self.fp_range as u32,
            (slot >> self.k) & 1,
            slot >> (self.k + 1),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn derive_and_offset_stay_in_range() {
        let mut state = 7u64;
        let mut next = move || crate::hash::next_rand(&mut state);
        for &slots in &[3usize, 4, 5, 7, 100, 1001, 65_537, 1 << 20] {
            for l in [2u32, 4] {
                if slots <= l as usize {
                    continue;
                }
                for k in [4u32, 7, 8, 13, 16, 27] {
                    let g = Geometry::new(slots, l, k, next());
                    for h in [0u64, 1, u64::MAX, u64::MAX - 1, 1 << 63, 0xFFFF_FFFF] {
                        let (fp, w) = g.derive(h);
                        assert!(fp >= 1 && (fp as u64) <= g.fp_range);
                        assert!(w < g.windows);
                    }
                    for _ in 0..2000 {
                        let (fp, w) = g.derive(next());
                        assert!(fp >= 1 && (fp as u64) <= g.fp_range);
                        assert!(w < g.windows);
                        let off = g.offset(fp);
                        assert!(off >= 1 && off < g.windows);
                        let alt = g.forward(w, off);
                        assert!(alt < g.windows && alt != w);
                        assert_eq!(g.backward(alt, off), w);
                        assert_eq!(g.forward(g.backward(w, off), off), w);
                    }
                    for fp in [1u32, g.fp_range as u32] {
                        let off = g.offset(fp);
                        assert!(off >= 1 && off < g.windows);
                    }
                }
            }
        }
    }

    #[test]
    fn encode_decode_round_trip() {
        for l in [2u32, 4] {
            for k in [4u32, 9, 16, 27] {
                let g = Geometry::new(64, l, k, 1);
                for fp in [1u32, 2, g.fp_range as u32] {
                    for c in 0..2 {
                        for j in 0..l {
                            let v = g.encode(fp, c, j);
                            assert!(v != 0 && (v as u64) <= g.slot_mask());
                            assert_eq!(g.decode(v), (fp, c, j));
                        }
                    }
                }
            }
        }
    }
}
