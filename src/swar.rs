//! Bit-parallel ("SIMD within a register") window operations.
//!
//! A window of `l` slots of `q` bits each is held in one machine word. The
//! classic zero-field test
//!
//! ```text
//! zero(x) = (x - LO) & !x & HI      LO = 0..01 in every field
//!                                   HI = 10..0 in every field
//! ```
//!
//! is non-zero exactly when some field of `x` is zero, and its lowest set bit
//! is the top bit of the *first* zero field (bits above it may be spurious,
//! because the subtraction borrows upwards out of a zero field). Both facts
//! are proved for every supported `(l, q)` in `lean/WindowedCuckoo/Swar.lean`.
//!
//! * `zero(x)` finds an empty slot (empty slots are all-zero).
//! * `zero(x ^ pattern)` finds a slot equal to the expected entry, where
//!   `pattern` holds the fingerprint, the choice bit and, in field `j`, the
//!   window offset `j`.

/// Precomputed masks for one word type.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Swar<W> {
    /// Lowest bit of every field.
    pub(crate) lo: W,
    /// Highest bit of every field.
    pub(crate) hi: W,
    /// Field `j` holds the window-offset bits of offset `j` (fingerprint and
    /// choice bit zero).
    pub(crate) offsets: W,
    /// The choice bit of every field.
    pub(crate) choice: W,
    /// The `l * q` bits that belong to the window.
    pub(crate) mask: W,
}

macro_rules! impl_swar {
    ($word:ty) => {
        impl Swar<$word> {
            /// Masks for windows of `l` slots with `k` fingerprint bits and
            /// `q` bits per slot. Returns all-zero masks if such a window
            /// does not fit in this word type.
            pub(crate) fn new(l: u32, q: u32, k: u32, usable_bits: u32) -> Self {
                if l * q > usable_bits {
                    return Swar {
                        lo: 0,
                        hi: 0,
                        offsets: 0,
                        choice: 0,
                        mask: 0,
                    };
                }
                let mut lo: $word = 0;
                let mut offsets: $word = 0;
                for j in 0..l {
                    lo |= (1 as $word) << (j * q);
                    offsets |= ((j as $word) << (k + 1)) << (j * q);
                }
                Swar {
                    lo,
                    hi: lo << (q - 1),
                    offsets,
                    choice: lo << k,
                    mask: <$word>::MAX >> (<$word>::BITS - l * q),
                }
            }

            /// Non-zero iff the window `x` has an empty slot; the lowest set
            /// bit is the top bit of the first empty slot.
            #[inline(always)]
            pub(crate) fn empty_bits(&self, x: $word) -> $word {
                let x = x & self.mask;
                x.wrapping_sub(self.lo) & !x & self.hi
            }

            /// The expected window contents for fingerprint `fp` stored with
            /// choice bit 0: field `j` is `fp | j << (k + 1)`.
            #[inline(always)]
            pub(crate) fn pattern(&self, fp: u32) -> $word {
                (fp as $word).wrapping_mul(self.lo) | self.offsets
            }

            /// Non-zero iff some slot of the window `x` equals the
            /// corresponding field of `pattern`; the lowest set bit is the
            /// top bit of the first such slot.
            #[inline(always)]
            pub(crate) fn match_bits(&self, x: $word, pattern: $word) -> $word {
                let d = (x ^ pattern) & self.mask;
                d.wrapping_sub(self.lo) & !d & self.hi
            }
        }
    };
}

impl_swar!(u64);
impl_swar!(u128);

/// Converts the bit index of a field's top bit (`j*q + q - 1`) into the field
/// index `j`, for windows of at most four fields, without dividing.
#[inline(always)]
pub(crate) fn field_index(top_bit: u32, q: u32) -> usize {
    (top_bit >= q) as usize + (top_bit >= 2 * q) as usize + (top_bit >= 3 * q) as usize
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive_first(fields: &[u64], pred: impl Fn(usize, u64) -> bool) -> Option<usize> {
        fields.iter().enumerate().position(|(j, &f)| pred(j, f))
    }

    #[test]
    fn swar_agrees_with_per_slot_scan() {
        let mut state = 0xC0FF_EE00_DEAD_BEEFu64;
        let mut next = move || crate::hash::next_rand(&mut state);
        for l in [2u32, 4] {
            let log_l = l.trailing_zeros();
            for q in (2 + log_l)..=30 {
                let k = q - 1 - log_l;
                let s64 = Swar::<u64>::new(l, q, k, 64);
                let s128 = Swar::<u128>::new(l, q, k, 121);
                let slot_mask = (1u64 << q) - 1;
                for round in 0..3000 {
                    // Random fields, biased towards zeros, ones and repeats so
                    // that the borrow-propagation corner cases are exercised.
                    let fp = ((next() % ((1u64 << k) - 1).max(1)) + 1) as u32;
                    let c = next() & 1;
                    let fields: Vec<u64> = (0..l as u64)
                        .map(|j| match next() % 6 {
                            0 => 0,
                            1 => 1,
                            2 => fp as u64 | (c << k) | (j << (k + 1)),
                            3 => fp as u64 | ((c ^ 1) << k) | (j << (k + 1)),
                            4 => slot_mask,
                            _ => next() & slot_mask,
                        })
                        .collect();
                    let expect_empty = naive_first(&fields, |_, f| f == 0);
                    let expect_match = naive_first(&fields, |j, f| {
                        f == (fp as u64 | (c << k) | ((j as u64) << (k + 1)))
                    });
                    // Garbage above the window must be ignored.
                    let mut x: u128 = if round % 2 == 0 || l * q == 128 {
                        0
                    } else {
                        !0
                    };
                    x = x.checked_shl(l * q).unwrap_or(0);
                    for (j, &f) in fields.iter().enumerate() {
                        x |= (f as u128) << (j as u32 * q);
                    }
                    if l * q <= 64 {
                        let x = x as u64;
                        let e = s64.empty_bits(x);
                        let got = (e != 0).then(|| field_index(e.trailing_zeros(), q));
                        assert_eq!(got, expect_empty, "empty64 l={l} q={q} {fields:x?}");
                        let pat = s64.pattern(fp) | if c == 1 { s64.choice } else { 0 };
                        let m = s64.match_bits(x, pat);
                        let got = (m != 0).then(|| field_index(m.trailing_zeros(), q));
                        assert_eq!(got, expect_match, "match64 l={l} q={q} {fields:x?}");
                    }
                    if l * q <= 121 {
                        let e = s128.empty_bits(x);
                        let got = (e != 0).then(|| field_index(e.trailing_zeros(), q));
                        assert_eq!(got, expect_empty, "empty128 l={l} q={q} {fields:x?}");
                        let pat = s128.pattern(fp) | if c == 1 { s128.choice } else { 0 };
                        let m = s128.match_bits(x, pat);
                        let got = (m != 0).then(|| field_index(m.trailing_zeros(), q));
                        assert_eq!(got, expect_match, "match128 l={l} q={q} {fields:x?}");
                    }
                }
            }
        }
    }
}
