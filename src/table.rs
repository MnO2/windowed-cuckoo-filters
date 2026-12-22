//! Bit-packed slot storage.
//!
//! Slots are `q` bits wide and stored back to back in a little-endian byte
//! array: slot `i` occupies bits `[i*q, (i+1)*q)`. A window of `l` adjacent
//! slots is fetched with a single 64-bit (or 128-bit) load that covers it.
//!
//! The array carries [`PAD`] zero bytes past the payload, so a load that
//! starts anywhere inside the payload never runs off the end.

use std::alloc::{alloc_zeroed, Layout};

/// Trailing padding, large enough for a 16-byte load at the last payload byte.
const PAD: usize = 16;

#[derive(Clone)]
pub(crate) struct Table {
    bytes: Vec<u8>,
    payload_len: usize,
}

impl Table {
    /// An all-empty table holding `payload_len` payload bytes, or `None` if
    /// the memory for it cannot be allocated.
    pub(crate) fn zeroed(payload_len: usize) -> Option<Self> {
        Some(Table {
            bytes: zeroed_bytes(payload_len.checked_add(PAD)?)?,
            payload_len,
        })
    }

    /// A table initialised from serialized payload bytes.
    pub(crate) fn from_payload(payload: &[u8]) -> Self {
        let mut bytes = Vec::with_capacity(payload.len() + PAD);
        bytes.extend_from_slice(payload);
        bytes.resize(payload.len() + PAD, 0);
        Table {
            bytes,
            payload_len: payload.len(),
        }
    }

    /// The payload bytes (without padding).
    #[inline]
    pub(crate) fn payload(&self) -> &[u8] {
        &self.bytes[..self.payload_len]
    }

    /// Total heap bytes used, padding included.
    #[inline]
    pub(crate) fn allocated_bytes(&self) -> usize {
        self.bytes.len()
    }

    pub(crate) fn clear(&mut self) {
        self.bytes.fill(0);
    }

    /// Loads the 8 bytes that start at the byte containing bit position
    /// `bit`, shifted so that this bit is bit 0 of the result. The low
    /// `64 - (bit % 8)` bits of the result are valid table contents.
    #[inline(always)]
    pub(crate) fn load64(&self, bit: usize) -> u64 {
        let b = bit >> 3;
        let chunk: [u8; 8] = self.bytes[b..b + 8].try_into().unwrap();
        u64::from_le_bytes(chunk) >> (bit & 7)
    }

    /// 128-bit variant of [`load64`](Self::load64): the low
    /// `128 - (bit % 8)` bits of the result are valid table contents.
    #[inline(always)]
    pub(crate) fn load128(&self, bit: usize) -> u128 {
        let b = bit >> 3;
        let chunk: [u8; 16] = self.bytes[b..b + 16].try_into().unwrap();
        u128::from_le_bytes(chunk) >> (bit & 7)
    }

    /// Overwrites the `width`-bit field at bit position `bit` with `value`.
    /// Requires `(bit % 8) + width <= 64` and `value < 2^width`.
    #[inline(always)]
    pub(crate) fn store(&mut self, bit: usize, width: usize, value: u64) {
        debug_assert!((bit & 7) + width <= 64 && width < 64);
        let mask = (1u64 << width) - 1;
        debug_assert!(value & !mask == 0);
        let b = bit >> 3;
        let shift = bit & 7;
        let cell = &mut self.bytes[b..b + 8];
        let old = u64::from_le_bytes((&*cell).try_into().unwrap());
        let new = (old & !(mask << shift)) | (value << shift);
        cell.copy_from_slice(&new.to_le_bytes());
    }

    /// Hints the CPU to pull in the cache lines that a `load_bytes`-byte load
    /// at bit position `bit` will touch: the line of its first byte and the
    /// line of its last byte (which is the same one about 9 times out of 10).
    #[inline(always)]
    pub(crate) fn prefetch(&self, bit: usize, load_bytes: usize) {
        let first = self.bytes.as_ptr().wrapping_add(bit >> 3);
        prefetch(first);
        prefetch(first.wrapping_add(load_bytes - 1));
    }
}

/// `vec![0; len]`, except that a failed allocation is reported as `None`
/// instead of aborting the process.
///
/// Like `vec!`, this gets zeroed pages from the system without touching them,
/// so that a large table takes no time to create and no memory until it is
/// filled. Safe code cannot have both: after `try_reserve`, the memory has to
/// be zeroed by hand.
#[allow(unsafe_code)]
fn zeroed_bytes(len: usize) -> Option<Vec<u8>> {
    if len == 0 {
        return Some(Vec::new());
    }
    let layout = Layout::array::<u8>(len).ok()?;
    // SAFETY: `layout` has a non-zero size.
    let ptr = unsafe { alloc_zeroed(layout) };
    if ptr.is_null() {
        return None;
    }
    // SAFETY: `ptr` was just allocated by the global allocator with the
    // layout of `len` bytes, which is that of a `Vec<u8>` of capacity `len`,
    // and all `len` bytes are initialised (to zero).
    Some(unsafe { Vec::from_raw_parts(ptr, len, len) })
}

/// Issues a read prefetch for the cache line containing `ptr`.
///
/// Prefetches are pure hints: they never fault and have no architectural
/// effect, whatever the address, so this is sound for any pointer value.
#[inline(always)]
#[allow(unsafe_code)]
fn prefetch(ptr: *const u8) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: `_mm_prefetch` does not dereference its argument; SSE is part
    // of the x86_64 baseline.
    unsafe {
        use core::arch::x86_64::{_mm_prefetch, _MM_HINT_T0};
        _mm_prefetch::<_MM_HINT_T0>(ptr as *const i8);
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: `prfm` is a hint instruction that never faults and touches no
    // architectural state.
    unsafe {
        core::arch::asm!(
            "prfm pldl1keep, [{ptr}]",
            ptr = in(reg) ptr,
            options(nostack, preserves_flags, readonly)
        );
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        let _ = ptr;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zeroed_bytes_behaves_like_vec() {
        for len in [0usize, 1, 7, 16, 4096, 100_000] {
            let mut bytes = zeroed_bytes(len).unwrap();
            assert_eq!(bytes, vec![0u8; len]);
            // It is an ordinary vector: it can be written, grown and cloned.
            bytes.fill(0xFF);
            bytes.extend_from_slice(&[1, 2, 3]);
            assert_eq!(bytes.clone().len(), len + 3);
        }
        assert!(zeroed_bytes(isize::MAX as usize).is_none());
        assert!(zeroed_bytes(usize::MAX).is_none());
        assert!(Table::zeroed(usize::MAX).is_none());
    }

    fn gcd8(q: usize) -> usize {
        1 << (q.trailing_zeros().min(3))
    }

    #[test]
    fn store_then_load_round_trips_at_every_width() {
        let mut state = 0x1234_5678_9ABC_DEF0u64;
        let mut next = move || crate::hash::next_rand(&mut state);
        for q in 1..=30usize {
            let slots = 257usize;
            let mut table = Table::zeroed((slots * q).div_ceil(8)).unwrap();
            let mask = (1u64 << q) - 1;
            let mut shadow = vec![0u64; slots];
            for _ in 0..4000 {
                let i = (next() % slots as u64) as usize;
                let v = next() & mask;
                table.store(i * q, q, v);
                shadow[i] = v;
            }
            for (i, &v) in shadow.iter().enumerate() {
                assert_eq!(table.load64(i * q) & mask, v, "q={q} slot={i}");
                assert_eq!((table.load128(i * q) as u64) & mask, v, "q={q} slot={i}");
            }
            // Multi-slot fields, as used for whole windows.
            for l in [2usize, 4] {
                let width = l * q;
                for i in 0..slots - l {
                    let expect: u128 =
                        (0..l).fold(0, |acc, j| acc | (shadow[i + j] as u128) << (j * q));
                    if (8 - gcd8(q)) % 8 + width <= 64 {
                        let got = table.load64(i * q) as u128;
                        let m = if width == 64 {
                            u64::MAX as u128
                        } else {
                            (1u128 << width) - 1
                        };
                        assert_eq!(got & m, expect, "q={q} l={l} slot={i}");
                    }
                    if 7 + width <= 128 {
                        let got = table.load128(i * q);
                        assert_eq!(got & ((1u128 << width) - 1), expect, "q={q} l={l} slot={i}");
                    }
                }
            }
            // The padding must stay untouched.
            assert!(table.bytes[table.payload_len..].iter().all(|&b| b == 0));
        }
    }
}
