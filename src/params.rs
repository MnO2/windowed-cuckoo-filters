//! The parameters of a filter and the limits on them.
//!
//! There are two ways to obtain a filter: building one and deserializing one.
//! Both get their parameters from [`Params::new`], so every limit is stated
//! and checked here, once.

/// Smallest supported fingerprint size in bits.
pub const MIN_FINGERPRINT_BITS: u32 = 4;

/// Largest supported slot width in bits.
const MAX_SLOT_BITS: u32 = 30;

/// Default cap on the length of an eviction walk.
pub const DEFAULT_MAX_KICKS: u32 = 2_000;

/// Largest supported cap on the length of an eviction walk (2^20).
///
/// A walk logs every eviction so that it can be undone. This limit keeps the
/// log of a single insertion within 16 MiB, whatever a serialized filter asks
/// for. It leaves plenty of room: with 10 000 evictions, the load a table
/// reaches is already within 0.5% of the theoretical threshold.
pub const MAX_KICKS_LIMIT: u32 = 1 << 20;

/// Largest supported fingerprint size for a given window size, or `None` if
/// the window size itself is unsupported.
pub const fn max_fingerprint_bits(window_size: u32) -> Option<u32> {
    match window_size {
        2 => Some(MAX_SLOT_BITS - 2),
        4 => Some(MAX_SLOT_BITS - 3),
        _ => None,
    }
}

/// Bits per slot, `q = k + 1 + log2(l)`: the fingerprint, the choice bit and
/// the window offset.
pub(crate) const fn slot_bits(l: u32, k: u32) -> u32 {
    k + 1 + l.trailing_zeros()
}

/// Parameters that a filter can have. The fields are private so that
/// [`Params::new`] is the only way to make one.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Params {
    slots: usize,
    l: u32,
    k: u32,
    max_kicks: u32,
    payload_bits: usize,
}

/// The parameter that [`Params::new`] objects to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ParamError {
    WindowSize,
    FingerprintBits,
    MaxKicks,
    Slots,
}

impl Params {
    /// Checks the parameters of a table of `slots` slots with windows of `l`
    /// slots, `k` fingerprint bits and at most `max_kicks` evictions per
    /// insertion.
    pub(crate) fn new(slots: usize, l: u32, k: u32, max_kicks: u32) -> Result<Self, ParamError> {
        let max_k = max_fingerprint_bits(l).ok_or(ParamError::WindowSize)?;
        if !(MIN_FINGERPRINT_BITS..=max_k).contains(&k) {
            return Err(ParamError::FingerprintBits);
        }
        if max_kicks > MAX_KICKS_LIMIT {
            return Err(ParamError::MaxKicks);
        }
        if slots <= l as usize {
            return Err(ParamError::Slots);
        }
        // Bit positions within the table are computed in `usize`.
        let payload_bits = slots
            .checked_mul(slot_bits(l, k) as usize)
            .filter(|&bits| bits < usize::MAX / 2)
            .ok_or(ParamError::Slots)?;
        Ok(Params {
            slots,
            l,
            k,
            max_kicks,
            payload_bits,
        })
    }

    /// Number of slots.
    pub(crate) fn slots(&self) -> usize {
        self.slots
    }

    /// Window size: 2 or 4.
    pub(crate) fn l(&self) -> u32 {
        self.l
    }

    /// Fingerprint bits.
    pub(crate) fn k(&self) -> u32 {
        self.k
    }

    /// Maximum number of evictions per insertion.
    pub(crate) fn max_kicks(&self) -> u32 {
        self.max_kicks
    }

    /// Size of the bit-packed slot table in bits.
    pub(crate) fn payload_bits(&self) -> usize {
        self.payload_bits
    }

    /// Size of the bit-packed slot table in bytes.
    pub(crate) fn payload_len(&self) -> usize {
        self.payload_bits.div_ceil(8)
    }
}
