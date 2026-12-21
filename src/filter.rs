//! The windowed cuckoo filter.

use core::fmt;
use core::hash::{BuildHasher, Hash};
use std::collections::BTreeMap;

use crate::geometry::{Geometry, MAX_SLOT_BITS};
use crate::hash::{mix64, next_rand, DefaultHashBuilder};
use crate::swar::{field_index, Swar};
use crate::table::Table;

/// Smallest supported fingerprint size in bits.
pub const MIN_FINGERPRINT_BITS: u32 = 4;

/// Bits of a 64-bit window load.
const NARROW_BITS: u32 = 64;
/// Usable bits of a 128-bit window load (bit offsets within a byte go up to
/// 7, and slots are at most 30 bits wide).
const WIDE_BITS: u32 = 121;
/// Keys processed per prefetch round in the batch operations.
const BATCH: usize = 32;
/// "No candidate is excluded" marker for the eviction walk.
const NO_EXCLUSION: usize = usize::MAX;

const RNG_SEED_XOR: u64 = 0xD1B5_4A32_D192_ED03;
const OFFSET_SEED_ADD: u64 = 0xA076_1D64_78BD_642F;

const MAGIC: [u8; 4] = *b"WCF\x01";
const HEADER_LEN: usize = 48;
/// Serialized size of one overflow entry: window `u64`, fingerprint `u32`,
/// count `u32`.
const OVERFLOW_ENTRY_LEN: usize = 16;

/// Default cap on the length of an eviction walk.
pub const DEFAULT_MAX_KICKS: u32 = 2_000;

/// Largest supported fingerprint size for a given window size, or `None` if
/// the window size itself is unsupported.
pub const fn max_fingerprint_bits(window_size: u32) -> Option<u32> {
    match window_size {
        2 => Some(MAX_SLOT_BITS - 2),
        4 => Some(MAX_SLOT_BITS - 3),
        _ => None,
    }
}

/// The default target load (occupied slots / all slots) at which a filter
/// built with [`Builder::capacity`] holds exactly `capacity` keys.
///
/// These sit a little below the load thresholds of (2, l) windowed cuckoo
/// hashing (0.9650 for `l = 2`, 0.9990 for `l = 4`), so that eviction walks
/// stay short.
fn default_max_load(window_size: u32) -> f64 {
    if window_size == 2 {
        0.94
    } else {
        0.975
    }
}

/// Error returned when an insertion cannot find room for a key.
///
/// The filter is left exactly as it was before the failed call: every key
/// inserted earlier is still present, and the new key is not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilterFull;

impl fmt::Display for FilterFull {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("windowed cuckoo filter is full")
    }
}

impl std::error::Error for FilterFull {}

/// Error returned by the batch insertion methods.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchInsertError {
    /// Number of leading keys of the batch that were inserted before the
    /// filter became full. The key at this index, and all later ones, were
    /// not inserted.
    pub inserted: usize,
}

impl fmt::Display for BatchInsertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "windowed cuckoo filter became full after inserting {} keys of the batch",
            self.inserted
        )
    }
}

impl std::error::Error for BatchInsertError {}

/// Error returned by [`Builder::build`].
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum BuildError {
    /// Neither [`Builder::capacity`] nor [`Builder::slots`] was given.
    MissingCapacity,
    /// The window size is not 2 or 4.
    InvalidWindowSize(u32),
    /// The fingerprint size is outside the supported range for the chosen
    /// window size.
    InvalidFingerprintBits(u32),
    /// The requested false-positive rate is not in `(0, 1)` or needs more
    /// fingerprint bits than supported.
    InvalidFalsePositiveRate(f64),
    /// The maximum load is not in `(0, 1]`.
    InvalidMaxLoad(f64),
    /// The table would have fewer slots than `window_size + 1`, or more bits
    /// than fit in memory.
    InvalidSize,
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BuildError::MissingCapacity => f.write_str("no capacity or slot count given"),
            BuildError::InvalidWindowSize(l) => {
                write!(f, "unsupported window size {l} (expected 2 or 4)")
            }
            BuildError::InvalidFingerprintBits(k) => {
                write!(f, "unsupported fingerprint size of {k} bits")
            }
            BuildError::InvalidFalsePositiveRate(p) => {
                write!(f, "unsupported false-positive rate {p}")
            }
            BuildError::InvalidMaxLoad(r) => write!(f, "maximum load {r} is not in (0, 1]"),
            BuildError::InvalidSize => f.write_str("table size is too small or too large"),
        }
    }
}

impl std::error::Error for BuildError {}

/// Error returned when deserializing a filter fails.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DecodeError {
    /// The input is shorter than its header says, or has trailing bytes.
    Length,
    /// The input does not start with the filter magic bytes and version.
    Magic,
    /// The header holds parameters no filter can have.
    Parameters,
    /// The table contents violate the filter's structural invariants.
    Corrupt,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            DecodeError::Length => "serialized filter has the wrong length",
            DecodeError::Magic => "not a serialized windowed cuckoo filter (bad magic or version)",
            DecodeError::Parameters => "serialized filter has invalid parameters",
            DecodeError::Corrupt => "serialized filter table is corrupt",
        })
    }
}

impl std::error::Error for DecodeError {}

/// Configures and creates a [`WindowedCuckooFilter`].
///
/// ```
/// use windowed_cuckoo_filter::WindowedCuckooFilter;
///
/// let filter = WindowedCuckooFilter::builder()
///     .capacity(1_000_000)
///     .false_positive_rate(0.001)
///     .build()
///     .unwrap();
/// assert!(filter.capacity() >= 1_000_000);
/// ```
#[derive(Clone, Debug)]
pub struct Builder<S = DefaultHashBuilder> {
    capacity: Option<usize>,
    slots: Option<usize>,
    fingerprint_bits: u32,
    false_positive_rate: Option<f64>,
    window_size: u32,
    max_load: Option<f64>,
    max_kicks: u32,
    seed: u64,
    hasher: S,
}

impl Default for Builder<DefaultHashBuilder> {
    fn default() -> Self {
        Builder {
            capacity: None,
            slots: None,
            fingerprint_bits: 8,
            false_positive_rate: None,
            window_size: 2,
            max_load: None,
            max_kicks: DEFAULT_MAX_KICKS,
            seed: 0,
            hasher: DefaultHashBuilder,
        }
    }
}

impl<S> Builder<S> {
    /// Number of keys the filter must be able to hold. The table gets
    /// `capacity / max_load` slots (plus `window_size - 1`); any size works,
    /// there is no rounding to a power of two.
    pub fn capacity(mut self, capacity: usize) -> Self {
        self.capacity = Some(capacity);
        self
    }

    /// Exact number of slots in the table, for callers that budget memory
    /// rather than keys. Overrides [`capacity`](Self::capacity).
    pub fn slots(mut self, slots: usize) -> Self {
        self.slots = Some(slots);
        self
    }

    /// Fingerprint size `k` in bits (default 8). A slot takes
    /// `k + 1 + log2(window_size)` bits and the false-positive rate is about
    /// `load / (2^k - 1)`. Overrides
    /// [`false_positive_rate`](Self::false_positive_rate).
    ///
    /// Supported: `4..=28` for windows of two slots, `4..=27` for windows of
    /// four. With windows of two, fingerprints shorter than about 7 bits are
    /// only suitable for small filters: with so few distinct fingerprints,
    /// groups of keys that compete for the same few slots become likely as
    /// the filter grows, and insertions start to fail below capacity (for
    /// `k = 4`, in most filters beyond a few hundred thousand keys). Windows
    /// of four do not have this problem.
    pub fn fingerprint_bits(mut self, bits: u32) -> Self {
        self.fingerprint_bits = bits;
        self.false_positive_rate = None;
        self
    }

    /// Picks the smallest fingerprint size whose false-positive rate at full
    /// load is at most `rate`.
    pub fn false_positive_rate(mut self, rate: f64) -> Self {
        self.false_positive_rate = Some(rate);
        self
    }

    /// Window size `l`: 2 (default) or 4.
    ///
    /// * `2` is the most compact layout: `k + 2` bits per slot at a load of
    ///   0.94, i.e. about `1.06 * (k + 2)` bits per key.
    /// * `4` spends one more bit per slot but fills to 0.975 with much
    ///   shorter eviction walks, which makes insertions several times
    ///   faster near capacity.
    pub fn window_size(mut self, window_size: u32) -> Self {
        self.window_size = window_size;
        self
    }

    /// Target load in `(0, 1]` used to size the table from
    /// [`capacity`](Self::capacity). The defaults (0.94 for windows of 2,
    /// 0.975 for windows of 4) stay about 2.5% below the theoretical load
    /// thresholds; going higher saves space but makes insertions near
    /// capacity slower and eventually fail.
    pub fn max_load(mut self, max_load: f64) -> Self {
        self.max_load = Some(max_load);
        self
    }

    /// Maximum number of evictions a single insertion may perform before it
    /// gives up, rolls back, and reports [`FilterFull`] (default
    /// [`DEFAULT_MAX_KICKS`]).
    pub fn max_kicks(mut self, max_kicks: u32) -> Self {
        self.max_kicks = max_kicks;
        self
    }

    /// Seed mixed into key hashes, the offset hash and the eviction
    /// generator. Rebuilding a filter with another seed re-randomizes all
    /// placements.
    ///
    /// The seed does not affect the `*_hash` methods' interpretation of the
    /// hashes they are given, apart from the offset between the two windows.
    pub fn seed(mut self, seed: u64) -> Self {
        self.seed = seed;
        self
    }

    /// Uses `hasher` to hash keys instead of [`DefaultHashBuilder`].
    pub fn hasher<S2>(self, hasher: S2) -> Builder<S2> {
        Builder {
            capacity: self.capacity,
            slots: self.slots,
            fingerprint_bits: self.fingerprint_bits,
            false_positive_rate: self.false_positive_rate,
            window_size: self.window_size,
            max_load: self.max_load,
            max_kicks: self.max_kicks,
            seed: self.seed,
            hasher,
        }
    }

    /// Creates the filter.
    pub fn build(self) -> Result<WindowedCuckooFilter<S>, BuildError> {
        let l = self.window_size;
        let max_k = max_fingerprint_bits(l).ok_or(BuildError::InvalidWindowSize(l))?;
        let max_load = self.max_load.unwrap_or_else(|| default_max_load(l));
        if !(max_load > 0.0 && max_load <= 1.0) {
            return Err(BuildError::InvalidMaxLoad(max_load));
        }
        let k = match self.false_positive_rate {
            None => self.fingerprint_bits,
            Some(rate) => {
                if !(rate > 0.0 && rate < 1.0) {
                    return Err(BuildError::InvalidFalsePositiveRate(rate));
                }
                // Smallest k with max_load / (2^k - 1) <= rate.
                let needed = (max_load / rate + 1.0).log2().ceil();
                if needed > max_k as f64 {
                    return Err(BuildError::InvalidFalsePositiveRate(rate));
                }
                // Very short fingerprints make windows of two slots
                // unreliable in large filters (see `fingerprint_bits`), so
                // the automatic choice does not go below 6 bits there.
                let floor = if l == 2 { 6 } else { MIN_FINGERPRINT_BITS };
                (needed as u32).max(floor)
            }
        };
        if !(MIN_FINGERPRINT_BITS..=max_k).contains(&k) {
            return Err(BuildError::InvalidFingerprintBits(k));
        }
        let extra = l as usize - 1;
        let (slots, capacity) = match (self.slots, self.capacity) {
            (Some(slots), _) => {
                if slots <= l as usize {
                    return Err(BuildError::InvalidSize);
                }
                (slots, ((slots - extra) as f64 * max_load).floor() as usize)
            }
            (None, Some(capacity)) => {
                let needed = (capacity as f64 / max_load).ceil();
                if needed >= usize::MAX as f64 / 64.0 {
                    return Err(BuildError::InvalidSize);
                }
                // Small tables fluctuate more around the load threshold, so
                // they get proportionally more room: 2 * sqrt(n) + 8 extra
                // slots, which is negligible for large `n`.
                let slack = 2 * (capacity as f64).sqrt().ceil() as usize + 8;
                let slots = (needed as usize).max(capacity) + slack + extra;
                (slots, capacity)
            }
            (None, None) => return Err(BuildError::MissingCapacity),
        };
        let q = k + 1 + l.trailing_zeros();
        let payload_bits = slots
            .checked_mul(q as usize)
            .filter(|&bits| bits < usize::MAX / 2)
            .ok_or(BuildError::InvalidSize)?;
        let table = Table::zeroed(payload_bits.div_ceil(8));
        Ok(WindowedCuckooFilter::from_parts(
            slots,
            l,
            k,
            table,
            0,
            capacity,
            self.max_kicks,
            self.seed,
            self.hasher,
        ))
    }
}

/// A (2, l) windowed cuckoo filter: an approximate set of hashable keys with
/// insertion, lookup and deletion, no false negatives, and a tunable
/// false-positive rate.
///
/// See the [crate documentation](crate) for an overview.
#[derive(Clone)]
pub struct WindowedCuckooFilter<S = DefaultHashBuilder> {
    geo: Geometry,
    table: Table,
    /// Whether a whole window fits in one unaligned 64-bit load.
    narrow: bool,
    sw64: Swar<u64>,
    sw128: Swar<u128>,
    len: usize,
    capacity: usize,
    max_kicks: u32,
    seed: u64,
    /// State of the generator that picks eviction victims.
    rng: u64,
    /// Undo log of the eviction walk in progress: `(slot, previous value)`.
    log: Vec<(usize, u32)>,
    /// Overflow counts of saturated fingerprints, keyed by `(first window,
    /// fingerprint)`. See [`insert_overflow`](Self::insert_overflow).
    overflow: BTreeMap<(usize, u32), u32>,
    /// Sum of all overflow counts.
    overflow_len: usize,
    hasher: S,
}

impl WindowedCuckooFilter<DefaultHashBuilder> {
    /// Creates a filter for `capacity` keys with `fingerprint_bits`-bit
    /// fingerprints, windows of two slots and the default hasher.
    ///
    /// # Panics
    ///
    /// Panics if `fingerprint_bits` is not in `4..=28` or the table would
    /// not fit in memory. Use [`builder`](Self::builder) for a fallible
    /// version with more options.
    ///
    /// ```
    /// use windowed_cuckoo_filter::WindowedCuckooFilter;
    ///
    /// let mut filter = WindowedCuckooFilter::new(10_000, 12);
    /// filter.insert("hello").unwrap();
    /// assert!(filter.contains("hello"));
    /// assert!(filter.remove("hello"));
    /// assert!(!filter.contains("hello"));
    /// ```
    pub fn new(capacity: usize, fingerprint_bits: u32) -> Self {
        Self::builder()
            .capacity(capacity)
            .fingerprint_bits(fingerprint_bits)
            .build()
            .expect("invalid windowed cuckoo filter parameters")
    }

    /// Creates a filter for `capacity` keys whose false-positive rate at
    /// full load is at most `rate`.
    ///
    /// # Panics
    ///
    /// Panics if `rate` is not in `(0, 1)` or is smaller than about
    /// `2^-28`.
    pub fn with_false_positive_rate(capacity: usize, rate: f64) -> Self {
        Self::builder()
            .capacity(capacity)
            .false_positive_rate(rate)
            .build()
            .expect("invalid windowed cuckoo filter parameters")
    }

    /// Starts configuring a filter.
    pub fn builder() -> Builder<DefaultHashBuilder> {
        Builder::default()
    }

    /// Reconstructs a filter serialized with [`to_bytes`](Self::to_bytes)
    /// that was built with the default hasher.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, DecodeError> {
        Self::from_bytes_with_hasher(bytes, DefaultHashBuilder)
    }
}

impl<S> WindowedCuckooFilter<S> {
    #[allow(clippy::too_many_arguments)]
    fn from_parts(
        slots: usize,
        l: u32,
        k: u32,
        table: Table,
        len: usize,
        capacity: usize,
        max_kicks: u32,
        seed: u64,
        hasher: S,
    ) -> Self {
        let off_seed = mix64(seed.wrapping_add(OFFSET_SEED_ADD));
        let geo = Geometry::new(slots, l, k, off_seed);
        // A window starts at bit `w * q`, i.e. at a bit offset within its
        // first byte that is a multiple of gcd(q, 8). It can be fetched with
        // one 64-bit load iff the largest such offset plus the window width
        // fits; byte-aligned slots (q = 8, 16, 24) have no offset at all.
        let max_bit_offset = 8 - (1 << geo.q.trailing_zeros().min(3));
        let narrow = max_bit_offset + l * geo.q <= NARROW_BITS;
        WindowedCuckooFilter {
            geo,
            table,
            narrow,
            sw64: Swar::<u64>::new(l, geo.q, k, if narrow { NARROW_BITS } else { 0 }),
            sw128: Swar::<u128>::new(l, geo.q, k, if narrow { 0 } else { WIDE_BITS }),
            len,
            capacity,
            max_kicks,
            seed,
            rng: seed ^ RNG_SEED_XOR,
            log: Vec::new(),
            overflow: BTreeMap::new(),
            overflow_len: 0,
            hasher,
        }
    }

    // ------------------------------------------------------------------
    // Hash-level operations
    // ------------------------------------------------------------------

    /// Inserts a key given by its 64-bit hash.
    ///
    /// The hash must be well mixed (uniform over all 64 bits): the high bits
    /// select the window and the low 32 bits the fingerprint. Use
    /// [`mix64`](crate::mix64) if in doubt. The same hash function must be
    /// used for lookups and removals.
    ///
    /// Inserting a key that is already present adds another copy, so that
    /// it can be removed as many times as it was inserted.
    ///
    /// # Errors
    ///
    /// Returns [`FilterFull`] if no free slot was found within the eviction
    /// budget, or if the filter already holds more than `u32::MAX` copies of
    /// the key. The filter is then unchanged.
    #[inline]
    pub fn insert_hash(&mut self, hash: u64) -> Result<(), FilterFull> {
        let (fp, w0, w1) = self.candidates(hash);
        self.insert_item(fp, w0, w1)
    }

    /// Inserts a key given by its hash unless the filter already reports it
    /// as present. Returns `Ok(true)` if the key was inserted.
    ///
    /// Note that a false positive makes this skip the insertion, so filters
    /// filled this way must not be used with [`remove_hash`](Self::remove_hash).
    #[inline]
    pub fn insert_hash_if_absent(&mut self, hash: u64) -> Result<bool, FilterFull> {
        let (fp, w0, w1) = self.candidates(hash);
        if self.probe(fp, w0, w1) {
            return Ok(false);
        }
        self.insert_item(fp, w0, w1).map(|()| true)
    }

    /// Returns `true` if a key with this hash may be in the filter, and
    /// `false` if it definitely is not.
    #[inline]
    pub fn contains_hash(&self, hash: u64) -> bool {
        let (fp, w0, w1) = self.candidates(hash);
        self.probe(fp, w0, w1)
    }

    /// Removes one copy of the key with this hash. Returns `false` if no
    /// matching fingerprint was found.
    ///
    /// Only remove keys that were inserted before: removing a key that was
    /// never inserted can, on a fingerprint collision, remove another key's
    /// fingerprint and thereby cause a false negative for that key.
    #[inline]
    pub fn remove_hash(&mut self, hash: u64) -> bool {
        let (fp, w0, w1) = self.candidates(hash);
        let position = match self.find(w0, fp, 0) {
            Some(j) => w0 + j,
            None => match self.find(w1, fp, 1) {
                Some(j) => w1 + j,
                None => return false,
            },
        };
        // Copies beyond the ones in the table are released first, so that a
        // fingerprint with overflow copies always keeps one in the table.
        if self.overflow_len == 0 || !self.remove_overflow(fp, w0) {
            self.set_slot(position, 0);
        }
        self.len -= 1;
        true
    }

    /// Looks up many hashes at once: `out[i]` is set to
    /// `self.contains_hash(hashes[i])`.
    ///
    /// The lookups are interleaved with prefetches, which is considerably
    /// faster than calling [`contains_hash`](Self::contains_hash) in a loop
    /// once the filter is larger than the CPU caches.
    ///
    /// ```
    /// use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};
    ///
    /// let mut filter = WindowedCuckooFilter::new(1_000, 16);
    /// filter.insert_hash(mix64(1)).unwrap();
    ///
    /// let hashes = [mix64(1), mix64(2)];
    /// let mut present = [false; 2];
    /// filter.contains_hash_batch(&hashes, &mut present);
    /// assert_eq!(present, [true, false]);
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if the two slices differ in length.
    pub fn contains_hash_batch(&self, hashes: &[u64], out: &mut [bool]) {
        assert_eq!(hashes.len(), out.len(), "output length mismatch");
        let q = self.geo.q as usize;
        let load_bytes = self.load_bytes();
        let mut items = [(0u32, 0usize, 0usize); BATCH];
        for (hashes, out) in hashes.chunks(BATCH).zip(out.chunks_mut(BATCH)) {
            for (item, &hash) in items.iter_mut().zip(hashes) {
                *item = self.candidates(hash);
                self.table.prefetch(item.1 * q, load_bytes);
                self.table.prefetch(item.2 * q, load_bytes);
            }
            for (out, &(fp, w0, w1)) in out.iter_mut().zip(&items) {
                *out = self.probe(fp, w0, w1);
            }
        }
    }

    /// Inserts many hashes, prefetching their windows ahead of time.
    ///
    /// # Errors
    ///
    /// Stops at the first key that does not fit and reports how many were
    /// inserted before it.
    pub fn insert_hash_batch(&mut self, hashes: &[u64]) -> Result<(), BatchInsertError> {
        let q = self.geo.q as usize;
        let load_bytes = self.load_bytes();
        let mut items = [(0u32, 0usize, 0usize); BATCH];
        let mut inserted = 0;
        for hashes in hashes.chunks(BATCH) {
            for (item, &hash) in items.iter_mut().zip(hashes) {
                *item = self.candidates(hash);
                self.table.prefetch(item.1 * q, load_bytes);
                self.table.prefetch(item.2 * q, load_bytes);
            }
            for &(fp, w0, w1) in &items[..hashes.len()] {
                if self.insert_item(fp, w0, w1).is_err() {
                    return Err(BatchInsertError { inserted });
                }
                inserted += 1;
            }
        }
        Ok(())
    }

    // ------------------------------------------------------------------
    // Accessors
    // ------------------------------------------------------------------

    /// Number of keys stored: successful insertions minus successful
    /// removals, counting duplicates.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the filter holds no keys.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Number of keys the filter was sized for. Insertions beyond this may
    /// still succeed, with rapidly growing cost and failure probability.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Number of slots in the table.
    #[inline]
    pub fn slots(&self) -> usize {
        self.geo.slots
    }

    /// Window size: 2 or 4.
    #[inline]
    pub fn window_size(&self) -> u32 {
        self.geo.l
    }

    /// Fingerprint size in bits.
    #[inline]
    pub fn fingerprint_bits(&self) -> u32 {
        self.geo.k
    }

    /// Bits per slot: `fingerprint_bits + 1 + log2(window_size)`.
    #[inline]
    pub fn slot_bits(&self) -> u32 {
        self.geo.q
    }

    /// Fraction of slots in use, between 0 and 1.
    #[inline]
    pub fn load_factor(&self) -> f64 {
        (self.len - self.overflow_len) as f64 / self.geo.slots as f64
    }

    /// Heap memory used by the slot table, in bytes: `slots * slot_bits / 8`
    /// plus 16 bytes of padding.
    #[inline]
    pub fn memory_bytes(&self) -> usize {
        self.table.allocated_bytes()
    }

    /// Upper bound on the probability that a key which was never inserted is
    /// reported as present, at the current fill level and assuming uniform
    /// hashes: `occupied slots / (windows * (2^k - 1))`.
    ///
    /// The bound grows linearly as the filter fills up; at the design
    /// capacity it is about `max_load / (2^k - 1)`.
    ///
    /// ```
    /// use windowed_cuckoo_filter::WindowedCuckooFilter;
    ///
    /// let mut filter = WindowedCuckooFilter::new(10_000, 10);
    /// assert_eq!(filter.false_positive_rate(), 0.0);
    /// for key in 0..10_000u32 {
    ///     filter.insert(&key).unwrap();
    /// }
    /// // 0.94 / 1023 is about 0.09%.
    /// assert!(filter.false_positive_rate() < 0.001);
    /// ```
    pub fn false_positive_rate(&self) -> f64 {
        let occupied = self.len - self.overflow_len;
        occupied as f64 / (self.geo.windows as f64 * self.geo.fp_range as f64)
    }

    /// The seed the filter was built with.
    #[inline]
    pub fn seed(&self) -> u64 {
        self.seed
    }

    /// The hasher used for keys.
    #[inline]
    pub fn hasher(&self) -> &S {
        &self.hasher
    }

    /// Removes all keys, keeping the allocation.
    pub fn clear(&mut self) {
        self.table.clear();
        self.len = 0;
        self.overflow.clear();
        self.overflow_len = 0;
        self.rng = self.seed ^ RNG_SEED_XOR;
    }

    // ------------------------------------------------------------------
    // Serialization
    // ------------------------------------------------------------------

    /// Serializes the filter into a self-describing little-endian byte
    /// string: a 48-byte header, the bit-packed table, and the (normally
    /// empty) list of overflow counts.
    ///
    /// The hasher is not serialized; reload with a hasher that hashes keys
    /// identically (the default hasher always does).
    ///
    /// ```
    /// use windowed_cuckoo_filter::WindowedCuckooFilter;
    ///
    /// let mut filter = WindowedCuckooFilter::new(1_000, 12);
    /// filter.insert("persisted").unwrap();
    ///
    /// let bytes = filter.to_bytes();
    /// let restored = WindowedCuckooFilter::from_bytes(&bytes).unwrap();
    /// assert!(restored.contains("persisted"));
    /// assert_eq!(restored.len(), 1);
    /// ```
    pub fn to_bytes(&self) -> Vec<u8> {
        let payload = self.table.payload();
        let mut out = Vec::with_capacity(HEADER_LEN + payload.len());
        out.extend_from_slice(&MAGIC);
        out.push(self.geo.l as u8);
        out.push(self.geo.k as u8);
        out.extend_from_slice(&[0, 0]);
        out.extend_from_slice(&(self.geo.slots as u64).to_le_bytes());
        out.extend_from_slice(&(self.len as u64).to_le_bytes());
        out.extend_from_slice(&(self.capacity as u64).to_le_bytes());
        out.extend_from_slice(&self.seed.to_le_bytes());
        out.extend_from_slice(&self.max_kicks.to_le_bytes());
        out.extend_from_slice(&(self.overflow.len() as u32).to_le_bytes());
        debug_assert_eq!(out.len(), HEADER_LEN);
        out.extend_from_slice(payload);
        for (&(window, fp), &count) in &self.overflow {
            out.extend_from_slice(&(window as u64).to_le_bytes());
            out.extend_from_slice(&fp.to_le_bytes());
            out.extend_from_slice(&count.to_le_bytes());
        }
        out
    }

    /// Reconstructs a filter from [`to_bytes`](Self::to_bytes) output, using
    /// `hasher` for keys.
    ///
    /// The input is fully validated (in time linear in the table size), so
    /// untrusted bytes cannot produce a filter that panics or misbehaves
    /// structurally later on.
    pub fn from_bytes_with_hasher(bytes: &[u8], hasher: S) -> Result<Self, DecodeError> {
        if bytes.len() < HEADER_LEN {
            return Err(DecodeError::Length);
        }
        let (header, payload) = bytes.split_at(HEADER_LEN);
        if header[..4] != MAGIC {
            return Err(DecodeError::Magic);
        }
        let u64_at = |at: usize| u64::from_le_bytes(header[at..at + 8].try_into().unwrap());
        let l = header[4] as u32;
        let k = header[5] as u32;
        let slots = usize::try_from(u64_at(8)).map_err(|_| DecodeError::Parameters)?;
        let len = usize::try_from(u64_at(16)).map_err(|_| DecodeError::Parameters)?;
        let capacity = usize::try_from(u64_at(24)).map_err(|_| DecodeError::Parameters)?;
        let seed = u64_at(32);
        let max_kicks = u32::from_le_bytes(header[40..44].try_into().unwrap());
        let overflow_entries = u32::from_le_bytes(header[44..48].try_into().unwrap()) as usize;
        let max_k = max_fingerprint_bits(l).ok_or(DecodeError::Parameters)?;
        if !(MIN_FINGERPRINT_BITS..=max_k).contains(&k)
            || slots <= l as usize
            || header[6..8] != [0, 0]
        {
            return Err(DecodeError::Parameters);
        }
        let q = k + 1 + l.trailing_zeros();
        let payload_bits = slots
            .checked_mul(q as usize)
            .filter(|&bits| bits < usize::MAX / 2)
            .ok_or(DecodeError::Parameters)?;
        let payload_len = payload_bits.div_ceil(8);
        let overflow_bytes = overflow_entries
            .checked_mul(OVERFLOW_ENTRY_LEN)
            .ok_or(DecodeError::Length)?;
        if payload.len().checked_sub(payload_len) != Some(overflow_bytes) {
            return Err(DecodeError::Length);
        }
        let (payload, overflow) = payload.split_at(payload_len);
        let mut filter = Self::from_parts(
            slots,
            l,
            k,
            Table::from_payload(payload),
            len,
            capacity,
            max_kicks,
            seed,
            hasher,
        );
        // Structural invariants: unused trailing bits are zero, every
        // occupied slot has a non-zero fingerprint and lies inside the
        // window it claims to belong to, and `len` counts the occupied slots.
        if payload_bits % 8 != 0 && payload[payload.len() - 1] >> (payload_bits % 8) != 0 {
            return Err(DecodeError::Corrupt);
        }
        let mut occupied = 0usize;
        for position in 0..slots {
            let slot = filter.slot(position);
            if slot == 0 {
                continue;
            }
            let (fp, _, j) = filter.geo.decode(slot);
            let j = j as usize;
            if fp == 0 || j > position || position - j >= filter.geo.windows {
                return Err(DecodeError::Corrupt);
            }
            occupied += 1;
        }
        // Overflow entries: strictly ascending, in range, and only for
        // fingerprints that also have a copy in the table (which is what
        // keeps lookups correct without consulting the overflow counts).
        let mut previous = None;
        for entry in overflow.chunks_exact(OVERFLOW_ENTRY_LEN) {
            let window = u64::from_le_bytes(entry[..8].try_into().unwrap());
            let fp = u32::from_le_bytes(entry[8..12].try_into().unwrap());
            let count = u32::from_le_bytes(entry[12..].try_into().unwrap());
            let window = usize::try_from(window).map_err(|_| DecodeError::Corrupt)?;
            if window >= filter.geo.windows
                || fp == 0
                || fp as u64 > filter.geo.fp_range
                || count == 0
                || previous >= Some((window, fp))
            {
                return Err(DecodeError::Corrupt);
            }
            let alternative = filter.geo.forward(window, filter.geo.offset(fp));
            if !filter.probe(fp, window, alternative) {
                return Err(DecodeError::Corrupt);
            }
            previous = Some((window, fp));
            filter.overflow.insert((window, fp), count);
            filter.overflow_len = filter
                .overflow_len
                .checked_add(count as usize)
                .filter(|&total| total <= usize::MAX - slots)
                .ok_or(DecodeError::Corrupt)?;
        }
        if occupied.checked_add(filter.overflow_len) != Some(len) {
            return Err(DecodeError::Corrupt);
        }
        Ok(filter)
    }

    // ------------------------------------------------------------------
    // Internals
    // ------------------------------------------------------------------

    /// Fingerprint and both candidate windows of a key hash.
    #[inline(always)]
    fn candidates(&self, hash: u64) -> (u32, usize, usize) {
        let (fp, w0) = self.geo.derive(hash);
        let w1 = self.geo.forward(w0, self.geo.offset(fp));
        (fp, w0, w1)
    }

    /// Size in bytes of a window load.
    #[inline(always)]
    fn load_bytes(&self) -> usize {
        if self.narrow {
            8
        } else {
            16
        }
    }

    #[inline(always)]
    fn slot(&self, position: usize) -> u32 {
        let q = self.geo.q as usize;
        (self.table.load64(position * q) & self.geo.slot_mask()) as u32
    }

    #[inline(always)]
    fn set_slot(&mut self, position: usize, value: u32) {
        let q = self.geo.q as usize;
        self.table.store(position * q, q, value as u64);
    }

    /// Is `fp` stored in window `w0` with choice bit 0 or in window `w1`
    /// with choice bit 1? Branch-free over both windows, so the two cache
    /// lines are fetched in parallel.
    #[inline(always)]
    fn probe(&self, fp: u32, w0: usize, w1: usize) -> bool {
        let q = self.geo.q as usize;
        if self.narrow {
            let sw = &self.sw64;
            let pattern = sw.pattern(fp);
            let m0 = sw.match_bits(self.table.load64(w0 * q), pattern);
            let m1 = sw.match_bits(self.table.load64(w1 * q), pattern | sw.choice);
            (m0 | m1) != 0
        } else {
            let sw = &self.sw128;
            let pattern = sw.pattern(fp);
            let m0 = sw.match_bits(self.table.load128(w0 * q), pattern);
            let m1 = sw.match_bits(self.table.load128(w1 * q), pattern | sw.choice);
            (m0 | m1) != 0
        }
    }

    /// In-window offset of the first slot of window `w` that holds `fp` with
    /// the given choice bit.
    #[inline(always)]
    fn find(&self, w: usize, fp: u32, choice: u32) -> Option<usize> {
        let q = self.geo.q;
        let bit = w * q as usize;
        let top = if self.narrow {
            let sw = &self.sw64;
            let pattern = sw.pattern(fp) | if choice != 0 { sw.choice } else { 0 };
            let m = sw.match_bits(self.table.load64(bit), pattern);
            if m == 0 {
                return None;
            }
            m.trailing_zeros()
        } else {
            let sw = &self.sw128;
            let pattern = sw.pattern(fp) | if choice != 0 { sw.choice } else { 0 };
            let m = sw.match_bits(self.table.load128(bit), pattern);
            if m == 0 {
                return None;
            }
            m.trailing_zeros()
        };
        Some(field_index(top, q))
    }

    /// In-window offset of the first empty slot of window `w`.
    #[inline(always)]
    fn first_empty(&self, w: usize) -> Option<usize> {
        let q = self.geo.q;
        let bit = w * q as usize;
        let top = if self.narrow {
            let e = self.sw64.empty_bits(self.table.load64(bit));
            if e == 0 {
                return None;
            }
            e.trailing_zeros()
        } else {
            let e = self.sw128.empty_bits(self.table.load128(bit));
            if e == 0 {
                return None;
            }
            e.trailing_zeros()
        };
        Some(field_index(top, q))
    }

    /// Stores `fp` in the first empty slot of its first window `w0`, else of
    /// its second window `w1`. Returns `false` if both windows are full.
    #[inline(always)]
    fn place(&mut self, fp: u32, w0: usize, w1: usize) -> bool {
        // Look at both windows before branching so that their cache lines
        // are requested together.
        let e0 = self.first_empty(w0);
        let e1 = self.first_empty(w1);
        if let Some(j) = e0 {
            self.set_slot(w0 + j, self.geo.encode(fp, 0, j as u32));
            true
        } else if let Some(j) = e1 {
            self.set_slot(w1 + j, self.geo.encode(fp, 1, j as u32));
            true
        } else {
            false
        }
    }

    #[inline(always)]
    fn insert_item(&mut self, fp: u32, w0: usize, w1: usize) -> Result<(), FilterFull> {
        if self.place(fp, w0, w1) {
            self.len += 1;
            Ok(())
        } else if self.is_saturated(fp, w0, w1) {
            self.insert_overflow(fp, w0)
        } else {
            self.walk(fp, w0, w1)
        }
    }

    /// Does slot `position` hold a copy of the fingerprint `fp` whose two
    /// windows are `windows`?
    fn is_copy(&self, position: usize, fp: u32, windows: [usize; 2]) -> bool {
        let slot = self.slot(position);
        let (slot_fp, choice, j) = self.geo.decode(slot);
        slot != 0 && slot_fp == fp && position - j as usize == windows[choice as usize]
    }

    /// Do the `2l` candidate slots of a fingerprint all hold copies of that
    /// very fingerprint (same fingerprint, same windows)?
    #[cold]
    #[inline(never)]
    fn is_saturated(&self, fp: u32, w0: usize, w1: usize) -> bool {
        let windows = [w0, w1];
        let l = self.geo.l as usize;
        (0..2 * l).all(|index| {
            self.is_copy(
                windows[index >> self.geo.log_l] + (index & (l - 1)),
                fp,
                windows,
            )
        })
    }

    /// Inserts a copy of a saturated fingerprint (see
    /// [`is_saturated`](Self::is_saturated)) by counting it on the side.
    ///
    /// No eviction can ever make room in that situation, so without this the
    /// insertion would have to fail. That matters: with windows of two slots
    /// a fingerprint saturates after only four copies, and in a large filter
    /// with short fingerprints five *different* keys do occasionally share a
    /// window and a fingerprint (for `n` keys with probability about
    /// `n / (120 * 2^(4k))`: 0.15% for a billion keys at `k = 8`).
    ///
    /// Lookups never consult the overflow counts: a fingerprint with a
    /// non-zero count always has a copy in the table as well, because
    /// evictions only move copies around and [`remove_hash`](Self::remove_hash)
    /// releases overflow copies first.
    ///
    /// The copy is refused, changing nothing, if it could not be counted: a
    /// count that wrapped around would lose track of copies that are still
    /// stored.
    #[cold]
    #[inline(never)]
    fn insert_overflow(&mut self, fp: u32, w0: usize) -> Result<(), FilterFull> {
        let count = self.overflow.get(&(w0, fp)).map_or(0, |&count| count);
        // The second limit keeps `len`, which is at most `slots` larger than
        // `overflow_len`, in range. It only matters if `usize` has 32 bits.
        if count == u32::MAX || self.overflow_len >= usize::MAX - self.geo.slots {
            return Err(FilterFull);
        }
        self.overflow.insert((w0, fp), count + 1);
        self.overflow_len += 1;
        self.len += 1;
        Ok(())
    }

    /// Releases one overflow copy of the fingerprint `fp` with first window
    /// `w0`, if there is one.
    #[cold]
    #[inline(never)]
    fn remove_overflow(&mut self, fp: u32, w0: usize) -> bool {
        let Some(count) = self.overflow.get_mut(&(w0, fp)) else {
            return false;
        };
        *count -= 1;
        if *count == 0 {
            self.overflow.remove(&(w0, fp));
        }
        self.overflow_len -= 1;
        true
    }

    /// Eviction walk for a fingerprint whose `2l` candidate slots are all
    /// taken.
    ///
    /// Each round writes the carried fingerprint over one of its candidate
    /// slots and carries on with the fingerprint evicted from it, whose two
    /// windows are recovered from its slot position and its choice and
    /// window-offset bits.
    ///
    /// The slot is chosen with one step of lookahead: the windows of all
    /// candidate occupants are fetched together (so their cache misses
    /// overlap), and the first occupant that has a free slot of its own is
    /// evicted, which ends the walk. Only if there is none does the walk
    /// take a random step, to any candidate except the slot the carried
    /// fingerprint was itself just evicted from.
    ///
    /// If the budget of `max_kicks` rounds runs out, the walk is undone in
    /// reverse, which restores the table bit for bit.
    #[inline(never)]
    fn walk(&mut self, fp: u32, w0: usize, w1: usize) -> Result<(), FilterFull> {
        #[derive(Clone, Copy, Default)]
        struct Occupant {
            position: usize,
            slot: u32,
            windows: [usize; 2],
        }

        let geo = self.geo;
        let q = geo.q as usize;
        let load_bytes = self.load_bytes();
        let candidates = 2 * geo.l as usize;
        let mut fp = fp;
        let mut windows = [w0, w1];
        let mut excluded = NO_EXCLUSION;
        self.log.clear();
        for _ in 0..self.max_kicks {
            let mut occupants = [Occupant::default(); 8];
            for (index, occupant) in occupants[..candidates].iter_mut().enumerate() {
                let position = windows[index >> geo.log_l] + (index & (geo.l as usize - 1));
                let slot = self.slot(position);
                debug_assert!(slot != 0, "eviction walk hit an empty slot");
                let (occupant_fp, choice, j) = geo.decode(slot);
                let current = position - j as usize;
                let offset = geo.offset(occupant_fp);
                let windows = if choice == 0 {
                    [current, geo.forward(current, offset)]
                } else {
                    [geo.backward(current, offset), current]
                };
                // `current` is already cached; the other window usually is not.
                self.table
                    .prefetch(windows[1 - choice as usize] * q, load_bytes);
                *occupant = Occupant {
                    position,
                    slot,
                    windows,
                };
            }
            let direct = (0..candidates).find(|&index| {
                index != excluded && {
                    let [v0, v1] = occupants[index].windows;
                    self.first_empty(v0).is_some() || self.first_empty(v1).is_some()
                }
            });
            let index = match direct {
                Some(index) => index,
                None => {
                    let r = next_rand(&mut self.rng) >> 32;
                    if excluded == NO_EXCLUSION {
                        ((r * candidates as u64) >> 32) as usize
                    } else {
                        let i = ((r * (candidates as u64 - 1)) >> 32) as usize;
                        i + (i >= excluded) as usize
                    }
                }
            };
            let victim = occupants[index];
            let choice = (index >> geo.log_l) as u32;
            let j = (index & (geo.l as usize - 1)) as u32;
            self.log.push((victim.position, victim.slot));
            self.set_slot(victim.position, geo.encode(fp, choice, j));

            let (victim_fp, victim_choice, victim_j) = geo.decode(victim.slot);
            if self.place(victim_fp, victim.windows[0], victim.windows[1]) {
                self.len += 1;
                return Ok(());
            }
            debug_assert!(direct.is_none(), "lookahead promised a free slot");
            fp = victim_fp;
            windows = victim.windows;
            excluded = ((victim_choice as usize) << geo.log_l) | victim_j as usize;
        }
        while let Some((position, previous)) = self.log.pop() {
            self.set_slot(position, previous);
        }
        Err(FilterFull)
    }

    // ------------------------------------------------------------------
    // Hooks for differential testing against the Lean model
    // ------------------------------------------------------------------

    /// Raw contents of slot `index`. Not part of the stable API.
    #[doc(hidden)]
    pub fn debug_raw_slot(&self, index: usize) -> u32 {
        assert!(index < self.geo.slots);
        self.slot(index)
    }

    /// Internal parameters. Not part of the stable API.
    #[doc(hidden)]
    pub fn debug_params(&self) -> DebugParams {
        DebugParams {
            slots: self.geo.slots,
            window_size: self.geo.l,
            fingerprint_bits: self.geo.k,
            max_kicks: self.max_kicks,
            offset_seed: self.geo.off_seed,
            rng_state: self.rng,
        }
    }

    /// Overflow counts as `(first window, fingerprint, count)`, in
    /// ascending order. Not part of the stable API.
    #[doc(hidden)]
    pub fn debug_overflow(&self) -> Vec<(usize, u32, u32)> {
        self.overflow
            .iter()
            .map(|(&(window, fp), &count)| (window, fp, count))
            .collect()
    }

    #[cfg(test)]
    pub(crate) fn geometry(&self) -> Geometry {
        self.geo
    }
}

impl<S: BuildHasher> WindowedCuckooFilter<S> {
    /// The filter's 64-bit hash of `key`: the key hasher's output, seeded
    /// and passed through [`mix64`](crate::mix64).
    ///
    /// `filter.insert(&key)` is `filter.insert_hash(filter.hash_of(&key))`,
    /// and likewise for the other operations, so hashes can be computed once
    /// and reused.
    ///
    /// ```
    /// use windowed_cuckoo_filter::WindowedCuckooFilter;
    ///
    /// let mut filter = WindowedCuckooFilter::new(1_000, 12);
    /// let hash = filter.hash_of("key");
    /// filter.insert_hash(hash).unwrap();
    /// assert!(filter.contains("key"));
    /// assert!(filter.remove_hash(hash));
    /// ```
    #[inline]
    pub fn hash_of<T: Hash + ?Sized>(&self, key: &T) -> u64 {
        mix64(self.hasher.hash_one(key) ^ self.seed)
    }

    /// Inserts `key`.
    ///
    /// Inserting a key that is already present adds another copy, so that
    /// it can be removed as many times as it was inserted.
    ///
    /// ```
    /// use windowed_cuckoo_filter::WindowedCuckooFilter;
    ///
    /// let mut filter = WindowedCuckooFilter::new(1_000, 12);
    /// filter.insert(&(7u32, "any Hash type")).unwrap();
    /// filter.insert("twice").unwrap();
    /// filter.insert("twice").unwrap();
    /// assert_eq!(filter.len(), 3);
    /// ```
    ///
    /// # Errors
    ///
    /// Returns [`FilterFull`] if no free slot was found within the eviction
    /// budget, or if the filter already holds more than `u32::MAX` copies of
    /// `key`. The filter is then unchanged: all earlier keys are still
    /// present.
    #[inline]
    pub fn insert<T: Hash + ?Sized>(&mut self, key: &T) -> Result<(), FilterFull> {
        self.insert_hash(self.hash_of(key))
    }

    /// Inserts `key` unless the filter already reports it as present.
    /// Returns `Ok(true)` if it was inserted.
    ///
    /// Because a false positive suppresses the insertion, filters filled
    /// this way must not be used with [`remove`](Self::remove).
    #[inline]
    pub fn insert_if_absent<T: Hash + ?Sized>(&mut self, key: &T) -> Result<bool, FilterFull> {
        self.insert_hash_if_absent(self.hash_of(key))
    }

    /// Returns `true` if `key` may be in the filter and `false` if it
    /// definitely is not.
    ///
    /// Every key that was inserted and not removed is reported as present.
    /// A key that was never inserted is reported as present with probability
    /// at most [`false_positive_rate`](Self::false_positive_rate).
    #[inline]
    pub fn contains<T: Hash + ?Sized>(&self, key: &T) -> bool {
        self.contains_hash(self.hash_of(key))
    }

    /// Removes one copy of `key`. Returns `false` if the filter holds no
    /// matching fingerprint.
    ///
    /// Only remove keys that were inserted before: removing a key that was
    /// never inserted can, on a fingerprint collision, remove another key's
    /// fingerprint and cause a false negative for that key.
    ///
    /// ```
    /// use windowed_cuckoo_filter::WindowedCuckooFilter;
    ///
    /// let mut filter = WindowedCuckooFilter::new(1_000, 16);
    /// filter.insert("a").unwrap();
    /// filter.insert("a").unwrap();
    /// assert!(filter.remove("a"));
    /// assert!(filter.contains("a")); // one copy left
    /// assert!(filter.remove("a"));
    /// assert!(!filter.remove("a")); // nothing left to remove
    /// ```
    #[inline]
    pub fn remove<T: Hash + ?Sized>(&mut self, key: &T) -> bool {
        self.remove_hash(self.hash_of(key))
    }

    /// Looks up many keys at once: `out[i]` is set to
    /// `self.contains(&keys[i])`. Faster than individual lookups for filters
    /// larger than the CPU caches.
    ///
    /// ```
    /// use windowed_cuckoo_filter::WindowedCuckooFilter;
    ///
    /// let mut filter = WindowedCuckooFilter::new(1_000, 16);
    /// filter.insert_batch(&[10u64, 20, 30]).unwrap();
    ///
    /// let mut present = [false; 3];
    /// filter.contains_batch(&[10u64, 15, 20], &mut present);
    /// assert_eq!(present, [true, false, true]);
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if the two slices differ in length.
    pub fn contains_batch<T: Hash>(&self, keys: &[T], out: &mut [bool]) {
        assert_eq!(keys.len(), out.len(), "output length mismatch");
        let mut hashes = [0u64; BATCH];
        for (keys, out) in keys.chunks(BATCH).zip(out.chunks_mut(BATCH)) {
            for (hash, key) in hashes.iter_mut().zip(keys) {
                *hash = self.hash_of(key);
            }
            self.contains_hash_batch(&hashes[..keys.len()], out);
        }
    }

    /// Inserts many keys, prefetching their windows ahead of time.
    ///
    /// # Errors
    ///
    /// Stops at the first key that does not fit and reports how many were
    /// inserted before it.
    pub fn insert_batch<T: Hash>(&mut self, keys: &[T]) -> Result<(), BatchInsertError> {
        let mut hashes = [0u64; BATCH];
        let mut inserted = 0;
        for keys in keys.chunks(BATCH) {
            for (hash, key) in hashes.iter_mut().zip(keys) {
                *hash = self.hash_of(key);
            }
            match self.insert_hash_batch(&hashes[..keys.len()]) {
                Ok(()) => inserted += keys.len(),
                Err(e) => {
                    return Err(BatchInsertError {
                        inserted: inserted + e.inserted,
                    })
                }
            }
        }
        Ok(())
    }
}

impl<S> fmt::Debug for WindowedCuckooFilter<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WindowedCuckooFilter")
            .field("len", &self.len)
            .field("capacity", &self.capacity)
            .field("slots", &self.geo.slots)
            .field("window_size", &self.geo.l)
            .field("fingerprint_bits", &self.geo.k)
            .field("slot_bits", &self.geo.q)
            .finish_non_exhaustive()
    }
}

/// Internal parameters exposed for differential testing. Not part of the
/// stable API.
#[doc(hidden)]
#[derive(Clone, Copy, Debug)]
pub struct DebugParams {
    pub slots: usize,
    pub window_size: u32,
    pub fingerprint_bits: u32,
    pub max_kicks: u32,
    pub offset_seed: u64,
    pub rng_state: u64,
}
