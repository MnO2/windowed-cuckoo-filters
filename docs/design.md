# Design notes

This document describes how the filter works, where it follows the paper
(Schmitz, Zentgraf, Rahmann, [*Smaller and More Flexible Cuckoo
Filters*](https://arxiv.org/abs/2505.05847), ALENEX 2026), and where it
deliberately departs from it. Every departure is backed by a measurement that
can be reproduced with the tools in this repository.

Contents:

1. [The idea in one page](#1-the-idea-in-one-page)
2. [Slot layout and table geometry](#2-slot-layout-and-table-geometry)
3. [From a key to two windows](#3-from-a-key-to-two-windows)
4. [Lookup](#4-lookup)
5. [Insertion](#5-insertion)
6. [Removal](#6-removal)
7. [Overflow counts](#7-overflow-counts)
8. [Sizing](#8-sizing)
9. [Serialization format](#9-serialization-format)
10. [Differences from the paper](#10-differences-from-the-paper)
11. [Source map](#11-source-map)

## 1. The idea in one page

A cuckoo filter stores a short *fingerprint* of every key in a hash table.
Each key has a small number of slots it may live in; a lookup compares the
key's fingerprint against exactly those slots. If all of them are taken when a
key arrives, one occupant is evicted and moved to one of *its* other slots,
and so on (cuckoo hashing).

The classic design (Fan et al., 2014) has two weaknesses:

* **The table size must be a power of two.** The alternative location of a
  fingerprint is computed as `bucket XOR hash(fingerprint)`, which only stays
  in range for power-of-two sizes. A filter for `2^20 + 1` keys is therefore
  twice as large as one for `2^20` keys.
* **Every key has eight candidate slots** (two buckets of four). The
  false-positive rate is multiplied by the number of slots inspected, so three
  extra fingerprint bits are needed to compensate: `k + 3` bits per slot for a
  false-positive rate of `2^-k`.

The windowed cuckoo filter fixes both:

* **Signed offsets instead of XOR.** The second location is the first one
  plus a fingerprint-dependent offset, modulo the table size; going back
  subtracts it. One *choice bit* per slot records which direction applies.
  Any table size works.
* **Overlapping windows instead of disjoint buckets.** A key may be stored in
  any slot of two *windows* of `l` consecutive slots, where windows start at
  every slot position. Because neighbouring windows share slots, the table
  tolerates much higher load for the same `l`: windows of two reach 96.5%,
  where buckets of two only reach 89.7% (and buckets of four 98.0%). Windows
  of two inspect four slots per lookup instead of eight, which saves one bit
  per slot. A slot must remember its position inside its window
  (`log2 l` bits), since that can no longer be deduced from its address.

Neither the choice bit nor the offset bits are overhead: a lookup only accepts
a slot whose choice and offset bits match the place where it was found, so
they take part in the comparison exactly like fingerprint bits.

The result is `k + 2` bits per slot at a load of 0.94, about `1.06 · (k + 2)`
bits per key.

## 2. Slot layout and table geometry

```text
            bit:  q-1 .............. k+1 |  k  | k-1 ............ 0
                 +----------------------+-----+--------------------+
   one slot      |  window offset  j    |  c  |   fingerprint  fp  |
   (q bits)      |      log2(l) bits    |     |       k bits       |
                 +----------------------+-----+--------------------+

   q = k + 1 + log2(l)        fp in 1 ..= 2^k - 1   (0 means "empty")
                              c  = 0: stored through the key's first window
                                   1: stored through its second window
                              j  = position of this slot inside that window
```

Slots are packed back to back into a little-endian byte array: slot `i`
occupies bits `[i·q, (i+1)·q)`. There is no per-bucket padding and no
alignment requirement.

```text
   slots:     0     1     2     3     4     5     6    ...   s-1
            +-----+-----+-----+-----+-----+-----+-----+     +-----+
            |     |     |     |     |     |     |     | ... |     |
            +-----+-----+-----+-----+-----+-----+-----+     +-----+
   window 0 [-----------]
   window 1       [-----------]                 (l = 2)
   window 2             [-----------]
     ...
   window W-1                                         [-----------]

   W = s - l + 1 windows; window w covers slots w .. w + l - 1.
```

A stored entry `(fp, c, j)` at slot position `p` therefore lives in window
`p - j`, and that window is the first (`c = 0`) or second (`c = 1`) window of
its key. This is all that is needed to move an entry without knowing its key.

Supported shapes: `l ∈ {2, 4}`, `k ∈ 4..=28` (`l = 2`) or `4..=27` (`l = 4`),
i.e. at most 30 bits per slot, and any `s > l`.

## 3. From a key to two windows

```text
   key ──hasher──▶ h64 ──xor seed, mix64──▶ h
                                            │
          ┌─────────────────────────────────┴───────────────┐
          ▼                                                 ▼
   w0 = (h · W) >> 64                        fp = ((h mod 2^32) · (2^k − 1) >> 32) + 1
   first window, in [0, W)                   fingerprint, in [1, 2^k − 1]
                                                            │
                                                            ▼
                                   d = (mix64(fp xor offset_seed) · (W − 1) >> 64) + 1
                                   offset, in [1, W − 1]
                                                            │
          ┌─────────────────────────────────────────────────┘
          ▼
   w1 = (w0 + d) mod W        second window   (and  w0 = (w1 − d) mod W)
```

* The window comes from the high bits of the hash and the fingerprint from
  the low 32 bits, both by multiply-shift range reduction; there is no
  division and no power-of-two requirement anywhere.
* `d ≥ 1`, so the two windows are distinct, and `d ≤ W − 1`, so the modular
  addition and subtraction are a single conditional subtraction or addition.
* `mix64` is the SplitMix64 finalizer. Running it over the key hasher's
  output makes the filter robust against weak hashers (the test-suite fills a
  filter through an identity hasher).

### Why the offset hash is a full mixer

The first implementation used a cheaper multiplicative hash,
`d = ((fp · a mod 2^64) · (W − 1) >> 64) + 1`, in the spirit of the linear
hash functions used in the paper's implementation. Testing first-failure
loads over 200 seeds turned up one seed where the filter failed at a load of
0.79 instead of 0.95.

For that seed, `a / 2^64 = 0.92857166…`, within `2.4·10⁻⁷` of `13/14`.
Multiplying small integers by a number that close to a fraction with
denominator 14 yields only 14 distinct values (to the precision that matters
here), so *all* 255 fingerprints had offsets that were multiples of `W/14`.
The table decomposed into closed groups of 14 window neighbourhoods — about 97
slots each — that no eviction could ever leave. Each group is an independent
tiny cuckoo table with its own random load, and with 170 of them one
overflows long before the average load is high.

A multiplicative hash is also additively structured even when the multiplier
is not near-rational (`d(f + g) ≈ d(f) + d(g)`), which creates more short
cycles in the cuckoo graph than a random function would. A full-avalanche
mixer has neither problem and costs a handful of cycles on a path that is
dominated by a cache miss.

## 4. Lookup

A lookup of `(fp, w0, w1)` asks: does window `w0` hold `(fp, 0, j)` in its
slot `j`, or window `w1` hold `(fp, 1, j)` in its slot `j`, for some `j`?

Each window is fetched with one unaligned 64-bit load (`l·q ≤ 64` after
accounting for the bit offset within the first byte) or one 128-bit load
otherwise, and all of its slots are compared at once with the classic
zero-field test:

```text
   zero(x) = (x − LO) & ~x & HI          LO = 0…01 in every q-bit field
                                         HI = 10…0 in every q-bit field

   match   = zero((x xor pattern) & MASK)

   pattern, field j:  fp | c << k | j << (k + 1)
                      = (fp · LO) | OFFSETS | (c ? CHOICE : 0)
```

`zero(x)` is non-zero exactly when some field of `x` is zero, and its lowest
set bit is the top bit of the *first* zero field. (Higher bits may be
spurious, because the subtraction borrows upwards out of a zero field; only
the lowest one is ever used.) Both facts are proved in Lean for all 84
supported `(word size, l, q)` combinations.

The two windows are processed without a branch between them, so the CPU
issues both memory loads immediately and the two cache misses overlap.

The batch operations go one step further: they compute the windows of up to
32 keys, prefetch all of them, and only then compare. For filters that do not
fit in the cache this roughly doubles lookup throughput, because the misses of
many keys overlap. A window load can straddle a cache-line boundary (about one
time in ten), so both the first and the last byte of each load are prefetched.

## 5. Insertion

```text
   insert(fp, w0, w1):
     1. a free slot in window w0, else in w1?          → store, done
     2. all 2l candidate slots hold copies of this
        very item?                                      → count in overflow, done   (§7)
     3. eviction walk, at most max_kicks rounds:
          a. for every candidate slot, recover its occupant's two windows
             and prefetch the one that is not already cached
          b. is there an occupant with a free slot of its own?
               yes → evict the first such occupant: it goes to its free slot
                     and the carried item takes its place. done
               no  → evict a random occupant (never the slot the carried item
                     just came from); it becomes the carried item
     4. budget exhausted → undo every write in reverse, report FilterFull
```

**Step 1** looks at both windows before branching, so that their cache lines
are requested together. The first window is preferred, and within a window
the lowest free slot.

**Step 3** is the paper's random walk with one addition: the one-step
lookahead in (a) and (b). A plain random walk evicts a random occupant, then
discovers — one cache miss later — whether that occupant has anywhere to go,
and repeats. Looking at all `2l` occupants first costs the same number of
cache misses per round in wall-clock terms, because they are issued together,
but a round now succeeds if *any* of the occupants can move, not just the
one that happened to be picked.

| 10⁸ keys, design load | plain walk | with lookahead |
| --- | ---: | ---: |
| `l = 2`, single inserts (M/s) | 4.5 | 7.2 |
| `l = 2`, batch inserts (M/s) | 5.3 | 9.7 |
| `l = 4`, single inserts (M/s) | 10.2 | 15.5 |
| `l = 4`, batch inserts (M/s) | 13.7 | 25.9 |

The lookahead also reaches higher loads for the same budget: with 2000
rounds on a table of `2^24` slots, the first failure comes at a load of 0.955
instead of 0.947 (`l = 2`).

The lookahead is deterministic (the first suitable candidate in slot order
wins), and the random generator, a SplitMix64 sequence stored in the filter,
only advances in the fallback case. This makes the whole filter a
deterministic function of its seed and its operation sequence, which is what
allows the implementation to be compared state-for-state with the Lean model.

**Step 4.** Every overwritten slot is logged as `(position, previous value)`.
If the budget runs out, the log is replayed backwards, which restores the
table bit for bit. A failed insertion therefore has no effect on the set of
stored keys. (Classic implementations either lose the last evicted
fingerprint, which creates a false negative, or park it in a one-element
victim cache, after which the filter refuses all further insertions.)

### How full can the table get?

`cargo run --release --example load_limits` fills tables until the first
failure. Mean first-failure loads over many seeds (`k = 14`):

| slots | `l = 2`, 500 rounds | `l = 2`, 2000 | `l = 2`, 10000 | `l = 4`, 500 | `l = 4`, 2000 | `l = 4`, 10000 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2⁸ | 0.959 | 0.963 | 0.964 | 0.996 | 0.997 | 0.997 |
| 2¹² | 0.954 | 0.960 | 0.964 | 0.996 | 0.998 | 0.998 |
| 2¹⁶ | 0.949 | 0.958 | 0.963 | 0.995 | 0.997 | 0.998 |
| 2²⁰ | 0.944 | 0.955 | 0.962 | 0.994 | 0.996 | 0.998 |
| 2²⁴ | 0.941 | 0.955 | 0.961 | 0.992 | 0.996 | 0.998 |

The theoretical thresholds are 0.9650 (`l = 2`) and 0.9990 (`l = 4`)
(Walzer, 2023). The defaults — 2000 rounds, target loads of 0.94 and 0.975 —
leave a margin of about 1.5% and 2% below the measured first-failure loads of
large tables.

## 6. Removal

Removal finds the first slot holding the key's fingerprint with matching
choice and offset bits (first window first) and clears it, or, if the item
has overflow copies (§7), drops one of those instead and leaves the table
alone.

As with every cuckoo filter, only keys that were inserted may be removed.
Removing a key that was never inserted succeeds whenever the lookup of that
key would be a false positive, and then deletes the fingerprint of the key it
collides with.

## 7. Overflow counts

To the filter, a key *is* its pair (fingerprint, first window); call it an
*item*. Two keys with the same item are indistinguishable. An item has only
`2l` candidate slots, so the table can hold at most `2l` copies of it: four
for windows of two.

That limit is easy to hit by accident. With `n` keys at load `r`, the
expected number of items shared by five distinct keys is about

```text
   n · r⁴ / (120 · 2^(4k))
```

which is 0.2 for `k = 4`, `n = 2·10⁶` (measured: 9 of 40 filters failed to
reach their design capacity) and still 0.0015 for `k = 8`, `n = 10⁹`. The
fifth key cannot be stored by any sequence of evictions: every one of its
candidate slots holds an equal fingerprint that has the same four candidate
slots.

The filter therefore detects this case (*saturation*: every candidate slot
holds a copy of the very item being inserted) and counts the extra copy in a
side table, `(first window, fingerprint) → count`, instead of failing.

* **Lookups never consult the side table.** An item with a non-zero count
  always has a copy in the slot table as well: evictions only move copies
  around, and removal releases overflow copies before table copies. This
  invariant is proved in Lean (`OvInv`, `concrete_overflow_in_table`).
* **Removal** pays one predictable branch (`overflow_len == 0`) in the common
  case.
* A pleasant side effect: a key can be inserted billions of times, and removed
  equally often. The classic limit of `2 · bucket size` duplicates is gone.
* **Counts are 32 bits wide**, in memory and in the serialized form. Once an
  item has `2^32 − 1` overflow copies, inserting it again reports `FilterFull`
  and changes nothing. A count that wrapped around instead would forget copies
  that are still stored, and later removals would then empty the table too
  early: a false negative.

The side table is a `BTreeMap` and is expected to be empty or tiny. If keys
are adversarial (millions of distinct keys engineered to share an item) it
grows by one entry per saturated item, not per key.

Saturation is the dominant structural failure for short fingerprints, but not
the only one. With windows of two and very few distinct fingerprints, larger
groups of keys competing for too few slots also appear (for example seven
keys across two adjacent windows with equal fingerprints). Measured failures
to reach design capacity, *with* overflow counts, default sizing:

| | `n` = 2·10³ | 2·10⁴ | 2·10⁵ | 2·10⁶ | 2·10⁷ |
| --- | ---: | ---: | ---: | ---: | ---: |
| `l = 2`, `k = 4` | 0 / 4000 | 3 / 1000 | 1 / 200 | 4 / 40 | 3 / 6 |
| `l = 2`, `k = 5` | 0 / 4000 | 0 / 1000 | 0 / 200 | 0 / 40 | 0 / 6 |
| `l = 2`, `k ≥ 6` | 0 / 4000 | 0 / 1000 | 0 / 200 | 0 / 40 | 0 / 6 |
| `l = 4`, `k ≥ 4` | 0 / 4000 | 0 / 1000 | 0 / 200 | 0 / 40 | 0 / 6 |

Hence the guidance: with windows of two use `k ≥ 7` for large filters (the
automatic choice from a false-positive rate never goes below 6), and use
windows of four for very short fingerprints.

## 8. Sizing

`Builder::capacity(n)` allocates

```text
   slots = ceil(n / max_load) + 2·ceil(sqrt(n)) + 8 + (l − 1)
```

* `max_load` defaults to 0.94 (`l = 2`) or 0.975 (`l = 4`).
* The `2·sqrt(n) + 8` term is for small tables. The load at which a random
  table first fails fluctuates with a standard deviation proportional to
  `1/sqrt(slots)`; without the extra slots, tables for a few hundred keys
  failed to reach their capacity in several percent of trials. With it, the
  failure rate at capacity is below `10⁻⁴` down to a handful of keys, and the
  cost vanishes for large tables (0.2% at a million keys).
* `l − 1` accounts for the last window.

`Builder::slots(s)` bypasses all of this and uses exactly `s` slots.

## 9. Serialization format

`to_bytes` produces a self-describing, little-endian byte string. The format
is versioned by the fourth magic byte.

| offset | size | field |
| ---: | ---: | --- |
| 0 | 4 | magic `"WCF"`, format version `1` |
| 4 | 1 | window size `l` |
| 5 | 1 | fingerprint bits `k` |
| 6 | 2 | reserved, zero |
| 8 | 8 | number of slots |
| 16 | 8 | number of keys (`len`) |
| 24 | 8 | design capacity |
| 32 | 8 | seed |
| 40 | 4 | eviction budget (`max_kicks`), at most 2²⁰ |
| 44 | 4 | number of overflow entries `m` |
| 48 | `ceil(slots·q / 8)` | the slot table, bit-packed as in §2 |
| … | `16·m` | overflow entries: first window (`u64`), fingerprint (`u32`), count (`u32`), strictly ascending |

`from_bytes` validates everything, in time linear in the table size: header
ranges, exact length, zero padding bits, that every occupied slot has a
non-zero fingerprint and lies inside the window it claims (`j ≤ position` and
`position − j < W`), that every overflow entry is in range and has a copy in
the table, and that `len` equals occupied slots plus overflow counts. A filter
decoded from untrusted bytes therefore satisfies the same invariants as one
built through the API; in particular it cannot index out of bounds later.

The header parameters go through the same check as those given to the builder
(`Params::new` in `src/params.rs`), so the two cannot disagree. It also limits
the eviction budget to 2²⁰ rounds. The undo log of a walk takes 16 bytes per
round, so without a limit a serialized filter of a few hundred bytes could
make a single insertion run for minutes and allocate up to 64 GiB.

The key hasher is not serialized. The default hasher is deterministic and its
algorithm is fixed, so filters built with it can be reloaded on other
machines. The exception is keys that contain slices or arrays of multi-byte
integers: the standard library feeds those to the hasher as raw memory, so
their hashes depend on the byte order of the machine.

## 10. Differences from the paper

| | Paper | This implementation | Why |
| --- | --- | --- | --- |
| Offset hash | linear hash of the fingerprint | SplitMix64 finalizer of the fingerprint | A multiplicative hash can collapse all offsets onto a few values (§3). |
| Eviction | random walk | random walk with one-step lookahead | 1.6–1.9× insert throughput at DRAM scale, higher reachable load (§5). |
| Failed insertion | not specified | rolled back exactly | No key is ever lost; the property is provable (§5). |
| More than `2l` equal items | insertion fails | counted in an overflow table | Otherwise large filters with short fingerprints fail below capacity (§7). |
| Small tables | sized by load only | `2·sqrt(n) + 8` extra slots | Small tables fluctuate more around the threshold (§8). |
| Eviction budget / target load | 10 000 steps, 0.98 × threshold | 2 000 rounds, threshold − 2.5% | Lookahead rounds are worth several plain steps. |
| Parallelism | independent sub-filters with one writer thread each | none built in; lookups are `&self` and lock-free | Sharding is easy to add on top and policy-dependent. |
| Implementation | Python + numba, parameters fixed at JIT time | Rust, parameters chosen at run time | — |

Everything else — the slot layout, the signed offset with a choice bit, the
window-offset bits, the bit-parallel comparison, zero as the empty marker —
follows the paper.

## 11. Source map

| File | Contents |
| --- | --- |
| `src/filter.rs` | The filter: builder, operations, eviction walk, overflow, serialization. |
| `src/params.rs` | The parameters of a filter and all limits on them, shared by the builder and deserialization. |
| `src/geometry.rs` | Hash → fingerprint and windows; slot encoding. Mirrored by `lean/WindowedCuckoo/Concrete.lean`. |
| `src/swar.rs` | Bit-parallel window comparison. Proved in `lean/WindowedCuckoo/Swar.lean`. |
| `src/table.rs` | Bit-packed slot storage, its allocation, and prefetch (the last two hold the only `unsafe` in the crate). |
| `src/hash.rs` | `mix64`, the eviction generator, the default key hasher. |
| `src/reference.rs` | Naive slot-by-slot implementation; test oracle and the direct counterpart of the Lean model. |
| `lean/WindowedCuckoo/Model.lean` | The executable Lean model. |
