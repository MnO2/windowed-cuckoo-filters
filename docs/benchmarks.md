# Benchmarks

All numbers on this page were measured on one machine and are meant to be
reproduced on yours; the commands are given with each table.

* **Machine:** Apple M4 Pro (12 cores), 24 GB RAM, macOS.
* **Toolchain:** rustc 1.97.0, `--release`, `codegen-units = 1`.
* **Everything is single-threaded**, and throughput is in **million
  operations per second**.

Contents:

1. [Throughput of this crate](#1-throughput-of-this-crate)
2. [Comparison with other Rust filters](#2-comparison-with-other-rust-filters)
3. [Space in theory](#3-space-in-theory)
4. [The numbers reported in the paper](#4-the-numbers-reported-in-the-paper)
5. [What the implementation choices buy](#5-what-the-implementation-choices-buy)

## 1. Throughput of this crate

```bash
cargo bench                          # 10^6 and 10^8 keys
```

```bash
cargo bench -- 1000000000 k=8        # a billion keys, k = 8 shapes only
```

The benchmark ([`benches/throughput.rs`](../benches/throughput.rs)) fills a
filter to its design capacity with random 64-bit hashes and then measures each
operation over all keys (lookups: over at most 2²⁶ keys spread across the
whole range). Hash generation is excluded from the timings.

| keys | `l` | `k` | bits/key | load | insert | insert, batch | insert, keyed | lookup hit | lookup miss | lookup mixed | lookup, batch | lookup, keyed | remove |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10⁶ | 2 | 8 | 10.66 | 0.938 | 30.3 | 34.5 | 28.5 | 323 | 346 | 329 | 365 | 193 | 126 |
| 10⁶ | 2 | 14 | 17.05 | 0.938 | 30.7 | 34.8 | 28.5 | 301 | 339 | 307 | 354 | 197 | 119 |
| 10⁶ | 4 | 8 | 11.30 | 0.973 | 57.7 | 69.4 | 50.7 | 315 | 351 | 333 | 383 | 198 | 159 |
| 10⁶ | 4 | 13 | 16.44 | 0.973 | 58.4 | 70.8 | 51.5 | 314 | 347 | 318 | 364 | 199 | 158 |
| 10⁸ | 2 | 8 | 10.64 | 0.940 | 7.5 | 10.4 | 7.2 | 51 | 51 | 55 | 111 | 44 | 29 |
| 10⁸ | 2 | 14 | 17.02 | 0.940 | 7.1 | 9.7 | 6.9 | 49 | 49 | 53 | 104 | 43 | 28 |
| 10⁸ | 4 | 8 | 11.28 | 0.975 | 14.9 | 26.8 | 14.0 | 51 | 51 | 54 | 109 | 44 | 33 |
| 10⁸ | 4 | 13 | 16.41 | 0.975 | 14.6 | 26.2 | 13.6 | 50 | 49 | 52 | 106 | 44 | 31 |
| 10⁹ | 2 | 8 | 10.64 | 0.940 | 6.6 | 9.1 | – | 50 | 54 | 51 | 97 | – | 27 |
| 10⁹ | 4 | 8 | 11.28 | 0.975 | 13.3 | 24.4 | – | 48 | 55 | 50 | 97 | – | 29 |

Columns:

* **insert / lookup / remove** use the `*_hash` methods with precomputed
  hashes; **keyed** goes through `insert(&u64)` / `contains(&u64)` and the
  default key hasher; **batch** uses `insert_hash_batch` /
  `contains_hash_batch`.
* **lookup mixed** is a random 50/50 interleaving of present and absent keys.

Reading the table:

* A filter for 10⁶ keys (1.3 MB) lives in the cache: a lookup takes about
  3 ns. From 10⁸ keys (133 MB) on, a lookup is two cache misses, issued
  together: about 20 ns. The batch API prefetches the windows of 32 keys
  before comparing any of them, which lets their misses overlap: about 10 ns.
  Going from 10⁸ to 10⁹ keys (1.3 GB) changes little.
* Hits and misses do the same work (both windows are always compared, without
  branching). Differences between those two columns are measurement order
  effects; at 10⁶ keys they amount to several percent.
* Insertion is the expensive operation of any cuckoo filter, because the
  table is filled to within a few percent of what is possible at all.
  Windows of four are 2–3× faster to fill than windows of two, at the price
  of one more bit per slot.
* Measurements up to 2·10⁷ keys are the best of three runs; larger ones are a
  single run for insert and remove and the best of two for lookups.

## 2. Comparison with other Rust filters

```bash
cd comparison && cargo run --release -- 1000000 100000000
```

[`comparison/`](../comparison) is a separate package that runs this crate and
four filter crates from crates.io on the same keys.

| Crate | Data structure | Insert | Remove |
| --- | --- | :---: | :---: |
| this crate | (2, l) windowed cuckoo filter | yes | yes |
| [`cuckoofilter`](https://crates.io/crates/cuckoofilter) 0.5 | classic cuckoo filter: buckets of four 8-bit fingerprints, power-of-two table | yes | yes |
| [`qfilter`](https://crates.io/crates/qfilter) 0.3 | rank-select quotient filter, power-of-two table | yes | yes |
| [`fastbloom`](https://crates.io/crates/fastbloom) 0.17 | Bloom filter | yes | no |
| [`xorf`](https://crates.io/crates/xorf) 0.13, `BinaryFuse8` | binary fuse filter | no: built once from all keys | no |

### Rules

* The same `n` random `u64` keys for every filter, generated up front; another
  `n` keys for negative lookups and for measuring the false-positive rate.
* Every filter is used through its ordinary one-key-at-a-time public API.
* **The same hash function for everyone**: every filter that accepts a hasher
  gets aHash with fixed seeds. (`xorf` takes `u64` keys and mixes them
  itself.) One extra row shows this crate with its own default hasher, and one
  with its batch API.
* Every filter is sized for exactly `n` keys in the way its documentation
  prescribes. If it cannot hold them, it is rebuilt 25% larger and the row
  says so. This did not happen in the runs below.
* Two accuracy classes, because `cuckoofilter` has a fixed fingerprint size:
  a target false-positive rate of 0.37% (this crate with `k = 8`), and 8-bit
  slots (this crate with `l = 4, k = 5`).
* Bits per key are what each filter actually allocated, by its own
  accounting.

### 100 million keys (the filter does not fit in the cache)

| filter | bits/key | FPR | insert | lookup hit | lookup miss | remove | notes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| **this crate**, `l=2, k=8` | 10.6 | 0.368% | 7.1 | 43.8 | 43.1 | 26.9 | aHash |
| **this crate**, `l=2, k=8` | 10.6 | 0.368% | 7.5 | 51.9 | 52.1 | 28.5 | its default hasher |
| **this crate**, `l=2, k=8`, batch API | 10.6 | 0.368% | 10.4 | 97.1 | 97.2 | 26.6 | aHash |
| **this crate**, `l=4, k=8` | 11.3 | 0.381% | 14.2 | 43.9 | 43.3 | 27.4 | aHash |
| `fastbloom` (Bloom) | 11.7 | 0.369% | 29.9 | 35.6 | 38.3 | n/a | aHash; no removal |
| `qfilter` (quotient) | 14.9 | 0.145% | 13.3 | 18.8 | 25.8 | 12.3 | aHash; `insert_duplicated`; power-of-two table |
| `xorf` `BinaryFuse8` (static) | 9.0 | 0.390% | 31.9 | 115.5 | 111.9 | n/a | "insert" is construction from all keys |
| `cuckoofilter` (classic cuckoo) | 10.7 | 2.32% | 20.1 | 28.3 | 39.7 | 27.7 | aHash; power-of-two table |
| **this crate**, `l=4, k=5` (8-bit slots) | 8.2 | 3.10% | 14.1 | 43.5 | 43.1 | 29.9 | aHash |
| **this crate**, `l=2, k=6` (8-bit slots) | 8.5 | 1.48% | 7.4 | 44.3 | 44.5 | 27.6 | aHash |

### 1 million keys (the filter fits in the cache)

| filter | bits/key | FPR | insert | lookup hit | lookup miss | remove | notes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| **this crate**, `l=2, k=8` | 10.7 | 0.368% | 30.0 | 195.7 | 195.5 | 91.4 | aHash |
| **this crate**, `l=2, k=8` | 10.7 | 0.362% | 30.4 | 227.6 | 228.8 | 99.2 | its default hasher |
| **this crate**, `l=2, k=8`, batch API | 10.7 | 0.368% | 35.8 | 284.3 | 279.2 | 90.9 | aHash |
| **this crate**, `l=4, k=8` | 11.3 | 0.379% | 52.5 | 195.6 | 195.4 | 116.5 | aHash |
| `fastbloom` (Bloom) | 11.7 | 0.362% | 194.3 | 213.7 | 94.3 | n/a | aHash; no removal |
| `qfilter` (quotient) | 23.3 | 0.090% | 59.4 | 61.7 | 102.0 | 42.8 | aHash; `insert_duplicated`; power-of-two table |
| `xorf` `BinaryFuse8` (static) | 9.0 | 0.390% | 56.8 | 681.9 | 695.5 | n/a | "insert" is construction from all keys |
| `cuckoofilter` (classic cuckoo) | 8.4 | 2.96% | 21.2 | 50.4 | 204.4 | 49.2 | aHash; power-of-two table |
| **this crate**, `l=4, k=5` (8-bit slots) | 8.2 | 3.10% | 51.7 | 196.1 | 195.8 | 115.5 | aHash |
| **this crate**, `l=2, k=6` (8-bit slots) | 8.5 | 1.50% | 28.6 | 195.6 | 195.6 | 91.5 | aHash |

### What the tables say

**Against a Bloom filter** (`fastbloom`, same false-positive rate): this crate
is 9% smaller and supports removal. Its lookups are faster once the filter is
out of cache (44 vs. 36–38, and 97 with the batch API) and, in cache, twice as
fast for absent keys and about equal for present ones. A Bloom filter inserts
four to six times faster. If you insert far more often than you query and
never delete, use a Bloom filter.

**Against the classic cuckoo filter** (`cuckoofilter`, 8-bit slots): the
power-of-two table shows clearly. A million keys happen to fill 2²⁰ slots to
95%, and the two filters are the same size (8.2 vs. 8.4 bits per key); a
hundred million keys fill 2²⁷ slots to only 75%, and the classic filter needs
10.7 bits per key where this crate needs 8.2. (Its lower false-positive rate
and faster insertion in that row come from the table being a quarter empty.)
In the worst case, just above a power of two, the classic filter is twice as
large. At equal load (the 10⁶ rows) this crate inserts 2.4× faster and looks
up present keys 4× faster.

**Against a quotient filter** (`qfilter`): smaller and two to three times
faster in every column. `qfilter` also has a power-of-two table and rounds the
requested rate to whole remainder bits, so it ends up both larger and more
accurate than asked for.

**Against a static binary fuse filter** (`xorf`): the binary fuse filter is
15% smaller and has the fastest lookups of all. It is the right choice
whenever the key set is known up front and never changes; it cannot insert or
remove.

**Hashing matters at this level.** With aHash this crate does 196 M lookups/s
in cache, with its own default hasher 228 M/s, and with precomputed hashes
(section 1) 320 M/s.

Two caveats. The keys are `u64`; with string keys, hashing dominates and the
filters move closer together. And every filter here has knobs that were left
at their defaults.

## 3. Space in theory

Bits per key for a false-positive rate of `2⁻ᵏ`, as `C · k` with the overhead
factors from the paper (Table 1) and from the respective publications:

| Filter | Bits per key | at `k = 8` | Dynamic | Removal | Size restriction |
| --- | --- | ---: | :---: | :---: | --- |
| information-theoretic minimum | `k` | 8.0 | | | |
| Bloom | `1.44 · k` | 11.5 | yes | no | none |
| classic cuckoo (2,4) | `1.05 · (k + 3)` | 11.6 | yes | yes | power of two: up to 2× more |
| quotient | `1.053 · (k + 2.125)` | 10.7 | yes | yes | power of two: up to 2× more |
| vector quotient | `1.075 · (k + 2.914)` | 11.7 | yes | yes | power of two: up to 2× more |
| **windowed cuckoo (2,2)** (this crate, `l = 2`) | `1.064 · (k + 2)` | 10.6 | yes | yes | none |
| **windowed cuckoo (2,4)** (this crate, `l = 4`) | `1.026 · (k + 3)` | 11.3 | yes | yes | none |
| XOR | `1.23 · k` | 9.8 | no | no | none |
| binary fuse (3-wise) | `1.13 · k` | 9.0 | no | no | none |

The factors for this crate are `1 / 0.94` and `1 / 0.975`, its default target
loads. (With a `k`-bit fingerprint its false-positive rate at capacity is
`0.94 / (2ᵏ − 1)`, slightly below `2⁻ᵏ`.)

The windowed filter's advantage over the classic one shrinks as `k` grows
(the saved bit matters less) and vanishes around `k ≈ 100`; for `k` between
6 and 14 it is 5–10%.

## 4. The numbers reported in the paper

Table 3 of the paper reports, for 2³⁰ slots at a target rate of `2⁻⁸`, single
thread, on an AMD Ryzen 9 9950X with the authors' implementation (Python
compiled with numba):

| | insert | lookup (50% hits) | overhead `C` |
| --- | ---: | ---: | ---: |
| paper, windowed (2,2) | 3.04 | 30.0 | 1.31 |
| paper, windowed (2,4) | 7.83 | 28.5 | 1.40 |
| paper, bucketed (2,4) (the classic layout) | 6.06 | 36.3 | 1.42 |
| this crate, `l = 2`, 10⁹ keys ≈ 2³⁰ slots | 6.6 (9.1 batch) | 51 (97 batch) | 1.33 |
| this crate, `l = 4`, 10⁹ keys ≈ 2³⁰ slots | 13.3 (24.4 batch) | 50 (97 batch) | 1.41 |

**These rows are not directly comparable**: different CPUs, different memory
systems, different languages. What can be said is that the space overhead
matches (the small difference is the paper's slightly higher target load,
0.9457 vs. 0.94), that lookup throughput is of the same order, and that
insertion is not slower despite the smaller eviction budget. The one-step
lookahead (next section) is the main algorithmic difference on the insert
path.

## 5. What the implementation choices buy

Each of these was an A/B measurement during development; the losing variant
is not in the code any more.

### One-step lookahead in the eviction walk

10⁸ keys, filled to the design load.

| | plain random walk | with lookahead | |
| --- | ---: | ---: | ---: |
| `l = 2`, insert | 4.5 | 7.2 | 1.6× |
| `l = 2`, insert, batch | 5.3 | 9.7 | 1.8× |
| `l = 4`, insert | 10.2 | 15.5 | 1.5× |
| `l = 4`, insert, batch | 13.7 | 25.9 | 1.9× |

In cache (10⁶ keys) the lookahead was the same speed or slightly faster: it
does more work per round but needs fewer rounds. It also raises the load
reachable with a given budget; see
[design.md](design.md#how-full-can-the-table-get).

### How a window is loaded and prefetched

Lookups of a `l = 2, k = 8` filter.

| | 10⁶ keys, single | 10⁸ keys, single | 10⁸ keys, batch |
| --- | ---: | ---: | ---: |
| unaligned 8-byte load at the window's first byte; prefetch that byte's line | 292 | 50 | 90 |
| prefer the aligned word when the window fits in it (fewer line crossings) | 264 | 50 | 99 |
| unaligned load; prefetch the lines of the load's first **and** last byte | 292 | 51 | 111 |

An unaligned 8-byte load straddles two cache lines about one time in nine. In
batch mode the second line was not prefetched, and that miss was paid in
full. Choosing the load address so as to avoid the crossing helps, but costs
instructions on every lookup; prefetching both ends costs nothing in the
single-key path and helps more. The third variant is the one in the code.

### Windows of two versus four

From the table in section 1 at 10⁸ keys: windows of four cost 6% more space
(11.28 vs. 10.64 bits per key at `k = 8`), insert 2.0× (single) to 2.6×
(batch) faster, and look up at the same speed. Windows of two are the default
because space is the point of this data structure; use four when insertion
throughput matters.
