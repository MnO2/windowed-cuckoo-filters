# Comparison with other Rust filters

A small standalone benchmark that runs `windowed-cuckoo-filter` and four other
approximate-membership filters from crates.io on the same machine with the
same keys, and prints a Markdown table.

It is a separate Cargo package (not a workspace member) so that the library
itself stays free of dependencies.

Results measured with it, and a discussion of them, are in
[`docs/benchmarks.md`](../docs/benchmarks.md#2-comparison-with-other-rust-filters).

| Crate | Data structure | Insert | Remove |
|---|---|:---:|:---:|
| `windowed-cuckoo-filter` (this repository) | (2, l) windowed cuckoo filter | yes | yes |
| [`cuckoofilter`](https://crates.io/crates/cuckoofilter) 0.5 | classic cuckoo filter: buckets of four 8-bit fingerprints, power-of-two table | yes | yes |
| [`fastbloom`](https://crates.io/crates/fastbloom) 0.17 | Bloom filter | yes | no |
| [`qfilter`](https://crates.io/crates/qfilter) 0.3 | rank-select quotient filter, power-of-two table | yes | yes |
| [`xorf`](https://crates.io/crates/xorf) 0.13 (`BinaryFuse8`) | binary fuse filter, static | no (built once from all keys) | no |

## Running it

```bash
cargo run --release
```

runs with one million keys. Key counts can be given explicitly:

```bash
cargo run --release -- 1000000 100000000
```

At `n` keys the benchmark needs about `16 n` bytes for the two key sets plus
the filter under test, and transiently about `25 n` more while `xorf` builds
its filter (roughly 4.5 GB in total for 100 million keys).

## What is measured

For every filter, with `n` distinct random `u64` keys inserted:

* **bits/key**: memory the filter actually allocated, from its own accounting
  method, divided by `n`;
* **FPR**: fraction of `n` other keys reported as present;
* **insert**, **lookup hit**, **lookup miss**, **remove**: million operations
  per second on one thread. For the static `BinaryFuse8`, "insert" is the
  construction of the whole filter.

## Rules of the comparison

* **Same keys, generated up front.** Key generation is never timed.
* **Same hash function.** Every filter that accepts a hasher gets aHash with
  fixed seeds. `xorf` takes `u64` keys and mixes them itself. One extra row
  shows this crate with its own default hasher.
* **Ordinary API.** One key at a time through the public API. The row marked
  `batch` is the exception: it uses this crate's prefetching `insert_batch` /
  `contains_batch`, to show what they add.
* **Sized for exactly `n` keys**, the way each crate documents. A filter that
  cannot take all `n` keys is rebuilt from scratch 25% larger and the notes
  column says so. No row is printed for a filter that lost a key; that all
  present keys are found is asserted.
* **Two accuracy classes.** Most rows target a false-positive rate of
  0.94 / 255 = 0.37%, which is this crate with 8-bit fingerprints (filters
  with a target-rate parameter are given exactly that value; `BinaryFuse8` is
  fixed at about 0.39%). `cuckoofilter` only comes with 8-bit slots and a rate
  of about 3%, so it is listed next to this crate configured with 8-bit slots.
* **Best of three** build-fill-lookup-remove cycles up to ten million keys, a
  single cycle above; within a cycle the lookup passes run twice.

The full description is in the header comment of [`src/main.rs`](src/main.rs).

## Reading the table

* Filters with power-of-two tables (`cuckoofilter`, `qfilter`) have a space
  cost that depends on where `n` falls between two powers of two. The key
  counts matter: `qfilter` sized for 1 000 000 keys allocates 2^21 slots,
  because 2^20 slots at its 95% load limit hold only 996 148.
* `qfilter` rounds the requested rate down to a whole number of remainder
  bits (9 bits for 0.37%), so it is both larger and more accurate than asked.
* Lookup speed of `cuckoofilter` and `fastbloom` differs a lot between hits
  and misses. The likely reason (not profiled) is that their lookups exit
  early at a data-dependent point (which slot matched, which bit was clear),
  which a branch predictor cannot learn for one of the two cases. The
  windowed filter compares both windows without branching, so its hit and
  miss columns are the same.
* Whether a filter fits in the CPU caches changes the picture completely (a
  filter for one million keys does, one for 100 million keys does not), so
  run the benchmark with the key count you care about.
