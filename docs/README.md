# Documentation

| Document | What it covers |
| --- | --- |
| [design.md](design.md) | How the filter works: slot layout, hashing, lookup, the eviction walk with lookahead and rollback, overflow counts, sizing, the serialization format, and every difference from the paper together with the measurement that motivated it. |
| [verification.md](verification.md) | The Lean 4 model, every theorem with its statement, the axioms the proofs depend on, what is *not* proved, and how the Rust code is tied to the model by differential testing. |
| [benchmarks.md](benchmarks.md) | Throughput from a million to a billion keys, a comparison with other Rust filter crates on the same machine, space in theory, the numbers reported in the paper, and what individual implementation choices buy. |

API documentation is generated from the source:

```bash
cargo doc --no-deps --open
```

Related READMEs: [the repository](../README.md) ([繁體中文](../README.zh-TW.md)),
[the Lean development](../lean/README.md), and
[the comparison benchmark](../comparison/README.md).
