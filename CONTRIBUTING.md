# Contributing

Bug reports, measurements on other hardware and pull requests are welcome.

## Before you open a pull request

```bash
./scripts/verify.sh
```

checks the Lean proofs, audits their axioms, and runs every Rust test
including the differential test against the Lean model. It needs a Rust
toolchain and [elan](https://github.com/leanprover/elan); the Lean version is
pinned in `lean/lean-toolchain` and fetched automatically.

Also run

```bash
cargo fmt --check && cargo clippy --all-targets -- -D warnings
```

## Ground rules

- **The library has no dependencies.** Anything that needs other crates
  belongs in `comparison/`, which is a separate package.
- **The Lean model is the specification.** A change to what the filter *does*
  (placement order, eviction choice, overflow handling, hashing arithmetic)
  goes into `src/reference.rs`, `src/filter.rs` and
  `lean/WindowedCuckoo/Model.lean` together, and the proofs have to be
  repaired. See [`docs/verification.md`](docs/verification.md#7-keeping-model-and-code-in-sync).
  Changes to *how* it does it (storage, prefetching, batching) only need to
  keep the reference-model tests passing.
- **No `sorry`, no new axioms.** `lake build` enforces this through
  `lean/WindowedCuckoo/Audit.lean`.
- **Performance claims come with numbers.** Say what you ran
  (`cargo bench -- <keys>`), on what machine, before and after.

## Layout

See the repository layout section of the [README](README.md#repository-layout)
and the source map in [`docs/design.md`](docs/design.md#11-source-map).
