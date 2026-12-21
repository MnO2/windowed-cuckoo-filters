# Lean 4 model and proofs

Core Lean only (no Mathlib, no network dependencies); toolchain pinned in
`lean-toolchain`.

What is proved, what is not, and how the Rust implementation is connected to
this model is explained in [`docs/verification.md`](../docs/verification.md).

```
lake build                      # checks every proof, runs the axiom audit, builds wcf-model
.lake/build/bin/wcf-model trace.txt
```

| File | Contents |
| --- | --- |
| `WindowedCuckoo/Model.lean` | Executable model: `place`, `contains`, `findSlot`, `saturated`, `walk` (lookahead + random eviction, undo log), `insert`, `remove`, overflow copies. Mirrors `src/reference.rs`. |
| `WindowedCuckoo/Arith.lean` | `fwd`/`bwd` (window ± offset mod `W`) stay in range and are mutually inverse for every `W`; every window slot is a valid index. |
| `WindowedCuckoo/Basic.lean` | Invariant `WF`, abstract view `count t id`, `occupied`, effect of one slot write on `count`. |
| `WindowedCuckoo/Spec.lean` | `contains_iff`, `total`, `OvInv`, `insert_ok`, `insert_fail` (rollback restores the table), `insert_saturated`, `insert_saturated_full`, `remove_ok`, `remove_fail`, `remove_iff_contains`, `walk_victim_occupied`, `walk_direct`, `accepted_le_occupied`. |
| `WindowedCuckoo/Trace.lean` | `Reach` (states reachable by any operation sequence, with ghost bag), `no_false_negatives`, `contains_iff_bag`, `accepted_le_occupied_reach`, `occupied_add_overflow`, `overflow_count_le`, `occupied_le_slots`. |
| `WindowedCuckoo/Encoding.lean` | Slot bit layout: `dec_enc`, `enc_lt`, `enc_pos`, `stored_encoding`. |
| `WindowedCuckoo/Concrete.lean` | The hash arithmetic of `src/geometry.rs` with range proofs, and the headline theorems restated for the concrete filter (`concrete_*`). |
| `WindowedCuckoo/Swar.lean`, `Swar/` | The bit-parallel zero-field / match tests of `src/swar.rs`, for all 84 supported (word size, `l`, `q`) shapes (`bv_decide`). `Swar/Basic.lean` holds the proof generator; the shapes are split over seven files so that no single Lean process runs the SAT solver more than a few dozen times. |
| `WindowedCuckoo/Audit.lean` | Build-time check that the headline theorems use only `propext`, `Classical.choice`, `Quot.sound`. |
| `Main.lean` | `wcf-model`: replays an operation trace through `cInsert` / `cContains` / `cRemove`. |

## Trace format of `wcf-model`

```
<slots> <l> <k> <maxKicks> <offsetSeed> <rngState>
i <hash>        insert
c <hash>        contains
d <hash>        remove
```

All numbers are decimal; `hash`, `offsetSeed` and `rngState` are 64-bit. For
each operation one line `<result 0|1> <len> <rngState> <digest> <overflowTotal>`
is printed, where the digest is FNV-1a over the raw slot values after the
operation (`acc = 0xcbf29ce484222325; acc = (acc ^ slot) * 0x100000001b3 mod 2^64`
in slot order) and `overflowTotal` is the number of overflow copies. The last
two lines are `final` followed by every raw slot value, and `overflow` followed
by `w:fp` for every overflow copy, sorted ascending by `(w, fp)`.
