# Verification

This document says precisely what is proved about the filter, what is only
tested, and how the two are connected. The short version:

* The **algorithm** is modelled in Lean 4 and its correctness properties are
  **proved** for arbitrary operation sequences: no false negatives, an exact
  characterisation of positive answers, eviction preserving every stored key,
  failed insertions having no effect, and in-bounds slot arithmetic for
  arbitrary (not power-of-two) table sizes.
* The **Rust code** is **not** verified. It is tied to the Lean model by
  differential testing: the model is compiled to an executable, and after
  every operation of long random traces the two must agree on the entire
  table.

This is the approach known as verification-guided development, used for
example by AWS Cedar: a proved model plus differential testing of the
production implementation against it.

Contents:

1. [Reproducing everything](#1-reproducing-everything)
2. [The model](#2-the-model)
3. [What is proved](#3-what-is-proved)
4. [Axioms](#4-axioms)
5. [What is not proved](#5-what-is-not-proved)
6. [Differential testing](#6-differential-testing)
7. [Keeping model and code in sync](#7-keeping-model-and-code-in-sync)

## 1. Reproducing everything

```bash
./scripts/verify.sh
```

This runs `lake build` in `lean/` (checks every proof, runs the axiom audit,
builds the `wcf-model` executable) and then the complete Rust test-suite with
the differential test required rather than optional.

Requirements: a Rust toolchain (1.73 or newer) and
[elan](https://github.com/leanprover/elan), which fetches the Lean version
pinned in `lean/lean-toolchain`. The Lean project uses core Lean only — no
Mathlib, no network dependencies — and builds from scratch in about ten
seconds.

## 2. The model

`lean/WindowedCuckoo/Model.lean` is an executable, purely functional
transcription of the algorithm. It deliberately mirrors
[`src/reference.rs`](../src/reference.rs), the naive Rust implementation used
as a test oracle, line by line.

| Model | Meaning |
| --- | --- |
| `Params` | `slots`, window size `l`, fingerprint bits `k`, `maxKicks`, with `0 < l < slots`. Proofs are generic in `l`, not limited to 2 and 4. |
| `Entry := {fp, c, j}` | Contents of an occupied slot: fingerprint, choice bit, offset inside the window. |
| `Item := {fp, w}` | What the filter knows about a key: fingerprint and *first* window. |
| `Table := Array (Option Entry)` | The slot array; `none` is an empty slot. |
| `State` | Table, key count `len`, generator state `rng`, overflow copies. |
| `win`, `home` | The window of an item for a choice bit; the item of an entry found at a position. |
| `place`, `contains`, `findSlot`, `saturated` | Direct placement, lookup, the slot a removal clears, the saturation test. |
| `chooseVictim`, `walk`, `undo` | Lookahead and random choice, the eviction walk with its undo log, rollback. |
| `insert`, `remove` | The operations. |

The model is parametric in the hash functions: operations take an `Item` and
an offset function `off` with `off f < W`. `Concrete.lean` instantiates it
with the exact arithmetic of [`src/geometry.rs`](../src/geometry.rs) and
proves the range conditions.

Slot accesses in the model are total (out-of-range reads yield "empty",
out-of-range writes do nothing). That is a modelling convenience, not a
loophole: the invariant `WF` below implies that every access the algorithm
performs is in range, and all theorems about successful operations depend on
the writes actually happening.

### The abstract view

Everything is stated in terms of how many copies of an item the filter holds
(the parameters `P` and `off` are elided in this document's excerpts):

```lean
/-- Number of slots holding a copy of `id`. -/
def count (t : Table) (id : Item) : Nat

/-- Copies in the table plus overflow copies. -/
def total (st : State) (id : Item) : Nat := count st.tab id + st.overflow.count id
```

and of two invariants:

```lean
/-- Every stored entry lies inside the window it claims to belong to. -/
def WF (t : Table) : Prop :=
  t.size = P.slots ∧ ∀ p e, t[p]? = some (some e) → e.j < P.l ∧ e.j ≤ p ∧ p - e.j < P.W

/-- An item with overflow copies also has a copy in the table. -/
def OvInv (st : State) : Prop := ∀ id, id ∈ st.overflow → 0 < count st.tab id
```

## 3. What is proved

### Arbitrary operation sequences

`Reach st bag` holds for every state `st` reachable from the empty filter by
any interleaving of successful insertions, failed insertions, and removals of
keys that are currently stored; `bag` is the ghost multiset of keys inserted
and not yet removed. (Lookups do not change the state. Removing a key that is
*not* stored is outside the contract of any cuckoo filter and outside
`Reach`.)

```lean
/-- No false negatives. -/
theorem no_false_negatives (h : Reach P off ident st bag) (hx : x ∈ bag) :
    contains P off st.tab (ident x) = true

/-- A lookup succeeds iff some stored key has the same fingerprint and the
same first window. In particular, a false positive needs a collision on both. -/
theorem contains_iff_bag (h : Reach P off ident st bag) (y : Key) :
    contains P off st.tab (ident y) = true ↔ ∃ x, x ∈ bag ∧ ident x = ident y

/-- Removing a stored key always succeeds. -/
theorem remove_present (h : Reach P off ident st bag) (hx : x ∈ bag) :
    (remove P off st (ident x)).2 = true

/-- The counting fact behind the false-positive rate: at most `occupied`
distinct (fingerprint, window) pairs are accepted. -/
theorem accepted_le_occupied_reach (h : Reach P off ident st bag) (ids : List Item)
    (hnodup : ids.Nodup) (hvalid : ∀ id, id ∈ ids → id.w < P.W)
    (hacc : ∀ id, id ∈ ids → contains P off st.tab id = true) :
    ids.length ≤ occupied st.tab

theorem len_eq_bag            : st.len = bag.length
theorem occupied_add_overflow : occupied st.tab + st.overflow.length = st.len
theorem occupied_le_slots     : occupied st.tab ≤ P.slots
theorem overflow_count_le     : st.overflow.count id ≤ maxOverflow   -- 2^32 - 1
```

(Hypotheses `hoff : ∀ f, off f < P.W` and `hident : ∀ x, (ident x).w < P.W`
are omitted above for readability; `Concrete.lean` discharges them.)

`accepted_le_occupied_reach` gives the false-positive bound reported by
`WindowedCuckooFilter::false_positive_rate`: of the `W · (2^k − 1)` possible
items, at most `occupied` are accepted, so a key whose item is uniformly
distributed and independent of the stored keys is a false positive with
probability at most `occupied / (W · (2^k − 1))`.

### Single operations

| Theorem | Statement |
| --- | --- |
| `contains_iff` | Under `WF`: `contains t it = true ↔ 0 < count t it`. |
| `insert_ok` | A successful insertion preserves `WF` and `OvInv`, increases `total` of the inserted item by exactly one, leaves every other item's `total` unchanged, and increments `len`. This covers the whole eviction walk: **moving entries never changes which items are stored.** |
| `insert_fail` | A failed insertion leaves the table, `len` and the overflow unchanged. No hypotheses; it follows from `walk_undo`, so the rollback logic itself is what is proved. |
| `remove_ok` | A successful removal preserves the invariants and decreases `total` of that item by exactly one. |
| `remove_fail` | An unsuccessful removal leaves the state unchanged. |
| `remove_iff_contains` | A removal succeeds iff the lookup of the same item does. |
| `insert_saturated` | If the candidate slots are full, the item is saturated and it has fewer than `maxOverflow` overflow copies, the insertion succeeds through the overflow, without touching the table or the generator. |
| `insert_saturated_full` | If it already has `maxOverflow` overflow copies, the insertion fails and the whole state stays as it was. |
| `remove_overflow` | Removing an item that has overflow copies drops one of those and leaves the table alone. |
| `walk_victim_occupied` | Every slot the walk evicts from is occupied (the basis of a `debug_assert!` in the Rust code). |
| `walk_direct` | When the lookahead finds a candidate, the walk finishes in that round without advancing the generator. |
| `walk_undo` | Replaying the undo log restores the table the walk started from. |

### Arbitrary table sizes

```lean
theorem fwd_lt  (hw : w < W) (hd : d < W) : fwd W w d < W
theorem bwd_lt  (hw : w < W) (hd : d < W) : bwd W w d < W
theorem bwd_fwd (hw : w < W) (hd : d < W) : bwd W (fwd W w d) d = w
theorem fwd_bwd (hw : w < W) (hd : d < W) : fwd W (bwd W w d) d = w
theorem slot_lt (hw : w < P.W) (hj : j < P.l) : w + j < P.slots
```

Going from the first window to the second and back is the identity for
*every* number of windows `W`; this is what replaces the XOR trick of classic
cuckoo filters and removes the power-of-two restriction. Together with `WF`
these imply that every slot position computed by the algorithm is a valid
index.

### Slot encoding and concrete hashing

| Theorem | Statement |
| --- | --- |
| `dec_enc` | `dec k (enc k e) = e` when `e.fp < 2^k`. |
| `enc_lt` | `enc k e < 2^(k+1+b)` when `e.j < 2^b`: an entry fits in `q` bits. |
| `enc_pos` | `0 < enc k e` when `0 < e.fp`: an occupied slot is never all-zero, so "zero means empty" is unambiguous. |
| `stored_encoding` | Every occupied slot of a reachable state satisfies all three. |
| `cWindow_lt`, `cFp_pos`, `cFp_le`, `cOffset_pos`, `cOffset_lt` | The multiply-shift arithmetic of `geometry.rs` yields a window in `[0, W)`, a fingerprint in `[1, 2^k − 1]` and an offset in `[1, W − 1]`. |
| `cWindows_ne` | The two windows of a key are distinct. |
| `chooseVictim_lt`, `chooseVictim_ne` | The evicted candidate index is below `2l` and is never the excluded one. |
| `concrete_*` | The headline theorems restated for `cInsert` / `cContains` / `cRemove`, the functions the `wcf-model` executable runs. |

### Bit-parallel comparison

`Swar.lean` proves, for each of the 84 window shapes the implementation can
use (`l = 2` with `6 ≤ q ≤ 30` and `l = 4` with `7 ≤ q ≤ 30`; in 64-bit words
when `l·q ≤ 64` and in 128-bit words always), with the masks written out as
literals:

* `swar_zero_B_l_q` — with `y = x & MASK` and `e = (y − LO) & ~y & HI`: if no
  field of `y` is zero then `e = 0`; if field `j` is the first zero field, the
  low `(j+1)·q` bits of `e` are exactly the top bit of field `j`. Hence
  `e ≠ 0` iff the window has an empty slot, and `trailing_zeros(e)` locates
  the first one.
* `swar_match_B_l_q` — for `fp < 2^k` and either choice bit, field `j` of
  `(x ^ pattern) & MASK` is zero iff slot `j` of the window equals
  `fp | c << k | j << (k+1)`.
* `fieldIndex_top` — `field_index` maps the bit index `j·q + q − 1` back to
  `j`.

## 4. Axioms

`lean/WindowedCuckoo/Audit.lean` runs as part of `lake build` and fails the
build if any of the theorems of section 3 other than the bit-vector ones
depends on anything other than Lean's three standard axioms, `propext`, `Classical.choice` and
`Quot.sound` (in particular, on `sorry`):

```text
'WCF.concrete_no_false_negatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'WCF.concrete_contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WCF.concrete_insert_fail' depends on axioms: [propext, Quot.sound]
'WCF.concrete_accepted_le_occupied' depends on axioms: [propext, Classical.choice, Quot.sound]
'WCF.concrete_len' depends on axioms: [propext, Classical.choice, Quot.sound]
'WCF.concrete_stored_encoding' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The 168 bit-vector theorems in `Swar.lean` are different: they are discharged
by `bv_decide`, which bit-blasts the goal to SAT and has Lean's verified LRAT
checker validate the solver's certificate *as compiled code*. Each of them
therefore depends on one additional, automatically named reflection axiom
(`<theorem>._native.bv_decide.ax_…`) asserting that the compiled checker
accepted the certificate. The audit checks that these are the only extra
axioms and that no theorem outside the `Swar` module uses them. (The module is
split over several files, `lean/WindowedCuckoo/Swar/`, so that no single Lean
process has to run the SAT solver more than a few dozen times.)

## 5. What is not proved

* **That the Rust code implements the model.** There is no mechanical
  translation from the Rust source to Lean. The link is the differential test
  of section 6: strong evidence, not proof.
* **The storage layer and everything around the core algorithm**: bit-packed
  loads and stores (`src/table.rs`), prefetching, key hashing, the batch
  operations, serialization. These are covered by Rust tests only.
* **A formal link between the bit-parallel lemmas and the model.** The
  theorems in `Swar.lean` are standalone facts about fixed-width bit-vectors
  with literal masks. That the Rust code's masks are those literals, and that
  the bit-parallel routines therefore compute the model's `firstEmpty` and
  `find`, is established by tests (`swar_agrees_with_per_slot_scan` and the
  reference-model tests), not in Lean.
* **Probability.** The false-positive rate is supported by a counting bound,
  not by a probabilistic statement, and it assumes uniformly distributed
  hashes. Nothing is proved about *when* insertions succeed; that is the
  load-threshold theory of cuckoo hashing. The theorems say: if an insertion
  succeeds it is correct, and if it fails it has no effect.
* **Machine integers other than the slots and the overflow counts.** `len` is
  an unbounded number in the model. In the Rust code it is a `usize`, which is
  out of reach with 64 bits; with 32 bits an insertion that could make it wrap
  around is refused with `FilterFull`, which the model does not do.
* **The generator state after a failed insertion.** `insert_fail` covers the
  table, the length and the overflow; the eviction generator does advance
  during a failed walk.

## 6. Differential testing

`lean/Main.lean` builds `wcf-model`, which replays a trace through
`cInsert` / `cContains` / `cRemove` — the very definitions the theorems are
about, not a second copy. `tests/lean_differential.rs` generates random
traces, runs them through the real `WindowedCuckooFilter`, and compares the
executable's output with its own, line by line.

Trace format (decimal numbers; hashes, seed and generator state are 64-bit):

```text
<slots> <l> <k> <maxKicks> <offsetSeed> <rngState>
i <hash>        insert
c <hash>        contains
d <hash>        remove
```

After every operation both sides print

```text
<result 0|1> <len> <rngState> <digest> <overflowTotal>
```

where `digest` is an FNV-1a-style hash over all raw slot values in order,
and at the end every raw slot value and every overflow copy. Any divergence in
a result, in the placement of a single fingerprint, in an eviction choice, or
in the generator state shows up on the line where it happens.

The traces are built to reach the interesting paths. Keys come from a
universe only slightly larger than the table, so duplicates, removals of
stored keys and full tables are common, and one "popular" key is inserted
often enough to saturate. The current suite covers 42 table shapes (both
window sizes; narrow and wide slots; tables from `l + 1` to 2000 slots;
eviction budgets from 0 to 2000) and 116 000 operations, of which 44 625 are
failed insertions that exercise the rollback and 6 974 go to the overflow.
No trace is long enough to exhaust an overflow count (`2^32 − 1` copies); that
case is tested in `src/tests.rs`, against `src/reference.rs`, starting from a
serialized filter whose count is one short of the limit.

Because the input is the 64-bit *hash*, the test also covers the derivation of
fingerprint, windows and offset from the hash, and therefore the
correspondence between `geometry.rs` and `Concrete.lean`.

Independently of Lean, `src/tests.rs` compares the optimised filter with
`src/reference.rs` over every supported slot width, which is what covers the
bit-packing and the bit-parallel routines.

## 7. Keeping model and code in sync

A change to the algorithm has to be made in three places, in this order:

1. `src/reference.rs` — the readable specification;
2. `src/filter.rs` — the optimised implementation (`cargo test` compares it
   with the reference);
3. `lean/WindowedCuckoo/Model.lean` — and whatever proofs break.

`./scripts/verify.sh` then fails until all three agree. Changes that do not
affect behaviour (storage layout tricks, prefetching, batching) need no change
to the model, but they must keep the reference-model tests green.
