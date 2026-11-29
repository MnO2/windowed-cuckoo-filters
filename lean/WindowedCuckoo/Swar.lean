/-
# The bit-parallel window operations (`src/swar.rs`)

The implementation inspects a whole window of `l` slots of `q` bits with a few
word operations instead of a loop:

```
zero(x)    = (x - LO) & !x & HI          LO = lowest bit of every field
match(x,p) = zero((x ^ p) & MASK)        HI = highest bit of every field
```

For every window shape the implementation can use, this file proves, with the
masks spelled out as literals:

* `swar_zero_B_l_q` – with `y = x & MASK` and `e = (y - LO) & !y & HI`:
    * if no field of `y` is zero then `e = 0`;
    * if field `j` is the *first* zero field, then the bits of `e` in fields
      `0..j` are exactly the top bit of field `j`.
  Hence `e ≠ 0` iff the window has a zero field, and `trailing_zeros(e)` is
  `j*q + q - 1` for the first zero field `j` (which `field_index` turns back
  into `j`, see `fieldIndex_top`).

* `swar_match_B_l_q` – for a fingerprint `fp < 2^k` and either choice bit, the
  pattern `fp * LO | OFFSETS [| CHOICE]` holds the entry
  `fp | c << k | j << (k+1)` in field `j`, so field `j` of `(x ^ pattern) & MASK`
  is zero iff slot `j` of the window equals that entry.

`B` is the word size (64 or 128 bits). Shapes covered: every `l ∈ {2, 4}` and
slot width `q` the filter supports (`6 ≤ q ≤ 30` for `l = 2`, `7 ≤ q ≤ 30` for
`l = 4`), in 64-bit words whenever `l * q ≤ 64` and in 128-bit words always.

These are finite statements about fixed-width bit-vectors and are discharged
by `bv_decide` (bit-blasting to SAT, with the certificate checked by Lean's
verified LRAT checker, run as compiled code). Unlike the rest of the
development, each of them therefore depends on one extra reflection axiom of
its own, `<theorem>._native.bv_decide.ax_…`, in addition to the three standard
ones (see `Audit.lean`). Nothing outside this file uses these theorems.
-/
import Lean.Elab.Command
import Std.Tactic.BVDecide

namespace WCF.Swar

/-- `field_index` from `src/swar.rs`: turns the bit index of a field's top bit
into the field index without dividing. -/
def fieldIndex (top q : Nat) : Nat :=
  (if q ≤ top then 1 else 0) + (if 2 * q ≤ top then 1 else 0) + (if 3 * q ≤ top then 1 else 0)

/-- `fieldIndex` inverts `j ↦ j*q + q - 1` for windows of up to four fields. -/
theorem fieldIndex_top {q j : Nat} (hq : 0 < q) (hj : j < 4) :
    fieldIndex (j * q + q - 1) q = j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  unfold fieldIndex
  rcases h with rfl | rfl | rfl | rfl <;> (repeat' split) <;> omega

/-
Each goal takes the SAT solver a fraction of a second on a desktop machine.
The solver timeout is nevertheless raised from its default of 10 seconds, so
that a slow or heavily loaded machine (a shared CI runner, say) cannot turn a
valid proof into a spurious build failure.
-/

open Lean Elab Command in
/-- `swar_shape B l q` states and proves `swar_zero_B_l_q` and
`swar_match_B_l_q` for `B`-bit words holding windows of `l` slots of `q` bits
(`l` a power of two, `k = q - 1 - log2 l` fingerprint bits). -/
elab "swar_shape " bits:num l:num q:num : command => do
  let B := bits.getNat
  let l := l.getNat
  let q := q.getNat
  let logL := Nat.log2 l
  let k := q - 1 - logL
  unless l * q ≤ B ∧ 0 < k ∧ l = 2 ^ logL do
    throwError "swar_shape: unsupported shape"
  let w : TSyntax `term := quote B
  let bv (n : Nat) : CommandElabM (TSyntax `term) := `(BitVec.ofNat $w $(quote n))
  let lo := (List.range l).foldl (fun acc j => acc + 2 ^ (j * q)) 0
  let offsets := (List.range l).foldl (fun acc j => acc + j * 2 ^ (k + 1) * 2 ^ (j * q)) 0
  let loT ← bv lo
  let hiT ← bv (lo * 2 ^ (q - 1))
  let maskT ← bv (2 ^ (l * q) - 1)
  let offsetsT ← bv offsets
  let choiceT ← bv (lo * 2 ^ k)
  let field (j : Nat) : CommandElabM (TSyntax `term) := bv ((2 ^ q - 1) * 2 ^ (j * q))
  let conj (ts : List (TSyntax `term)) : CommandElabM (TSyntax `term) := do
    match ts.reverse with
    | [] => `(True)
    | t :: rest => rest.foldlM (fun acc s => `($s ∧ $acc)) t
  -- The zero-field test.
  let y ← `((x &&& $maskT))
  let e ← `((($y - $loT) &&& ~~~$y &&& $hiT))
  let mut parts : List (TSyntax `term) := []
  -- No zero field → e = 0.
  let mut none : TSyntax `term ← `($e = 0)
  for j in (List.range l).reverse do
    none ← `($y &&& $(← field j) ≠ 0 → $none)
  parts := parts ++ [none]
  -- First zero field j → the low (j+1) fields of e are exactly its top bit.
  for j in List.range l do
    let mut stmt : TSyntax `term ←
      `($y &&& $(← field j) = 0 → $e &&& $(← bv (2 ^ ((j + 1) * q) - 1)) = $(← bv (2 ^ (j * q + q - 1))))
    for i in (List.range j).reverse do
      stmt ← `($y &&& $(← field i) ≠ 0 → $stmt)
    parts := parts ++ [stmt]
  let zeroName := mkIdent (Name.mkSimple s!"swar_zero_{B}_{l}_{q}")
  let zeroStmt ← conj parts
  elabCommand (← `(theorem $zeroName (x : BitVec $w) : $zeroStmt := by bv_decide (timeout := 120)))
  -- The match pattern.
  let fpOk ← `(fp &&& $(← bv (2 ^ B - 2 ^ k)) = 0)
  let mut mparts : List (TSyntax `term) := []
  for c in [0, 1] do
    let pat ← if c = 0 then `((fp * $loT ||| $offsetsT)) else `((fp * $loT ||| $offsetsT ||| $choiceT))
    for j in List.range l do
      let entry ← `(((fp ||| $(← bv (c * 2 ^ k + j * 2 ^ (k + 1)))) <<< $(quote (j * q))))
      let stmt ← `((((x ^^^ $pat) &&& $maskT) &&& $(← field j) = 0 ↔ x &&& $(← field j) = $entry))
      mparts := mparts ++ [stmt]
  let matchName := mkIdent (Name.mkSimple s!"swar_match_{B}_{l}_{q}")
  let matchStmt ← conj mparts
  elabCommand (← `(theorem $matchName (x fp : BitVec $w) (hfp : $fpOk) : $matchStmt := by bv_decide (timeout := 120)))

open Lean Elab Command in
/-- Instantiates `swar_shape` for every window shape the filter supports:
`l = 2` with `6 ≤ q ≤ 30` and `l = 4` with `7 ≤ q ≤ 30`; in 64-bit words
whenever the window fits (`l * q ≤ 64`) and in 128-bit words always. -/
elab "swar_all_shapes" : command => do
  for (B, l, qMin, qMax) in [(64, 2, 6, 30), (64, 4, 7, 16), (128, 2, 6, 30), (128, 4, 7, 30)] do
    for q in [qMin:qMax + 1] do
      elabCommand (← `(swar_shape $(quote B) $(quote l) $(quote q)))

swar_all_shapes

end WCF.Swar
