/-
# Bit-parallel window operations: definitions and the proof generator

`swar_shape B l q` states and proves the two lemmas about one window shape
(see `WindowedCuckoo/Swar.lean` for what they say); `swar_shapes` does so for a
range of slot widths. The shapes themselves are instantiated in the sibling
files, a dozen at a time.

Why not all in one file: every `bv_decide` call runs the SAT solver as a child
process. With all 168 calls in a single Lean process, the build failed
intermittently on Linux CI runners (16 GB of memory): at some point spawning
the solver returned `ENOMEM`, and so did every later attempt. The process
itself only uses about 1 GB; the likely cause is the address space it reserves,
which grows with the number of calls. Keeping each file, and hence each
process, to a few dozen calls stays far away from that limit, and lets Lake
check the files in parallel.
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
/-- `swar_shapes B l qMin qMax` instantiates `swar_shape B l q` for every slot
width `qMin ≤ q ≤ qMax`. -/
elab "swar_shapes " bits:num l:num qMin:num qMax:num : command => do
  for q in [qMin.getNat:qMax.getNat + 1] do
    elabCommand (← `(swar_shape $bits $l $(quote q)))

end WCF.Swar
