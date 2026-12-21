/-
# Axiom audit

`lake build` fails here if any headline theorem depends on an axiom other than
Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`); in
particular none of them can depend on `sorry`.

The bit-vector lemmas in `Swar.lean` are proved by `bv_decide`, which
additionally introduces one reflection axiom per theorem (named
`<theorem>._native.bv_decide.ax_…`, the successor of `Lean.ofReduceBool`: it
asserts that Lean's compiled LRAT checker accepted the SAT certificate). They
are audited separately and are not used by any other file.
-/
import WindowedCuckoo.Concrete
import WindowedCuckoo.Swar

open Lean Elab Command

private def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fails unless every listed theorem depends only on the standard axioms. -/
elab "assert_standard_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axioms ← collectAxioms name
    let bad := axioms.filter fun a => !standardAxioms.contains a
    unless bad.isEmpty do
      throwErrorAt id "{name} depends on non-standard axioms: {bad}"

/-- Fails unless every `swar_zero_*` / `swar_match_*` theorem depends only on
the standard axioms and its own `bv_decide` reflection axiom. Reports how many
theorems were checked. -/
elab "assert_swar_axioms" : command => do
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let .str (.str (.str .anonymous "WCF") "Swar") base := name | continue
    unless base.startsWith "swar_zero_" || base.startsWith "swar_match_" do continue
    let axioms ← collectAxioms name
    for a in axioms do
      unless standardAxioms.contains a || name.isPrefixOf a do
        throwError "{name} depends on unexpected axiom {a}"
    checked := checked + 1
  logInfo m!"{checked} SWAR theorems checked: standard axioms + their own bv_decide certificate axiom"

open WCF

-- Window arithmetic (arbitrary table sizes).
assert_standard_axioms fwd_lt bwd_lt bwd_fwd fwd_bwd fwd_eq_mod bwd_eq_mod slot_lt cand_lt

-- Single operations.
assert_standard_axioms contains_iff insert_ok insert_fail insert_wf insert_saturated
  insert_saturated_full remove_ok
  remove_fail remove_iff_contains remove_overflow walk_undo walk_inv walk_victim_occupied
  canRelocate_place walk_direct win_home saturated_spec count_pos_iff_total_pos
  accepted_le_occupied

-- Arbitrary operation sequences.
assert_standard_axioms Reach.inv no_false_negatives contains_iff_bag remove_present len_eq_bag
  accepted_le_occupied_reach occupied_add_overflow occupied_le_slots accepted_le_len run_reach
  run_no_false_negatives overflow_count_le

-- Slot encoding.
assert_standard_axioms dec_enc enc_lt enc_pos decSlot_encSlot stored_encoding encSlotWith_eq

-- The concrete hash arithmetic and the concrete filter.
assert_standard_axioms mulhi_eq_mulhiFast cWindow_lt cFp_pos cFp_le cFp_lt cOffset_pos cOffset_lt
  rngOut_lt pickIdx_lt chooseVictim_lt chooseVictim_ne choice_eq_div cWindows_ne
  concrete_no_false_negatives concrete_contains_iff concrete_insert_fail
  concrete_insert_saturated concrete_remove_present concrete_wf concrete_len
  concrete_overflow_in_table concrete_overflow_count_lt concrete_accepted_le_occupied concrete_stored_encoding

-- Bit-parallel window operations.
assert_standard_axioms Swar.fieldIndex_top
assert_swar_axioms

#print axioms concrete_no_false_negatives
#print axioms concrete_contains_iff
#print axioms concrete_insert_fail
#print axioms concrete_accepted_le_occupied
#print axioms concrete_len
#print axioms concrete_stored_encoding
#print axioms Swar.swar_zero_64_2_16
#print axioms Swar.swar_match_128_4_30
