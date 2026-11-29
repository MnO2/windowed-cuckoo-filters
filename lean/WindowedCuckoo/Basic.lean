/-
# Basic facts: slot access, the well-formedness invariant, and the abstract view

`count t id` is the number of slots whose entry belongs to the item `id`. All
correctness statements are phrased through it: an operation's effect on the
table is described by how it changes `count`.
-/
import WindowedCuckoo.Arith

namespace WCF

/-- The two orientations of an equality indicator agree. -/
theorem boole_comm {α : Type} [DecidableEq α] (a b : α) :
    (if a = b then (1 : Nat) else 0) = (if b = a then 1 else 0) := by
  by_cases h : a = b
  · simp [h]
  · have : ¬ b = a := fun h' => h h'.symm
    simp [h, this]

/-- Erasing a member of a list removes exactly one copy of it. -/
theorem count_erase_add {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) (b : α) :
    (l.erase a).count b + (if b = a then 1 else 0) = l.count b := by
  by_cases hb : b = a
  · subst hb
    have := List.count_pos_iff.2 h
    have hone : (if b = b then 1 else 0) = 1 := by simp
    rw [List.count_erase_self, hone]
    omega
  · simp [hb, List.count_erase_of_ne hb]

/-- A duplicate-free list whose elements all occur in `L` is no longer than `L`. -/
theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (l L : List α), l.Nodup → (∀ a, a ∈ l → a ∈ L) → l.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, L, hnd, hsub => by
    have hnd' := List.nodup_cons.1 hnd
    have haL : a ∈ L := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ b, b ∈ l → b ∈ L.erase a := by
      intro b hb
      have hne : b ≠ a := fun h => hnd'.1 (h ▸ hb)
      exact (List.mem_erase_of_ne hne).2 (hsub b (List.mem_cons_of_mem _ hb))
    have ih := nodup_length_le l (L.erase a) hnd'.2 hsub'
    rw [List.length_erase_of_mem haL] at ih
    have : 0 < L.length := List.length_pos_of_mem haL
    simp only [List.length_cons]
    omega

/-! ## Slot access -/

theorem slotAt_eq_some {t : Table} {p : Nat} {e : Entry} :
    slotAt t p = some e ↔ t[p]? = some (some e) := by
  unfold slotAt
  rw [Array.getD_eq_getD_getElem?]
  cases h : t[p]? with
  | none => simp
  | some v => simp

theorem slotAt_of_lt {t : Table} {p : Nat} (h : p < t.size) : slotAt t p = t[p] := by
  unfold slotAt
  simp [Array.getD_eq_getD_getElem?, h]

theorem lt_size_of_slotAt_eq_some {t : Table} {p : Nat} {e : Entry}
    (h : slotAt t p = some e) : p < t.size := by
  rw [slotAt_eq_some] at h
  exact (Array.getElem?_eq_some_iff.1 h).1

theorem slotAt_set {t : Table} {p p' : Nat} {v : Option Entry} :
    slotAt (t.setIfInBounds p v) p' = if p = p' ∧ p < t.size then v else slotAt t p' := by
  unfold slotAt
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : p = p'
  · subst h1
    by_cases h2 : p < t.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- Overwriting a slot and then restoring its previous value is a no-op.
This is one step of the rollback. -/
theorem set_set_restore (t : Table) (p : Nat) (v : Option Entry) :
    (t.setIfInBounds p v).setIfInBounds p (slotAt t p) = t := by
  rw [Array.setIfInBounds_setIfInBounds]
  by_cases h : p < t.size
  · simp [slotAt_of_lt h, Array.setIfInBounds_def, h]
  · exact Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt h)

/-! ## `firstIdx` -/

theorem firstIdxFrom_some {p : Nat → Bool} : ∀ {n s j : Nat}, firstIdxFrom p n s = some j →
    s ≤ j ∧ j < s + n ∧ p j = true ∧ ∀ i, s ≤ i → i < j → p i = false
  | 0, s, j, h => by simp [firstIdxFrom] at h
  | n + 1, s, j, h => by
    unfold firstIdxFrom at h
    split at h
    · rename_i hp
      cases h
      exact ⟨Nat.le_refl _, by omega, hp, fun i h1 h2 => by omega⟩
    · rename_i hp
      have ih := firstIdxFrom_some h
      refine ⟨by omega, by omega, ih.2.2.1, fun i h1 h2 => ?_⟩
      by_cases hi : i = s
      · subst hi; simpa using hp
      · exact ih.2.2.2 i (by omega) h2

theorem firstIdxFrom_none {p : Nat → Bool} : ∀ {n s : Nat}, firstIdxFrom p n s = none →
    ∀ i, s ≤ i → i < s + n → p i = false
  | 0, s, _, i, h1, h2 => by omega
  | n + 1, s, h, i, h1, h2 => by
    unfold firstIdxFrom at h
    split at h
    · cases h
    · rename_i hp
      by_cases hi : i = s
      · subst hi; simpa using hp
      · exact firstIdxFrom_none h i (by omega) (by omega)

theorem firstIdx_some {n : Nat} {p : Nat → Bool} {j : Nat} (h : firstIdx n p = some j) :
    j < n ∧ p j = true := by
  have := firstIdxFrom_some h
  exact ⟨by omega, this.2.2.1⟩

/-- `firstIdx` returns the *least* index satisfying the predicate. -/
theorem firstIdx_some_min {n : Nat} {p : Nat → Bool} {j : Nat} (h : firstIdx n p = some j) :
    ∀ i, i < j → p i = false :=
  fun i hi => (firstIdxFrom_some h).2.2.2 i (Nat.zero_le _) hi

theorem firstIdx_none {n : Nat} {p : Nat → Bool} (h : firstIdx n p = none) :
    ∀ j, j < n → p j = false :=
  fun j hj => firstIdxFrom_none h j (Nat.zero_le _) (by omega)

theorem firstIdx_isSome {n : Nat} {p : Nat → Bool} {j : Nat} (hj : j < n) (hp : p j = true) :
    (firstIdx n p).isSome = true := by
  cases h : firstIdx n p with
  | some _ => rfl
  | none => have := firstIdx_none h j hj; simp_all

section

variable (P : Params) (off : Nat → Nat)

/-! ## Well-formedness -/

/-- The structural invariant of a table: it has `slots` slots, and every
occupied slot lies inside the window its entry claims to belong to (the window
`p - e.j` exists and `e.j` is a valid offset into it). -/
def WF (t : Table) : Prop :=
  t.size = P.slots ∧
    ∀ p e, t[p]? = some (some e) → e.j < P.l ∧ e.j ≤ p ∧ p - e.j < P.W

theorem WF.slotAt {t : Table} (h : WF P t) {p : Nat} {e : Entry} (he : slotAt t p = some e) :
    e.j < P.l ∧ e.j ≤ p ∧ p - e.j < P.W :=
  h.2 p e (slotAt_eq_some.1 he)

theorem wf_empty : WF P (Array.replicate P.slots none) := by
  refine ⟨by simp, ?_⟩
  intro p e h
  rw [Array.getElem?_replicate] at h
  split at h <;> simp at h

/-- Clearing a slot preserves well-formedness. -/
theorem WF.set_none {t : Table} (h : WF P t) (p : Nat) : WF P (t.setIfInBounds p none) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro p' e he
  rw [← slotAt_eq_some, slotAt_set] at he
  split at he
  · simp at he
  · exact h.slotAt P he

variable {P off}

theorem win_lt (hoff : ∀ f, off f < P.W) {it : Item} (hw : it.w < P.W) (c : Bool) :
    win P off it c < P.W := by
  unfold win
  split
  · exact fwd_lt hw (hoff _)
  · exact hw

/-- Every candidate slot of a valid item is a valid table index. This is the
bounds check that the implementation never has to perform. -/
theorem cand_lt (hoff : ∀ f, off f < P.W) {it : Item} (hw : it.w < P.W) (c : Bool) {j : Nat}
    (hj : j < P.l) : win P off it c + j < P.slots :=
  slot_lt P (win_lt hoff hw c) hj

/-- An entry written to candidate slot `(c, j)` of an item is recognised as
belonging to that item. -/
theorem home_cand (hoff : ∀ f, off f < P.W) {it : Item} (hw : it.w < P.W) (c : Bool) (j : Nat) :
    home P off (win P off it c + j) ⟨it.fp, c, j⟩ = it := by
  cases it with
  | mk fp w =>
    cases c with
    | false => simp [home, win]
    | true => simp [home, win, bwd_fwd hw (hoff fp)]

/-- The identity recovered from a well-formed slot is a valid item. -/
theorem home_w_lt (hoff : ∀ f, off f < P.W) {t : Table} (hWF : WF P t) {p : Nat} {e : Entry}
    (he : slotAt t p = some e) : (home P off p e).w < P.W := by
  have h := hWF.slotAt P he
  unfold home
  dsimp only
  split
  · exact bwd_lt h.2.2 (hoff _)
  · exact h.2.2

/-- A stored entry sits in candidate slot `(e.c, e.j)` of its own identity:
the window it was stored through is `p - e.j`. (The implementation uses this
to avoid recomputing the current window of an evicted entry.) -/
theorem win_home (hoff : ∀ f, off f < P.W) {t : Table} (hWF : WF P t) {p : Nat} {e : Entry}
    (he : slotAt t p = some e) : win P off (home P off p e) e.c + e.j = p := by
  have h := hWF.slotAt P he
  unfold win home
  dsimp only
  cases hc : e.c with
  | false => simp; omega
  | true => simp [fwd_bwd h.2.2 (hoff _)]; omega

/-- Writing an entry for a valid item into one of its candidate slots
preserves well-formedness. -/
theorem WF.set_cand (hoff : ∀ f, off f < P.W) {t : Table} (h : WF P t) {it : Item}
    (hw : it.w < P.W) (c : Bool) {j : Nat} (hj : j < P.l) :
    WF P (t.setIfInBounds (win P off it c + j) (some ⟨it.fp, c, j⟩)) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro p' e he
  rw [← slotAt_eq_some, slotAt_set] at he
  split at he
  · rename_i hp
    obtain ⟨hp1, -⟩ := hp
    have he' : e = ⟨it.fp, c, j⟩ := (Option.some.inj he).symm
    subst he' hp1
    have := win_lt hoff hw c
    exact ⟨hj, Nat.le_add_left _ _, by simpa using this⟩
  · exact h.slotAt P he

variable (P off)

/-! ## The abstract view -/

/-- The identity stored in each slot. -/
def idents (t : Table) : Array (Option Item) := t.mapIdx fun p s => s.map (home P off p)

/-- Number of slots holding an entry of item `id`. -/
def count (t : Table) (id : Item) : Nat := (idents P off t).count (some id)

variable {P off}

/-- Effect of a single slot write on `count`, in additive form. -/
theorem count_set (t : Table) {p : Nat} (hp : p < t.size) (v : Option Entry) (id : Item) :
    count P off (t.setIfInBounds p v) id
        + (if (slotAt t p).map (home P off p) = some id then 1 else 0)
      = count P off t id + (if v.map (home P off p) = some id then 1 else 0) := by
  unfold count idents
  have hp' : p < (t.mapIdx fun p s => s.map (home P off p)).size := by simpa using hp
  have hset : ∀ a, (t.mapIdx fun p s => s.map (home P off p)).setIfInBounds p a
      = (t.mapIdx fun p s => s.map (home P off p)).set p a hp' := by
    intro a; simp [Array.setIfInBounds_def, hp]
  rw [Array.mapIdx_setIfInBounds, hset, Array.count_set hp']
  have hle := Array.boole_getElem_le_count (a := some id) hp'
  rw [slotAt_of_lt hp]
  simp only [Array.getElem_mapIdx, beq_iff_eq] at hle ⊢
  omega

theorem count_pos_iff {t : Table} {id : Item} :
    0 < count P off t id ↔ ∃ p e, slotAt t p = some e ∧ home P off p e = id := by
  unfold count idents
  rw [Array.count_pos_iff, Array.mem_iff_getElem]
  constructor
  · rintro ⟨p, hp, h⟩
    have hp' : p < t.size := by simpa using hp
    rw [Array.getElem_mapIdx] at h
    cases hv : t[p] with
    | none => rw [hv] at h; simp at h
    | some e =>
      rw [hv] at h
      exact ⟨p, e, by rw [slotAt_of_lt hp', hv], by simpa using h⟩
  · rintro ⟨p, e, he, hid⟩
    have hp := lt_size_of_slotAt_eq_some he
    refine ⟨p, by simpa using hp, ?_⟩
    rw [Array.getElem_mapIdx, ← slotAt_of_lt hp, he]
    simp [hid]

/-- Number of occupied slots. -/
def occupied (t : Table) : Nat := t.toList.countP Option.isSome

theorem occupied_le_size (t : Table) : occupied t ≤ t.size := by
  unfold occupied
  exact List.countP_le_length

/-- The identities stored in the table, as a list: one per occupied slot. -/
theorem length_idents_filterMap (t : Table) :
    ((idents P off t).toList.filterMap id).length = occupied t := by
  unfold occupied idents
  rw [List.length_filterMap_eq_countP, Array.toList_mapIdx, List.mapIdx_eq_zipIdx_map,
    List.countP_map]
  have h : ∀ x : Option Entry × Nat, x ∈ t.toList.zipIdx →
      (((fun a : Option Item => (id a).isSome) ∘
        fun (x : Option Entry × Nat) => x.1.map (home P off x.2)) x = true ↔
      (Option.isSome ∘ Prod.fst) x = true) := by
    intro x _
    cases x with
    | mk a i => cases a <;> simp
  rw [List.countP_congr h, ← List.countP_map, List.zipIdx_map_fst]

theorem count_eq_count_idents (t : Table) (a : Item) :
    ((idents P off t).toList.filterMap id).count a = count P off t a := by
  unfold count
  rw [List.count_filterMap, ← Array.count_toList, List.count_eq_countP]
  rfl

theorem count_empty (id : Item) : count P off (Array.replicate P.slots none) id = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [count_pos_iff]
  rintro ⟨p, e, he, -⟩
  rw [slotAt_eq_some, Array.getElem?_replicate] at he
  split at he <;> simp at he

end

end WCF
