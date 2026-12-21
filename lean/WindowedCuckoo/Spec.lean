/-
# Correctness of the individual operations

Throughout, `hoff : ∀ f, off f < P.W` says that the offset hash stays below
the number of windows, and items are *valid*: their first window is `< P.W`.

* `contains_iff`      – a lookup succeeds iff some slot holds an entry of the item.
* `insert_ok`         – a successful insertion adds exactly one copy of the item
                        (to the table or, for a saturated item, to the overflow)
                        and changes no other multiplicity.
* `insert_fail`       – a failed insertion leaves table, length and overflow
                        untouched.
* `remove_ok/_fail`   – a removal deletes exactly one copy, or nothing.

Multiplicities are measured by `total` (table copies plus overflow copies);
`OvInv` (an overflowed item keeps a copy in the table) is what keeps lookups
correct although they never look at the overflow.
-/
import WindowedCuckoo.Basic

namespace WCF

variable {P : Params} {off : Nat → Nat}

/-! ## Lookup -/

theorem find_some {t : Table} {w fp : Nat} {c : Bool} {j : Nat}
    (h : find P t w fp c = some j) : j < P.l ∧ slotAt t (w + j) = some ⟨fp, c, j⟩ := by
  have := firstIdx_some h
  exact ⟨this.1, by simpa using this.2⟩

theorem find_isSome {t : Table} {w fp : Nat} {c : Bool} {j : Nat} (hj : j < P.l)
    (h : slotAt t (w + j) = some ⟨fp, c, j⟩) : (find P t w fp c).isSome = true :=
  firstIdx_isSome hj (by simp [h])

/-- **Lookup is exact with respect to stored identities**: `contains` returns
`true` iff some slot holds an entry whose identity is the queried item. -/
theorem contains_iff (hoff : ∀ f, off f < P.W) {t : Table} (hWF : WF P t) {it : Item}
    (hw : it.w < P.W) : contains P off t it = true ↔ 0 < count P off t it := by
  rw [count_pos_iff]
  constructor
  · intro h
    unfold contains at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · cases hf : find P t (win P off it false) it.fp false with
      | none => rw [hf] at h; simp at h
      | some j => exact ⟨_, _, (find_some hf).2, home_cand hoff hw false j⟩
    · cases hf : find P t (win P off it true) it.fp true with
      | none => rw [hf] at h; simp at h
      | some j => exact ⟨_, _, (find_some hf).2, home_cand hoff hw true j⟩
  · rintro ⟨p, e, he, hid⟩
    have hwf := hWF.slotAt P he
    have hpos := win_home hoff hWF he
    rw [hid] at hpos
    have hfp : e.fp = it.fp := by rw [← hid]; rfl
    have he' : slotAt t (win P off it e.c + e.j) = some ⟨it.fp, e.c, e.j⟩ := by
      rw [hpos, he, ← hfp]
    unfold contains
    rw [Bool.or_eq_true]
    cases hc : e.c with
    | false => left; rw [hc] at he'; exact find_isSome hwf.1 he'
    | true => right; rw [hc] at he'; exact find_isSome hwf.1 he'

/-! ## Writing an entry -/

/-- Writing an entry of a valid item into one of its candidate slots keeps the
table well-formed and trades one copy of the previous occupant's identity (if
any) for one copy of the item. -/
theorem set_cand_count (hoff : ∀ f, off f < P.W) {t : Table} (hWF : WF P t) {it : Item}
    (hw : it.w < P.W) (c : Bool) {j : Nat} (hj : j < P.l) (id : Item) :
    count P off (t.setIfInBounds (win P off it c + j) (some ⟨it.fp, c, j⟩)) id
        + (if (slotAt t (win P off it c + j)).map (home P off (win P off it c + j)) = some id
            then 1 else 0)
      = count P off t id + (if id = it then 1 else 0) := by
  have hp : win P off it c + j < t.size := by rw [hWF.1]; exact cand_lt hoff hw c hj
  rw [count_set t hp]
  simp only [Option.map_some, home_cand hoff hw c j, Option.some.injEq]
  rw [boole_comm it id]

theorem firstEmpty_some {t : Table} {w j : Nat} (h : firstEmpty P t w = some j) :
    j < P.l ∧ slotAt t (w + j) = none := by
  have := firstIdx_some h
  exact ⟨this.1, by simpa using this.2⟩

theorem firstEmpty_none {t : Table} {w : Nat} (h : firstEmpty P t w = none) :
    ∀ j, j < P.l → ∃ e, slotAt t (w + j) = some e := by
  intro j hj
  have := firstIdx_none h j hj
  cases hs : slotAt t (w + j) with
  | none => simp [hs] at this
  | some e => exact ⟨e, rfl⟩

/-- `place` stores exactly one copy of the item in a previously empty slot. -/
theorem place_some (hoff : ∀ f, off f < P.W) {t t' : Table} (hWF : WF P t) {it : Item}
    (hw : it.w < P.W) (h : place P off t it = some t') :
    WF P t' ∧ ∀ id, count P off t' id = count P off t id + (if id = it then 1 else 0) := by
  unfold place at h
  split at h
  · rename_i j hj
    cases h
    have hj' := firstEmpty_some hj
    refine ⟨hWF.set_cand hoff hw false hj'.1, fun id => ?_⟩
    have := set_cand_count hoff hWF hw false hj'.1 id
    rw [hj'.2] at this
    simpa using this
  · split at h
    · rename_i j hj
      cases h
      have hj' := firstEmpty_some hj
      refine ⟨hWF.set_cand hoff hw true hj'.1, fun id => ?_⟩
      have := set_cand_count hoff hWF hw true hj'.1 id
      rw [hj'.2] at this
      simpa using this
    · cases h

/-- If `place` fails, every one of the `2l` candidate slots is occupied. -/
theorem place_none {t : Table} {it : Item} (h : place P off t it = none) (c : Bool) {j : Nat}
    (hj : j < P.l) : ∃ e, slotAt t (win P off it c + j) = some e := by
  unfold place at h
  split at h
  · cases h
  · rename_i h0
    split at h
    · cases h
    · rename_i h1
      cases c with
      | false => exact firstEmpty_none h0 j hj
      | true => exact firstEmpty_none h1 j hj

/-- If some candidate slot of an item is empty, `place` succeeds. -/
theorem place_isSome_of_empty {t : Table} {it : Item} (c : Bool) {j : Nat} (hj : j < P.l)
    (h : slotAt t (win P off it c + j) = none) : (place P off t it).isSome = true := by
  cases hp : place P off t it with
  | some _ => rfl
  | none =>
    obtain ⟨e, he⟩ := place_none hp c hj
    rw [h] at he
    cases he

/-! ## The eviction walk -/

/-- **The lookahead keeps its promise.** If candidate `idx` of the carried
item passes the lookahead test, then after the carried item has been written
over it, the evicted entry can be placed. -/
theorem canRelocate_place {t : Table} {it : Item} {idx : Nat} {e : Entry}
    (he : slotAt t (win P off it (decide (P.l ≤ idx)) + idx % P.l) = some e)
    (h : canRelocate P off t it idx = true) (v : Entry) :
    (place P off (t.setIfInBounds (win P off it (decide (P.l ≤ idx)) + idx % P.l) (some v))
      (home P off (win P off it (decide (P.l ≤ idx)) + idx % P.l) e)).isSome = true := by
  unfold canRelocate at h
  simp only [he, Bool.or_eq_true] at h
  have key : ∀ (c' : Bool) (j' : Nat),
      firstEmpty P t (win P off (home P off (win P off it (decide (P.l ≤ idx)) + idx % P.l) e) c')
        = some j' →
      (place P off (t.setIfInBounds (win P off it (decide (P.l ≤ idx)) + idx % P.l) (some v))
        (home P off (win P off it (decide (P.l ≤ idx)) + idx % P.l) e)).isSome = true := by
    intro c' j' hf
    have hf' := firstEmpty_some hf
    refine place_isSome_of_empty c' hf'.1 ?_
    rw [slotAt_set]
    split
    · rename_i hp
      rw [← hp.1, he] at hf'
      cases hf'.2
    · exact hf'.2
  rcases h with h | h
  · cases hf : firstEmpty P t
        (win P off (home P off (win P off it (decide (P.l ≤ idx)) + idx % P.l) e) false) with
    | none => rw [hf] at h; cases h
    | some j' => exact key false j' hf
  · cases hf : firstEmpty P t
        (win P off (home P off (win P off it (decide (P.l ≤ idx)) + idx % P.l) e) true) with
    | none => rw [hf] at h; cases h
    | some j' => exact key true j' hf

/-- **A successful lookahead ends the walk at once**, without consuming
randomness. -/
theorem walk_direct {fuel : Nat} {t : Table} {rng : UInt64} {it : Item} {excl : Option Nat}
    {log : List (Nat × Option Entry)} {idx : Nat}
    (h : firstIdx (2 * P.l) (fun idx => excl != some idx && canRelocate P off t it idx)
      = some idx) :
    (walk P off (fuel + 1) t rng it excl log).ok = true ∧
      (walk P off (fuel + 1) t rng it excl log).rng = rng := by
  have hc : chooseVictim P off t rng it excl = (idx, rng) := by
    unfold chooseVictim; rw [h]
  have hrel : canRelocate P off t it idx = true := by
    have := (firstIdx_some h).2
    simp only [Bool.and_eq_true] at this
    exact this.2
  simp only [walk, hc]
  cases he : slotAt t (win P off it (decide (P.l ≤ idx)) + idx % P.l) with
  | none => exact ⟨rfl, rfl⟩
  | some e =>
    have hp := canRelocate_place he hrel ⟨it.fp, decide (P.l ≤ idx), idx % P.l⟩
    cases hpl : place P off
        (t.setIfInBounds (win P off it (decide (P.l ≤ idx)) + idx % P.l)
          (some ⟨it.fp, decide (P.l ≤ idx), idx % P.l⟩))
        (home P off (win P off it (decide (P.l ≤ idx)) + idx % P.l) e) with
    | none => rw [hpl] at hp; cases hp
    | some t'' => simp [hpl]

/-- **The evicted slot is never empty.** A walk step is only taken for an item
whose candidate slots are all occupied (`place` just failed for it), so the
slot it overwrites holds an entry. This is what justifies the
`debug_assert!(victim != 0)` in the implementation and makes the `none` branch
of `walk` dead code. -/
theorem walk_victim_occupied {t : Table} {it : Item} (h : place P off t it = none)
    (idx : Nat) : ∃ e, slotAt t (win P off it (decide (P.l ≤ idx)) + idx % P.l) = some e :=
  place_none h _ (Nat.mod_lt _ P.l_pos)

/-- A failed walk can be undone: replaying its log restores the table the walk
started from (together with whatever the log it was given undoes). -/
theorem walk_undo (fuel : Nat) : ∀ (t : Table) (rng : UInt64) (it : Item) (excl : Option Nat)
    (log : List (Nat × Option Entry)),
    (walk P off fuel t rng it excl log).ok = false →
      undo (walk P off fuel t rng it excl log).log (walk P off fuel t rng it excl log).tab
        = undo log t := by
  induction fuel with
  | zero => intro t rng it excl log _; rfl
  | succ fuel ih =>
    intro t rng it excl log h
    simp only [walk] at h ⊢
    generalize chooseVictim P off t rng it excl = pick at h ⊢
    generalize decide (P.l ≤ pick.1) = c at h ⊢
    generalize pick.1 % P.l = j at h ⊢
    cases he : slotAt t (win P off it c + j) with
    | none => simp [he] at h
    | some e =>
      simp only [he] at h ⊢
      cases hpl : place P off (t.setIfInBounds (win P off it c + j) (some ⟨it.fp, c, j⟩))
          (home P off (win P off it c + j) e) with
      | some t'' => simp [hpl] at h
      | none =>
        simp only [hpl] at h ⊢
        rw [ih _ _ _ _ _ h]
        simp only [undo, List.foldl_cons]
        rw [← he, set_set_restore]

/-- Invariant of the walk: well-formedness is preserved, and if it succeeds,
exactly one copy of the carried item has been added. -/
theorem walk_inv (hoff : ∀ f, off f < P.W) (fuel : Nat) : ∀ (t : Table) (rng : UInt64)
    (it : Item) (excl : Option Nat) (log : List (Nat × Option Entry)),
    WF P t → it.w < P.W →
      WF P (walk P off fuel t rng it excl log).tab ∧
      ((walk P off fuel t rng it excl log).ok = true →
        ∀ id, count P off (walk P off fuel t rng it excl log).tab id
          = count P off t id + (if id = it then 1 else 0)) := by
  induction fuel with
  | zero =>
    intro t rng it excl log hWF _
    exact ⟨hWF, fun h => by simp [walk] at h⟩
  | succ fuel ih =>
    intro t rng it excl log hWF hw
    simp only [walk]
    -- Name the randomly chosen candidate; all we need is that its offset is `< l`.
    generalize chooseVictim P off t rng it excl = pick
    have hj : pick.1 % P.l < P.l := Nat.mod_lt _ P.l_pos
    generalize decide (P.l ≤ pick.1) = c at *
    generalize pick.1 % P.l = j at *
    have hWF' := hWF.set_cand hoff hw c hj
    have hcnt := set_cand_count hoff hWF hw c hj
    split
    · rename_i he
      refine ⟨hWF', fun _ id => ?_⟩
      have := hcnt id
      rw [he] at this
      simpa using this
    · rename_i e he
      have hw' : (home P off (win P off it c + j) e).w < P.W := home_w_lt hoff hWF he
      split
      · rename_i t'' hpl
        have hp := place_some hoff hWF' hw' hpl
        refine ⟨hp.1, fun _ id => ?_⟩
        show count P off t'' id = count P off t id + (if id = it then 1 else 0)
        have h1 := hcnt id
        have h2 := hp.2 id
        rw [he] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        rw [boole_comm (home P off (win P off it c + j) e) id] at h1
        omega
      · have hrec := ih (t.setIfInBounds (win P off it c + j) (some ⟨it.fp, c, j⟩))
          pick.2 (home P off (win P off it c + j) e)
          (some ((if e.c then P.l else 0) + e.j))
          ((win P off it c + j, slotAt t (win P off it c + j)) :: log) hWF' hw'
        refine ⟨hrec.1, fun hok id => ?_⟩
        have h1 := hcnt id
        have h2 := hrec.2 hok id
        rw [he] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        rw [boole_comm (home P off (win P off it c + j) e) id] at h1
        omega

/-! ## Multiplicities with overflow -/

/-- How many copies of an item the filter accounts for: copies in the table
plus overflow copies. -/
def total (P : Params) (off : Nat → Nat) (st : State) (id : Item) : Nat :=
  count P off st.tab id + st.overflow.count id

/-- The overflow invariant: an item with overflow copies always has a copy in
the table. This is why lookups never need to consult the overflow. -/
def OvInv (P : Params) (off : Nat → Nat) (st : State) : Prop :=
  ∀ id, id ∈ st.overflow → 0 < count P off st.tab id

/-- Under the overflow invariant, an item is in the table iff the filter
accounts for at least one copy of it. -/
theorem count_pos_iff_total_pos {st : State} (hov : OvInv P off st) (id : Item) :
    0 < count P off st.tab id ↔ 0 < total P off st id := by
  unfold total
  constructor
  · intro h; omega
  · intro h
    by_cases hc : 0 < count P off st.tab id
    · exact hc
    · exact hov id (List.count_pos_iff.1 (by omega))

/-! ## Saturation -/

/-- A saturated item has a copy of itself in every candidate slot. -/
theorem saturated_spec {t : Table} {it : Item} (h : saturated P off t it = true) {idx : Nat}
    (hidx : idx < 2 * P.l) :
    ∃ e, slotAt t (win P off it (decide (P.l ≤ idx)) + idx % P.l) = some e ∧
      home P off (win P off it (decide (P.l ≤ idx)) + idx % P.l) e = it := by
  unfold saturated at h
  rw [Option.isNone_iff_eq_none] at h
  have := firstIdx_none h idx hidx
  cases hs : slotAt t (win P off it (decide (P.l ≤ idx)) + idx % P.l) with
  | none => simp [hs] at this
  | some e =>
    simp only [hs] at this
    exact ⟨e, rfl, by simpa using this⟩

/-- A saturated item is in the table. -/
theorem saturated_count_pos {t : Table} {it : Item} (h : saturated P off t it = true) :
    0 < count P off t it := by
  obtain ⟨e, he, hid⟩ := saturated_spec h (idx := 0) (by have := P.l_pos; omega)
  exact count_pos_iff.2 ⟨_, e, he, hid⟩

/-! ## Insertion -/

/-- **A successful insertion** keeps the table well-formed and the overflow
invariant intact, adds exactly one copy of the inserted item, leaves the
multiplicity of every other item unchanged (evictions only move entries
between their own two windows), and increments the length. -/
theorem insert_ok (hoff : ∀ f, off f < P.W) {st : State} (hWF : WF P st.tab)
    (hov : OvInv P off st) {it : Item} (hw : it.w < P.W)
    (h : (insert P off st it).2 = true) :
    WF P (insert P off st it).1.tab ∧
    OvInv P off (insert P off st it).1 ∧
    (∀ id, total P off (insert P off st it).1 id
      = total P off st id + (if id = it then 1 else 0)) ∧
    (insert P off st it).1.len = st.len + 1 := by
  -- Any table that gained one copy of `it` and lost nothing does the job.
  have grow : ∀ t' : Table, WF P t' →
      (∀ id, count P off t' id = count P off st.tab id + (if id = it then 1 else 0)) →
      ∀ rng', WF P t' ∧ OvInv P off ⟨t', st.len + 1, rng', st.overflow⟩ ∧
        (∀ id, total P off ⟨t', st.len + 1, rng', st.overflow⟩ id
          = total P off st id + (if id = it then 1 else 0)) ∧
        (⟨t', st.len + 1, rng', st.overflow⟩ : State).len = st.len + 1 := by
    intro t' hWF' hcnt rng'
    refine ⟨hWF', fun id hid => ?_, fun id => ?_, rfl⟩
    · have := hov id hid
      have := hcnt id
      show 0 < count P off t' id
      omega
    · have := hcnt id
      show count P off t' id + st.overflow.count id
        = count P off st.tab id + st.overflow.count id + (if id = it then 1 else 0)
      omega
  unfold insert at h ⊢
  split
  · rename_i t' hpl
    have := place_some hoff hWF hw hpl
    exact grow t' this.1 this.2 st.rng
  · rename_i hpl
    simp only [hpl] at h
    split
    · rename_i hsat
      simp only [hsat, ite_true] at h
      split
      · -- Saturated: the copy is counted in the overflow.
        refine ⟨hWF, fun id hid => ?_, fun id => ?_, rfl⟩
        · rcases List.mem_cons.1 hid with rfl | hid
          · exact saturated_count_pos hsat
          · exact hov id hid
        · show count P off st.tab id + (it :: st.overflow).count id
            = count P off st.tab id + st.overflow.count id + (if id = it then 1 else 0)
          rw [List.count_cons, boole_comm id it]
          simp only [beq_iff_eq]
          omega
      · rename_i hfull
        simp [hfull] at h
    · rename_i hsat
      simp only [hsat] at h
      have hinv := walk_inv hoff P.maxKicks st.tab st.rng it none [] hWF hw
      dsimp only at h ⊢
      split
      · rename_i hok
        exact grow _ hinv.1 (hinv.2 hok) _
      · rename_i hok
        simp [hok] at h

/-- **A failed insertion changes nothing**: the rollback restores the table
exactly, so no previously stored key is lost. (Only the generator state
advances.) -/
theorem insert_fail {st : State} {it : Item} (h : (insert P off st it).2 = false) :
    (insert P off st it).1.tab = st.tab ∧ (insert P off st it).1.len = st.len ∧
      (insert P off st it).1.overflow = st.overflow := by
  unfold insert at h ⊢
  split
  · rename_i t' hpl
    simp [hpl] at h
  · rename_i hpl
    simp only [hpl] at h
    split
    · rename_i hsat
      simp only [hsat, ite_true] at h
      split
      · rename_i hroom
        simp [hroom] at h
      · exact ⟨rfl, rfl, rfl⟩
    · rename_i hsat
      simp only [hsat] at h
      dsimp only at h ⊢
      split
      · rename_i hok
        simp [hok] at h
      · rename_i hok
        have := walk_undo (P := P) (off := off) P.maxKicks st.tab st.rng it none []
          (by simpa using hok)
        exact ⟨by simpa [undo] using this, rfl, rfl⟩

/-- Insertion preserves well-formedness whether or not it succeeds. -/
theorem insert_wf (hoff : ∀ f, off f < P.W) {st : State} (hWF : WF P st.tab)
    (hov : OvInv P off st) {it : Item} (hw : it.w < P.W) : WF P (insert P off st it).1.tab := by
  cases h : (insert P off st it).2 with
  | true => exact (insert_ok hoff hWF hov hw h).1
  | false => rw [(insert_fail h).1]; exact hWF

/-- **Duplicates do not fail for lack of slots.** If every candidate slot of
an item already holds a copy of it, inserting it once more succeeds (the copy
is counted in the overflow), leaving table and generator untouched, as long as
the copy can be counted. -/
theorem insert_saturated {st : State} {it : Item} (hpl : place P off st.tab it = none)
    (hsat : saturated P off st.tab it = true)
    (hroom : st.overflow.count it < maxOverflow) :
    (insert P off st it).2 = true ∧ (insert P off st it).1.tab = st.tab ∧
      (insert P off st it).1.rng = st.rng ∧
      (insert P off st it).1.overflow = it :: st.overflow := by
  unfold insert
  simp [hpl, hsat, hroom]

/-- Once the overflow count of a saturated item is exhausted, inserting it
fails and leaves the whole state, generator included, as it was. -/
theorem insert_saturated_full {st : State} {it : Item} (hpl : place P off st.tab it = none)
    (hsat : saturated P off st.tab it = true) (hfull : maxOverflow ≤ st.overflow.count it) :
    insert P off st it = (st, false) := by
  unfold insert
  simp [hpl, hsat, Nat.not_lt.2 hfull]

/-- Insertion never pushes an overflow count past `maxOverflow`. -/
theorem insert_overflow_le {st : State} (h : ∀ id, st.overflow.count id ≤ maxOverflow)
    (it id : Item) : (insert P off st it).1.overflow.count id ≤ maxOverflow := by
  unfold insert
  split
  · exact h id
  · split
    · split
      · rename_i hroom
        show (it :: st.overflow).count id ≤ maxOverflow
        have := h id
        rw [List.count_cons]
        by_cases heq : it = id
        · subst heq; simp only [beq_self_eq_true, ite_true]; omega
        · simp only [beq_iff_eq, heq, ite_false]; omega
      · exact h id
    · dsimp only
      split <;> exact h id

/-! ## Removal -/

theorem findSlot_some {t : Table} {it : Item} {p : Nat} (h : findSlot P off t it = some p) :
    ∃ (c : Bool) (j : Nat), j < P.l ∧ p = win P off it c + j ∧
      slotAt t p = some ⟨it.fp, c, j⟩ := by
  unfold findSlot at h
  split at h
  · rename_i j hj
    cases h
    have := find_some hj
    exact ⟨false, j, this.1, rfl, this.2⟩
  · split at h
    · rename_i j hj
      cases h
      have := find_some hj
      exact ⟨true, j, this.1, rfl, this.2⟩
    · cases h

/-- A matching slot is found exactly when `contains` says so. -/
theorem findSlot_isSome (t : Table) (it : Item) :
    (findSlot P off t it).isSome = contains P off t it := by
  unfold findSlot contains
  cases find P t (win P off it false) it.fp false <;>
    cases find P t (win P off it true) it.fp true <;> rfl

/-- Clearing the slot found for an item removes exactly one copy of it. -/
theorem clear_found (hoff : ∀ f, off f < P.W) {t : Table} (hWF : WF P t) {it : Item}
    (hw : it.w < P.W) {p : Nat} (h : findSlot P off t it = some p) :
    WF P (t.setIfInBounds p none) ∧
      ∀ id, count P off (t.setIfInBounds p none) id + (if id = it then 1 else 0)
        = count P off t id := by
  obtain ⟨c, j, hj, rfl, hs⟩ := findSlot_some h
  refine ⟨hWF.set_none P _, fun id => ?_⟩
  have := count_set (P := P) (off := off) t (lt_size_of_slotAt_eq_some hs) none id
  rw [hs] at this
  simp only [Option.map_some, home_cand hoff hw c j, Option.some.injEq, Option.map_none] at this
  rw [boole_comm it id] at this
  simpa using this

/-- **A successful removal** deletes exactly one copy of the item (an overflow
copy if there is one, otherwise a slot) and nothing else. -/
theorem remove_ok (hoff : ∀ f, off f < P.W) {st : State} (hWF : WF P st.tab)
    (hov : OvInv P off st) {it : Item} (hw : it.w < P.W)
    (h : (remove P off st it).2 = true) :
    WF P (remove P off st it).1.tab ∧
    OvInv P off (remove P off st it).1 ∧
    (∀ id, total P off (remove P off st it).1 id + (if id = it then 1 else 0)
      = total P off st id) ∧
    (remove P off st it).1.len = st.len - 1 := by
  unfold remove at h ⊢
  split
  · rename_i hf
    simp [hf] at h
  · rename_i p hf
    split
    · -- An overflow copy is released; the table is untouched.
      rename_i hmem
      refine ⟨hWF, fun id hid => hov id (List.mem_of_mem_erase hid), fun id => ?_, rfl⟩
      have := count_erase_add hmem id
      show count P off st.tab id + (st.overflow.erase it).count id + (if id = it then 1 else 0)
        = count P off st.tab id + st.overflow.count id
      omega
    · -- No overflow copy: the slot is cleared.
      rename_i hmem
      have hc := clear_found hoff hWF hw hf
      refine ⟨hc.1, fun id hid => ?_, fun id => ?_, rfl⟩
      · have hne : id ≠ it := fun heq => hmem (heq ▸ hid)
        have := hc.2 id
        have := hov id hid
        show 0 < count P off (st.tab.setIfInBounds p none) id
        simp only [hne, ite_false] at *
        omega
      · have := hc.2 id
        show count P off (st.tab.setIfInBounds p none) id + st.overflow.count id
            + (if id = it then 1 else 0)
          = count P off st.tab id + st.overflow.count id
        omega

/-- **A failed removal changes nothing.** -/
theorem remove_fail {st : State} {it : Item} (h : (remove P off st it).2 = false) :
    (remove P off st it).1 = st := by
  unfold remove at h ⊢
  split
  · rfl
  · rename_i p hf
    simp only [hf] at h
    split at h <;> simp at h

/-- **Removal succeeds exactly for items the filter reports as present.** -/
theorem remove_iff_contains (st : State) (it : Item) :
    (remove P off st it).2 = contains P off st.tab it := by
  rw [← findSlot_isSome]
  unfold remove
  cases findSlot P off st.tab it with
  | none => rfl
  | some p => dsimp only; split <;> rfl

/-- Releasing an overflow copy leaves the table untouched. -/
theorem remove_overflow {st : State} {it : Item} (h : (remove P off st it).2 = true)
    (hmem : it ∈ st.overflow) :
    (remove P off st it).1.tab = st.tab ∧
      (remove P off st it).1.overflow = st.overflow.erase it := by
  unfold remove at h ⊢
  split
  · rename_i hf
    simp [hf] at h
  · simp [hmem]

/-- Neither does removal. -/
theorem remove_overflow_le {st : State} (h : ∀ id, st.overflow.count id ≤ maxOverflow)
    (it id : Item) : (remove P off st it).1.overflow.count id ≤ maxOverflow := by
  unfold remove
  split
  · exact h id
  · split
    · exact Nat.le_trans (List.erase_sublist.count_le id) (h id)
    · exact h id

/-! ## Accepted items versus occupied slots -/

/-- **Counting bound behind the false-positive rate (table level).** Any
duplicate-free list of valid items that are all reported as present is no
longer than the number of occupied slots. -/
theorem accepted_le_occupied (hoff : ∀ f, off f < P.W) {t : Table} (hWF : WF P t)
    (ids : List Item) (hnodup : ids.Nodup) (hvalid : ∀ id, id ∈ ids → id.w < P.W)
    (hacc : ∀ id, id ∈ ids → contains P off t id = true) : ids.length ≤ occupied t := by
  rw [← length_idents_filterMap (P := P) (off := off)]
  -- Every accepted item is the identity of some occupied slot.
  have hsub : ∀ a, a ∈ ids → a ∈ (idents P off t).toList.filterMap id := by
    intro a ha
    have hpos := (contains_iff hoff hWF (hvalid a ha)).1 (hacc a ha)
    rw [← count_eq_count_idents, List.count_pos_iff] at hpos
    exact hpos
  exact nodup_length_le ids _ hnodup hsub

end WCF
