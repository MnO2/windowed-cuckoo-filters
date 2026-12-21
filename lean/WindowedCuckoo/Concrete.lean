/-
# The concrete filter

The generic model is instantiated with the hash arithmetic of
`src/geometry.rs`:

* `cWindow`  – first window: the high 64 bits of `hash * W` (multiply-shift
               range reduction; no power-of-two table size needed);
* `cFp`      – fingerprint in `1 … 2^k - 1`, from the low 32 bits of the hash;
* `cOffset`  – distance between a fingerprint's two windows, in `1 … W - 1`,
               from the SplitMix64-mixed fingerprint.

We prove the range facts the generic theorems need and restate the headline
results for the concrete filter. `Main.lean` executes exactly these
definitions.
-/
import WindowedCuckoo.Encoding

namespace WCF

theorem u64_lt (a : UInt64) : a.toNat < 2 ^ 64 := a.toBitVec.isLt

/-- Multiply-shift range reduction lands in range: the high 64 bits of
`a * n` are below `n`. -/
theorem mulhi_lt {a n : Nat} (ha : a < 2 ^ 64) (hn : 0 < n) : a * n / 2 ^ 64 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right ha hn)

/-- The high 64 bits of the product of a 64-bit word and a natural number:
`(a as u128 * n as u128) >> 64` in the implementation. -/
def mulhi (a : UInt64) (n : Nat) : Nat := a.toNat * n / 2 ^ 64

/-- `mulhi` computed through 32-bit halves, so that for the table sizes used
in tests no intermediate value needs arbitrary-precision arithmetic. -/
def mulhiFast (a : UInt64) (n : Nat) : Nat :=
  ((a >>> 32).toNat * n + (a &&& 0xFFFFFFFF).toNat * n / 4294967296) / 4294967296

theorem u64_low_half (a : UInt64) : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 32

theorem u64_high_half (a : UInt64) : (a >>> 32).toNat = a.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- The compiled model uses `mulhiFast`; this is the proof that it may. -/
@[csimp] theorem mulhi_eq_mulhiFast : @mulhi = @mulhiFast := by
  funext a n
  unfold mulhi mulhiFast
  rw [u64_low_half, u64_high_half]
  have h64 : (2 : Nat) ^ 64 = 4294967296 * 4294967296 := by decide
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h64, h32, ← Nat.div_div_eq_div_mul]
  congr 1
  have hsplit : a.toNat * n
      = 4294967296 * (a.toNat / 4294967296 * n) + a.toNat % 4294967296 * n := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]
  rw [hsplit, Nat.mul_add_div (by decide)]

/-- `Geometry::derive`, window part: `(hash as u128 * W) >> 64`. -/
def cWindow (W : Nat) (h : UInt64) : Nat := mulhi h W

/-- `Geometry::derive`, fingerprint part:
`(((hash & 0xFFFF_FFFF) * (2^k - 1)) >> 32) + 1`. -/
def cFp (k : Nat) (h : UInt64) : Nat :=
  (h &&& 0xFFFFFFFF).toNat * (2 ^ k - 1) / 4294967296 + 1

/-- `Geometry::offset`: `((mix64(fp ^ seed) as u128 * (W - 1)) >> 64) + 1`. -/
def cOffset (W : Nat) (seed : UInt64) (fp : Nat) : Nat :=
  mulhi (mix64 (fp.toUInt64 ^^^ seed)) (W - 1) + 1

/-- The item of a key hash. -/
def cIdent (P : Params) (h : UInt64) : Item := ⟨cFp P.k h, cWindow P.W h⟩

/-- The definitions above, spelled out as plain arithmetic on naturals. -/
theorem cWindow_eq (W : Nat) (h : UInt64) : cWindow W h = h.toNat * W / 2 ^ 64 := rfl

theorem cFp_eq (k : Nat) (h : UInt64) :
    cFp k h = h.toNat % 2 ^ 32 * (2 ^ k - 1) / 2 ^ 32 + 1 := by
  unfold cFp
  rw [u64_low_half]

theorem cOffset_eq (W : Nat) (seed : UInt64) (fp : Nat) :
    cOffset W seed fp = (mix64 (fp.toUInt64 ^^^ seed)).toNat * (W - 1) / 2 ^ 64 + 1 := rfl

theorem cWindow_lt {W : Nat} (hW : 0 < W) (h : UInt64) : cWindow W h < W :=
  mulhi_lt (u64_lt h) hW

theorem cFp_pos (k : Nat) (h : UInt64) : 0 < cFp k h := Nat.succ_pos _

/-- Fingerprints never exceed `2^k - 1`, so they fit in `k` bits and are never
the reserved value `0`. -/
theorem cFp_le {k : Nat} (hk : 0 < k) (h : UInt64) : cFp k h ≤ 2 ^ k - 1 := by
  have h1 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have h2 : h.toNat % 2 ^ 32 * (2 ^ k - 1) / 2 ^ 32 < 2 ^ k - 1 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by omega))
  rw [cFp_eq]
  omega

theorem cFp_lt {k : Nat} (hk : 0 < k) (h : UInt64) : cFp k h < 2 ^ k := by
  have := cFp_le hk h
  have : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

theorem cOffset_pos (W : Nat) (seed : UInt64) (fp : Nat) : 0 < cOffset W seed fp := Nat.succ_pos _

/-- Offsets are at most `W - 1`; together with `cOffset_pos` this makes the
two windows of a key distinct and both in range. -/
theorem cOffset_lt {W : Nat} (hW : 2 ≤ W) (seed : UInt64) (fp : Nat) : cOffset W seed fp < W := by
  have : (mix64 (fp.toUInt64 ^^^ seed)).toNat * (W - 1) / 2 ^ 64 < W - 1 :=
    mulhi_lt (u64_lt _) (by omega)
  rw [cOffset_eq]
  omega

/-! ## The eviction generator -/

theorem rngOut_lt (s : UInt64) : rngOut s < 2 ^ 32 := by
  unfold rngOut
  rw [u64_high_half]
  exact Nat.div_lt_of_lt_mul (u64_lt (mix64 s))

/-- The candidate index drawn in a walk step is below the number of
candidates, whatever is excluded. -/
theorem pickIdx_lt {r n : Nat} (hr : r < 2 ^ 32) (hn : 2 ≤ n) (excl : Option Nat) :
    pickIdx r excl n < n := by
  have hr : r < 4294967296 := hr
  unfold pickIdx
  cases excl with
  | none => exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hr (by omega))
  | some x =>
    have : r * (n - 1) / 4294967296 < n - 1 :=
      Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hr (by omega))
    dsimp only
    split <;> omega

/-- With an exclusion, the excluded candidate is never drawn. -/
theorem pickIdx_ne (r n x : Nat) : pickIdx r (some x) n ≠ x := by
  unfold pickIdx
  dsimp only
  split <;> omega

/-- The index a walk step evicts is one of the `2l` candidates. -/
theorem chooseVictim_lt (P : Params) (off : Nat → Nat) (t : Table) (rng : UInt64) (it : Item)
    (excl : Option Nat) : (chooseVictim P off t rng it excl).1 < 2 * P.l := by
  unfold chooseVictim
  split
  · rename_i idx h
    exact (firstIdx_some h).1
  · exact pickIdx_lt (rngOut_lt _) (by have := P.l_pos; omega) excl

/-- A walk step never evicts the excluded candidate (the slot the carried
entry was just evicted from). -/
theorem chooseVictim_ne (P : Params) (off : Nat → Nat) (t : Table) (rng : UInt64) (it : Item)
    (x : Nat) : (chooseVictim P off t rng it (some x)).1 ≠ x := by
  unfold chooseVictim
  split
  · rename_i idx h
    have := (firstIdx_some h).2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.some.injEq] at this
    exact fun h' => this.1 h'.symm
  · exact pickIdx_ne _ _ _

/-- For an index below `2l`, the model's choice bit `l ≤ idx` is the
implementation's `idx / l` (equivalently `idx >> log2 l`). -/
theorem choice_eq_div {l idx : Nat} (h : idx < 2 * l) :
    idx / l = if l ≤ idx then 1 else 0 := by
  split
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

section

variable (P : Params) (seed : UInt64)

theorem cOffset_lt_W (f : Nat) : cOffset P.W seed f < P.W := cOffset_lt P.two_le_W seed f

theorem cIdent_valid (h : UInt64) : (cIdent P h).w < P.W :=
  cWindow_lt (by have := P.two_le_W; omega) h

theorem cIdent_fp (hk : 0 < P.k) (h : UInt64) :
    0 < (cIdent P h).fp ∧ (cIdent P h).fp < 2 ^ P.k :=
  ⟨cFp_pos _ _, cFp_lt hk h⟩

/-- The two windows of a key are distinct. -/
theorem cWindows_ne (h : UInt64) :
    win P (cOffset P.W seed) (cIdent P h) true ≠ win P (cOffset P.W seed) (cIdent P h) false := by
  simp only [win, Bool.false_eq_true, ite_true, ite_false]
  exact fwd_ne (cOffset_lt_W P seed _) (cOffset_pos _ _ _)

/-! ## The concrete operations (these are what `wcf-model` runs) -/

/-- Insert a key hash. -/
def cInsert (st : State) (h : UInt64) : State × Bool :=
  insert P (cOffset P.W seed) st (cIdent P h)

/-- Look a key hash up. -/
def cContains (st : State) (h : UInt64) : Bool :=
  contains P (cOffset P.W seed) st.tab (cIdent P h)

/-- Remove a key hash. -/
def cRemove (st : State) (h : UInt64) : State × Bool :=
  remove P (cOffset P.W seed) st (cIdent P h)

/-- Reachable states of the concrete filter; keys are 64-bit hashes. -/
abbrev CReach : State → List UInt64 → Prop := Reach P (cOffset P.W seed) (cIdent P)

variable {P seed}

/-- **No false negatives** for the concrete filter. -/
theorem concrete_no_false_negatives {st : State} {bag : List UInt64} (h : CReach P seed st bag)
    {x : UInt64} (hx : x ∈ bag) : cContains P seed st x = true :=
  no_false_negatives (cOffset_lt_W P seed) (cIdent_valid P) h hx

/-- **Positives are exactly (fingerprint, window) collisions with the bag.** -/
theorem concrete_contains_iff {st : State} {bag : List UInt64} (h : CReach P seed st bag)
    (y : UInt64) : cContains P seed st y = true ↔ ∃ x, x ∈ bag ∧ cIdent P x = cIdent P y :=
  contains_iff_bag (cOffset_lt_W P seed) (cIdent_valid P) h y

/-- **A failed insertion leaves the table, the length and the overflow
unchanged.** -/
theorem concrete_insert_fail {st : State} {x : UInt64} (h : (cInsert P seed st x).2 = false) :
    (cInsert P seed st x).1.tab = st.tab ∧ (cInsert P seed st x).1.len = st.len ∧
      (cInsert P seed st x).1.overflow = st.overflow :=
  insert_fail h

/-- **Inserting a saturated key succeeds**: once all `2l` candidate slots hold
copies of a key's item, further copies are counted in the overflow, up to
`maxOverflow = 2^32 - 1` of them. -/
theorem concrete_insert_saturated {st : State} {x : UInt64}
    (hpl : place P (cOffset P.W seed) st.tab (cIdent P x) = none)
    (hsat : saturated P (cOffset P.W seed) st.tab (cIdent P x) = true)
    (hroom : st.overflow.count (cIdent P x) < maxOverflow) :
    (cInsert P seed st x).2 = true :=
  (insert_saturated hpl hsat hroom).1

/-- Overflow counts fit in 32 bits. -/
theorem concrete_overflow_count_lt {st : State} {bag : List UInt64} (h : CReach P seed st bag)
    (id : Item) : st.overflow.count id < 2 ^ 32 := by
  have := overflow_count_le h id
  unfold maxOverflow at this
  omega

/-- Removing a key that is in the bag succeeds. -/
theorem concrete_remove_present {st : State} {bag : List UInt64} (h : CReach P seed st bag)
    {x : UInt64} (hx : x ∈ bag) : (cRemove P seed st x).2 = true :=
  remove_present (cOffset_lt_W P seed) (cIdent_valid P) h hx

/-- The table stays well-formed, hence every slot access is in bounds. -/
theorem concrete_wf {st : State} {bag : List UInt64} (h : CReach P seed st bag) : WF P st.tab :=
  (h.inv (cOffset_lt_W P seed) (cIdent_valid P)).wf

/-- The length is the size of the bag; it splits into occupied slots (at most
`slots`) and overflow copies. -/
theorem concrete_len {st : State} {bag : List UInt64} (h : CReach P seed st bag) :
    st.len = bag.length ∧ occupied st.tab + st.overflow.length = st.len ∧
      occupied st.tab ≤ P.slots :=
  ⟨len_eq_bag (cOffset_lt_W P seed) (cIdent_valid P) h,
    occupied_add_overflow (cOffset_lt_W P seed) (cIdent_valid P) h,
    occupied_le_slots (cOffset_lt_W P seed) (cIdent_valid P) h⟩

/-- An item with overflow copies always keeps a copy in the table. -/
theorem concrete_overflow_in_table {st : State} {bag : List UInt64} (h : CReach P seed st bag)
    {id : Item} (hid : id ∈ st.overflow) : 0 < count P (cOffset P.W seed) st.tab id :=
  (h.inv (cOffset_lt_W P seed) (cIdent_valid P)).ov id hid

/-- At most `occupied` distinct (fingerprint, window) pairs are accepted. -/
theorem concrete_accepted_le_occupied {st : State} {bag : List UInt64}
    (h : CReach P seed st bag) (ids : List Item) (hnodup : ids.Nodup)
    (hvalid : ∀ id, id ∈ ids → id.w < P.W)
    (hacc : ∀ id, id ∈ ids → contains P (cOffset P.W seed) st.tab id = true) :
    ids.length ≤ occupied st.tab :=
  accepted_le_occupied_reach (cOffset_lt_W P seed) (cIdent_valid P) h ids hnodup hvalid hacc

/-- Raw slot values faithfully represent the model table: with `k ≥ 1`
fingerprint bits and window size at most `2^b`, every occupied slot packs to a
non-zero value below `2^(k+1+b)` that decodes back to the entry. -/
theorem concrete_stored_encoding (hk : 0 < P.k) {b : Nat} (hb : P.l ≤ 2 ^ b) {st : State}
    {bag : List UInt64} (h : CReach P seed st bag) {p : Nat} {e : Entry}
    (he : slotAt st.tab p = some e) :
    0 < enc P.k e ∧ enc P.k e < 2 ^ (P.k + 1 + b) ∧ dec P.k (enc P.k e) = e :=
  stored_encoding (cOffset_lt_W P seed) (cIdent_valid P) (cIdent_fp P hk) hb h he

end

end WCF
