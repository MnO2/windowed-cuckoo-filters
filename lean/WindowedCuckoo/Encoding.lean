/-
# Slot encoding

An entry is packed into a slot as `fp | c << k | j << (k + 1)`
(`Geometry::encode` in `src/geometry.rs`), and the all-zero slot means
"empty". We show that packing is lossless, that it fits in `k + 1 + b` bits
when the window size is `2^b`, and that an entry with a non-zero fingerprint is
never packed to zero, so "empty" is unambiguous.
-/
import WindowedCuckoo.Trace

namespace WCF

/-- `Geometry::encode`: the slot value of an entry. -/
def enc (k : Nat) (e : Entry) : Nat :=
  e.fp ||| ((if e.c then 1 else 0) <<< k) ||| (e.j <<< (k + 1))

/-- `Geometry::decode`: the entry held by a (non-zero) slot value. -/
def dec (k : Nat) (v : Nat) : Entry :=
  ⟨v &&& (2 ^ k - 1), (v >>> k) &&& 1 == 1, v >>> (k + 1)⟩

/-- Raw value of a slot: `0` for an empty slot. -/
def encSlot (k : Nat) : Option Entry → Nat
  | none => 0
  | some e => enc k e

/-- Inverse of `encSlot`. -/
def decSlot (k : Nat) (v : Nat) : Option Entry := if v = 0 then none else some (dec k v)

/-- `enc` with the power of two precomputed (`pk = 2^k`); used by the trace
replayer to digest whole tables quickly. -/
def encWith (pk : Nat) (e : Entry) : Nat :=
  e.fp ||| (if e.c then pk else 0) ||| (e.j * (2 * pk))

/-- `encSlot` with the power of two precomputed. -/
def encSlotWith (pk : Nat) : Option Entry → Nat
  | none => 0
  | some e => encWith pk e

theorem encWith_eq (k : Nat) (e : Entry) : encWith (2 ^ k) e = enc k e := by
  unfold encWith enc
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  cases e.c <;> simp

theorem encSlotWith_eq (k : Nat) (s : Option Entry) : encSlotWith (2 ^ k) s = encSlot k s := by
  cases s with
  | none => rfl
  | some e => exact encWith_eq k e

/-- For fingerprints below `2^k` the three fields do not overlap, so the
bitwise OR is a sum. -/
theorem enc_eq_add {k : Nat} {e : Entry} (h : e.fp < 2 ^ k) :
    enc k e = e.fp + 2 ^ k * ((if e.c then 1 else 0) + 2 * e.j) := by
  unfold enc
  have hm : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : ((if e.c then 1 else 0) <<< k) + e.fp = ((if e.c then 1 else 0) <<< k) ||| e.fp :=
    Nat.shiftLeft_add_eq_or_of_lt h _
  have hlt : ((if e.c then 1 else 0) <<< k) + e.fp < 2 ^ (k + 1) := by
    rw [Nat.shiftLeft_eq, Nat.pow_succ]
    split <;> omega
  have h2 := Nat.shiftLeft_add_eq_or_of_lt hlt e.j
  rw [Nat.or_comm e.fp, ← h1, Nat.or_comm, ← h2, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc (2 ^ k) 2 e.j, Nat.mul_comm e.j]
  split <;> omega

/-- **Packing is lossless.** -/
theorem dec_enc {k : Nat} {e : Entry} (h : e.fp < 2 ^ k) : dec k (enc k e) = e := by
  have hm : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [enc_eq_add h]
  obtain ⟨fp, c, j⟩ := e
  simp only at h ⊢
  have hmod : (fp + 2 ^ k * ((if c then 1 else 0) + 2 * j)) % 2 ^ k = fp := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  have hdiv : (fp + 2 ^ k * ((if c then 1 else 0) + 2 * j)) / 2 ^ k = (if c then 1 else 0) + 2 * j := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h, Nat.zero_add]
  have hdiv2 : (fp + 2 ^ k * ((if c then 1 else 0) + 2 * j)) / 2 ^ (k + 1) = j := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
    split <;> omega
  unfold dec
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.and_one_is_mod, hmod, hdiv, hdiv2]
  cases c <;> simp <;> omega

/-- A slot value fits in `k + 1 + b` bits when window offsets fit in `b` bits. -/
theorem enc_lt {k b : Nat} {e : Entry} (h : e.fp < 2 ^ k) (hj : e.j < 2 ^ b) :
    enc k e < 2 ^ (k + 1 + b) := by
  rw [enc_eq_add h]
  have hm : 0 < 2 ^ k := Nat.two_pow_pos k
  -- (c + 2j) + 1 ≤ 2 * 2^b
  have hle : (if e.c then 1 else 0) + 2 * e.j + 1 ≤ 2 * 2 ^ b := by split <;> omega
  have hmul := Nat.mul_le_mul_left (2 ^ k) hle
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hpow : 2 ^ (k + 1 + b) = 2 ^ k * (2 * 2 ^ b) := by
    rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  rw [hpow]
  omega

/-- An entry with a non-zero fingerprint never packs to the "empty" value. -/
theorem enc_pos {k : Nat} {e : Entry} (h : 0 < e.fp) : 0 < enc k e := by
  unfold enc
  exact Nat.lt_of_lt_of_le h (Nat.le_trans Nat.left_le_or Nat.left_le_or)

/-- Slots round-trip through their raw values. -/
theorem decSlot_encSlot {k : Nat} {s : Option Entry}
    (h : ∀ e, s = some e → 0 < e.fp ∧ e.fp < 2 ^ k) : decSlot k (encSlot k s) = s := by
  cases s with
  | none => simp [encSlot, decSlot]
  | some e =>
    have he := h e rfl
    have hpos := enc_pos (k := k) he.1
    have hne : enc k e ≠ 0 := by omega
    show (if enc k e = 0 then none else some (dec k (enc k e))) = some e
    simp [hne, dec_enc he.2]

section

variable {Key : Type} [DecidableEq Key] {P : Params} {off : Nat → Nat} {ident : Key → Item}

/-- Every stored entry carries the fingerprint of some key of the bag. -/
theorem stored_fp (hoff : ∀ f, off f < P.W) (hident : ∀ x, (ident x).w < P.W) {st : State}
    {bag : List Key} (h : Reach P off ident st bag) {p : Nat} {e : Entry}
    (he : slotAt st.tab p = some e) : ∃ x, x ∈ bag ∧ (ident x).fp = e.fp := by
  have hinv := h.inv hoff hident
  have hpos : 0 < count P off st.tab (home P off p e) := count_pos_iff.2 ⟨p, e, he, rfl⟩
  rw [count_pos_iff_total_pos hinv.ov, hinv.total_eq, List.count_pos_iff, List.mem_map] at hpos
  obtain ⟨x, hx, hid⟩ := hpos
  exact ⟨x, hx, by rw [hid]; rfl⟩

/-- **The raw table is a faithful image of the model table.** If key
fingerprints lie in `1 … 2^k - 1` and the window size is at most `2^b`, then in
every reachable state each occupied slot packs to a non-zero value below
`2^(k+1+b)` from which the entry can be recovered. -/
theorem stored_encoding (hoff : ∀ f, off f < P.W) (hident : ∀ x, (ident x).w < P.W)
    (hfp : ∀ x, 0 < (ident x).fp ∧ (ident x).fp < 2 ^ P.k) {b : Nat} (hb : P.l ≤ 2 ^ b)
    {st : State} {bag : List Key} (h : Reach P off ident st bag) {p : Nat} {e : Entry}
    (he : slotAt st.tab p = some e) :
    0 < enc P.k e ∧ enc P.k e < 2 ^ (P.k + 1 + b) ∧ dec P.k (enc P.k e) = e := by
  obtain ⟨x, -, hx⟩ := stored_fp hoff hident h he
  have hr := hfp x
  rw [hx] at hr
  have hj := ((h.inv hoff hident).wf.slotAt P he).1
  exact ⟨enc_pos hr.1, enc_lt hr.2 (by omega), dec_enc hr.2⟩

end

end WCF
