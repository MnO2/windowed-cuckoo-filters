/-
# Executable model of the (2, l) windowed cuckoo filter

This file is a transliteration of `src/reference.rs` (the naive Rust oracle),
which in turn follows the same algorithm as the optimised implementation in
`src/filter.rs`. Everything here is executable: `Main.lean` replays operation
traces through exactly these definitions, and the Rust test-suite compares the
result, slot by slot, with the real filter.

The model is generic in the hash functions. After hashing, an operation only
depends on the key's `Item` (fingerprint and first window) and on the offset
function `off` that maps a fingerprint to the distance between its two windows.
-/

namespace WCF

/-- Static shape of a filter. `slots` may be any number larger than `l`; in
particular it need not be a power of two. -/
structure Params where
  /-- Number of slots `s`. -/
  slots : Nat
  /-- Window size: a key may be stored in any of `l` consecutive slots. -/
  l : Nat
  /-- Fingerprint bits (only used by the slot encoding and the concrete hash). -/
  k : Nat
  /-- Maximum number of evictions per insertion. -/
  maxKicks : Nat
  l_pos : 0 < l
  l_lt : l < slots

/-- Number of windows. Window `w` covers slots `w, w+1, …, w+l-1`. -/
def Params.W (P : Params) : Nat := P.slots - P.l + 1

/-- Contents of an occupied slot. -/
structure Entry where
  /-- Fingerprint. -/
  fp : Nat
  /-- Choice bit: `false` = stored through the first window, `true` = second. -/
  c : Bool
  /-- Offset of the slot inside that window. -/
  j : Nat
deriving DecidableEq, Repr

/-- What the filter knows about a key: its fingerprint and its *first* window.
Two keys with the same `Item` are indistinguishable to the filter. -/
structure Item where
  fp : Nat
  w : Nat
deriving DecidableEq, Repr

/-- The slot array. `none` is an empty slot. -/
abbrev Table := Array (Option Entry)

/-- First window → second window: `(w + d) mod W` for `w, d < W`. -/
def fwd (W w d : Nat) : Nat := if w + d < W then w + d else w + d - W

/-- Second window → first window: `(w - d) mod W` for `w, d < W`. -/
def bwd (W w d : Nat) : Nat := if d ≤ w then w - d else w + W - d

/-- Total slot read: out-of-range positions read as empty. (The theorems show
that no operation ever reads out of range.) -/
@[inline] def slotAt (t : Table) (p : Nat) : Option Entry := t.getD p none

/-- The least `j` with `p j` among `s, s+1, …, s+n-1`, if any. -/
def firstIdxFrom (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, s => if p s then some s else firstIdxFrom p n (s + 1)

/-- The least `j < n` with `p j`, if any. -/
def firstIdx (n : Nat) (p : Nat → Bool) : Option Nat := firstIdxFrom p n 0

/-! ## SplitMix64, the generator that drives eviction walks -/

def mix64 (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Next generator state. -/
def rngNext (s : UInt64) : UInt64 := s + 0x9E3779B97F4A7C15

/-- The 32-bit random number used by a step that leaves the generator in
state `s`: the high half of the SplitMix64 output. -/
def rngOut (s : UInt64) : Nat := (mix64 s >>> 32).toNat

/-- Maps a 32-bit random number `r` to a candidate index below `n`, skipping
the excluded candidate (if any): `r * n >> 32`. (`4294967296` is `2^32`.) -/
def pickIdx (r : Nat) (excl : Option Nat) (n : Nat) : Nat :=
  match excl with
  | none => r * n / 4294967296
  | some x =>
    let i := r * (n - 1) / 4294967296
    if x ≤ i then i + 1 else i

section Ops

variable (P : Params) (off : Nat → Nat)

/-- The window of an item for a given choice bit. -/
def win (it : Item) (c : Bool) : Nat :=
  if c then fwd P.W it.w (off it.fp) else it.w

/-- The identity of the entry `e` found at slot `p`: its fingerprint and its
first window, recovered from the position, the window-offset bits and the
choice bit. -/
def home (p : Nat) (e : Entry) : Item :=
  ⟨e.fp, if e.c then bwd P.W (p - e.j) (off e.fp) else p - e.j⟩

/-- Offset of the first empty slot of window `w`. -/
def firstEmpty (t : Table) (w : Nat) : Option Nat :=
  firstIdx P.l fun j => (slotAt t (w + j)).isNone

/-- Offset of the first slot of window `w` holding fingerprint `fp` with
choice bit `c` (and, necessarily, its own offset). -/
def find (t : Table) (w fp : Nat) (c : Bool) : Option Nat :=
  firstIdx P.l fun j => slotAt t (w + j) == some ⟨fp, c, j⟩

/-- Stores the item in the first empty slot of its first window, else of its
second window. `none` if all `2l` candidate slots are taken. -/
def place (t : Table) (it : Item) : Option Table :=
  match firstEmpty P t (win P off it false) with
  | some j => some (t.setIfInBounds (win P off it false + j) (some ⟨it.fp, false, j⟩))
  | none =>
    match firstEmpty P t (win P off it true) with
    | some j => some (t.setIfInBounds (win P off it true + j) (some ⟨it.fp, true, j⟩))
    | none => none

/-- Membership query. -/
def contains (t : Table) (it : Item) : Bool :=
  (find P t (win P off it false) it.fp false).isSome ||
    (find P t (win P off it true) it.fp true).isSome

/-- Position of the first slot matching the item (first window first). -/
def findSlot (t : Table) (it : Item) : Option Nat :=
  match find P t (win P off it false) it.fp false with
  | some j => some (win P off it false + j)
  | none =>
    match find P t (win P off it true) it.fp true with
    | some j => some (win P off it true + j)
    | none => none

/-- Is the item *saturated*: does every one of its `2l` candidate slots
already hold a copy of this very item? Then no eviction can make room for
another copy. (Candidate `idx` is slot `idx % l` of window `idx / l`.) -/
def saturated (t : Table) (it : Item) : Bool :=
  (firstIdx (2 * P.l) fun idx =>
    match slotAt t (win P off it (decide (P.l ≤ idx)) + idx % P.l) with
    | none => true
    | some e => home P off (win P off it (decide (P.l ≤ idx)) + idx % P.l) e != it).isNone

/-- Outcome of an eviction walk. `log` records `(position, previous value)`
for every overwritten slot, most recent first. -/
structure WalkResult where
  ok : Bool
  tab : Table
  rng : UInt64
  log : List (Nat × Option Entry)

/-- One-step lookahead: does the occupant of candidate slot `idx` of `it` have
a free slot in one of its own two windows? If so, evicting it resolves the
insertion at once. (Candidate `idx` is slot `idx % l` of window `idx / l`.) -/
def canRelocate (t : Table) (it : Item) (idx : Nat) : Bool :=
  let p := win P off it (decide (P.l ≤ idx)) + idx % P.l
  match slotAt t p with
  | none => true -- dead: candidate slots of a walk item are occupied
  | some e =>
    let it' := home P off p e
    (firstEmpty P t (win P off it' false)).isSome || (firstEmpty P t (win P off it' true)).isSome

/-- Chooses the candidate to evict, returning its index and the generator
state afterwards.

The first candidate (other than the excluded one) whose occupant can be
relocated directly is preferred. Only if there is none, a random candidate is
drawn, and only then does the generator advance. -/
def chooseVictim (t : Table) (rng : UInt64) (it : Item) (excl : Option Nat) : Nat × UInt64 :=
  match firstIdx (2 * P.l) fun idx => excl != some idx && canRelocate P off t it idx with
  | some idx => (idx, rng)
  | none =>
    let rng' := rngNext rng
    (pickIdx (rngOut rng') excl (2 * P.l), rng')

/-- Random-walk insertion of `it`, whose `2l` candidate slots are all taken.

Each step overwrites a candidate slot of the carried item (chosen by
`chooseVictim`) with the carried item and continues with the evicted entry:
its identity is recovered with `home`, it is placed if one of its windows has
room, and otherwise the walk goes on from any of its candidates except the
slot it just left (`excl`). -/
def walk : Nat → Table → UInt64 → Item → Option Nat → List (Nat × Option Entry) → WalkResult
  | 0, t, rng, _, _, log => ⟨false, t, rng, log⟩
  | fuel + 1, t, rng, it, excl, log =>
    let pick := chooseVictim P off t rng it excl
    let idx := pick.1
    let rng' := pick.2
    let c := decide (P.l ≤ idx)
    let j := idx % P.l
    let p := win P off it c + j
    -- Read the victim before overwriting it (this also keeps `t` uniquely
    -- referenced, so the write below happens in place when compiled).
    let old := slotAt t p
    let t' := t.setIfInBounds p (some ⟨it.fp, c, j⟩)
    let log' := (p, old) :: log
    match old with
    | none =>
      -- Dead code: the slot is always occupied (`walk_victim_occupied`).
      ⟨true, t', rng', log'⟩
    | some e =>
      let it' := home P off p e
      match place P off t' it' with
      | some t'' => ⟨true, t'', rng', log'⟩
      | none => walk fuel t' rng' it' (some ((if e.c then P.l else 0) + e.j)) log'

/-- Replays an undo log (most recent entry first). -/
def undo (log : List (Nat × Option Entry)) (t : Table) : Table :=
  log.foldl (fun t pe => t.setIfInBounds pe.1 pe.2) t

/-- Mutable state of a filter. -/
structure State where
  tab : Table
  /-- Number of stored keys: occupied slots plus overflow copies. -/
  len : Nat
  /-- Eviction generator state. -/
  rng : UInt64
  /-- Overflow copies of saturated items, as a multiset. An item can occupy at
  most `2l` slots; further copies of it are only counted here. Lookups never
  consult this list. -/
  overflow : List Item

/-- The empty filter. -/
def State.empty (rng : UInt64) : State := ⟨Array.replicate P.slots none, 0, rng, []⟩

/-- Largest number of overflow copies of one item: the implementation counts
them in a `u32`. -/
def maxOverflow : Nat := 2 ^ 32 - 1

/-- Insertion. Returns the new state and whether the item was stored.

* If one of the candidate slots is free, the item goes there.
* Otherwise, if the item is saturated, the copy is counted in `overflow`
  (table and generator untouched), unless the item already has `maxOverflow`
  overflow copies; then the insertion fails without any effect.
* Otherwise an eviction walk is attempted; on failure it is rolled back with
  the undo log. -/
def insert (st : State) (it : Item) : State × Bool :=
  match place P off st.tab it with
  | some t' => ({ st with tab := t', len := st.len + 1 }, true)
  | none =>
    if saturated P off st.tab it then
      if st.overflow.count it < maxOverflow then
        ({ st with overflow := it :: st.overflow, len := st.len + 1 }, true)
      else (st, false)
    else
      let r := walk P off P.maxKicks st.tab st.rng it none []
      if r.ok then ({ st with tab := r.tab, len := st.len + 1, rng := r.rng }, true)
      else ({ st with tab := undo r.log r.tab, rng := r.rng }, false)

/-- Removal of one copy. Returns the new state and whether a copy was found.

A copy is found iff a slot matches. Overflow copies are released first: if the
item has one, it is dropped and the table is left alone; otherwise the
matching slot is cleared. -/
def remove (st : State) (it : Item) : State × Bool :=
  match findSlot P off st.tab it with
  | none => (st, false)
  | some p =>
    if it ∈ st.overflow then
      ({ st with overflow := st.overflow.erase it, len := st.len - 1 }, true)
    else
      ({ st with tab := st.tab.setIfInBounds p none, len := st.len - 1 }, true)

end Ops

end WCF
