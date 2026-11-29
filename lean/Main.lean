/-
# `wcf-model`: replay an operation trace through the verified model

```
wcf-model <tracefile>
```

Trace format (text, decimal numbers):

```
<slots> <l> <k> <maxKicks> <offsetSeed> <rngState>      -- header
i <hash>                                                -- insert
c <hash>                                                -- contains
d <hash>                                                -- remove
```

For every operation one line
`<result> <len> <rngState> <digest> <overflowTotal>` is printed, where `digest`
is an FNV-1a-style hash of the raw slot values after the operation and
`overflowTotal` the number of overflow copies. After the last operation the
line `final v₀ v₁ …` lists all raw slot values, and the line
`overflow w:fp …` lists every overflow copy (first window and fingerprint),
sorted by `(w, fp)`.

The operations are `WCF.cInsert`, `WCF.cContains` and `WCF.cRemove` from
`WindowedCuckoo/Concrete.lean`, i.e. the very definitions the theorems are
about.
-/
import WindowedCuckoo.Concrete

open WCF

/-- Digest of the raw table contents: FNV-1a over the slot values. -/
def digest (k : Nat) (t : Table) : UInt64 :=
  let pk := 2 ^ k
  t.foldl (fun acc s => (acc ^^^ (encSlotWith pk s).toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The digest is taken over the verified slot encoding `encSlot`. -/
theorem digest_eq (k : Nat) (t : Table) :
    digest k t
      = t.foldl (fun acc s => (acc ^^^ (encSlot k s).toUInt64) * 0x100000001b3)
          0xcbf29ce484222325 := by
  simp only [digest, encSlotWith_eq]

def tokens (line : String) : List String :=
  (line.splitOn " ").filter fun s => !s.isEmpty

def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"not a natural number: '{s}'"

structure Setup where
  P : Params
  seed : UInt64
  st : State

def parseHeader (line : String) : Except String Setup := do
  match tokens line with
  | [slots, l, k, maxKicks, seed, rng] =>
    let slots ← parseNat slots
    let l ← parseNat l
    let k ← parseNat k
    let maxKicks ← parseNat maxKicks
    let seed ← parseNat seed
    let rng ← parseNat rng
    if h : 0 < l ∧ l < slots then
      let P : Params := { slots, l, k, maxKicks, l_pos := h.1, l_lt := h.2 }
      pure { P, seed := seed.toUInt64, st := State.empty P rng.toUInt64 }
    else
      throw s!"invalid shape: need 0 < l < slots, got l = {l}, slots = {slots}"
  | _ => throw "header must be: slots l k maxKicks offsetSeed rngState"

def report (P : Params) (st : State) (result : Bool) : String :=
  s!"{if result then 1 else 0} {st.len} {st.rng.toNat} {(digest P.k st.tab).toNat} {st.overflow.length}\n"

/-- The overflow copies as `w:fp`, sorted ascending by `(w, fp)`. -/
def overflowLine (st : State) : String :=
  let sorted := (st.overflow.map fun it => (it.w, it.fp)).mergeSort
    fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  sorted.foldl (fun acc x => acc ++ s!" {x.1}:{x.2}") "overflow"

/-- Runs one operation line; returns the new state and its output line. -/
def runOp (P : Params) (seed : UInt64) (st : State) (line : String) :
    Except String (State × String) := do
  match tokens line with
  | [op, hash] =>
    let h := (← parseNat hash).toUInt64
    match op with
    | "i" =>
      let r := cInsert P seed st h
      pure (r.1, report P r.1 r.2)
    | "c" => pure (st, report P st (cContains P seed st h))
    | "d" =>
      let r := cRemove P seed st h
      pure (r.1, report P r.1 r.2)
    | _ => throw s!"unknown operation '{op}'"
  | _ => throw s!"malformed operation line '{line}'"

def runTrace (lines : Array String) : Except String String := do
  let lines := lines.filter fun l => !(tokens l).isEmpty
  if h : 0 < lines.size then
    let setup ← parseHeader lines[0]
    let mut st := setup.st
    let mut out := ""
    for line in lines[1:] do
      let (st', s) ← runOp setup.P setup.seed st line
      st := st'
      out := out ++ s
    let slots := st.tab.foldl (fun acc s => acc ++ " " ++ toString (encSlot setup.P.k s)) "final"
    pure (out ++ slots ++ "\n" ++ overflowLine st ++ "\n")
  else
    throw "empty trace"

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let lines ← IO.FS.lines path
    match runTrace lines with
    | .ok out =>
      IO.print out
      pure 0
    | .error e =>
      IO.eprintln s!"wcf-model: {e}"
      pure 1
  | _ =>
    IO.eprintln "usage: wcf-model <tracefile>"
    pure 2
