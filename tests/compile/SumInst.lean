import Leaner.Annot.Expect
inductive Val where
  | null
  | int (i : Int64)
  | text (s : String)
  | blob (b : ByteArray)
  deriving Inhabited

structure Res where
  names : Array String := #[]
  rows : Array (Array Val) := #[]
  deriving Inhabited

structure Mark where
  n : Nat
  free : Array UInt32
  ok : Bool
  k : Nat
  log : Array UInt32

structure Pg where
  flags : Array UInt8
  sizes : Array UInt64
  txn : Mark
  stmt : Mark
  writes : UInt64

structure St where
  pg : Pg
  count : UInt64
  last : UInt64
  inTemp : Bool := false

structure Err where
  kind : UInt8
  msg : String

abbrev SM := EStateM Err St

def perr {α : Type} (m : String) : SM α := throw ⟨1, m⟩

@[noinline] def bump {α : Type} (a : α) : Nat → SM α
  | 0 => pure a
  | k + 1 => do
    if k == 13 then perr "bump"
    modify fun s => { s with count := s.count + 1 }
    bump a k

@[noinline] def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: r, k + 1 => nth? r k

@[noinline] def pickU (xs : List UInt64) (k : Nat) : Option UInt64 := nth? xs k

@[noinline] def scratchSum (n : Nat) : UInt64 := Id.run do
  let mut scratch : Array UInt64 := Array.mkEmpty n
  for i in [0:n] do scratch := scratch.push (i.toUInt64 * 3)
  let mut acc : UInt64 := 0
  for x in scratch do acc := acc + x
  return acc

mutual
def stmt (i : Nat) : Nat → SM Res
  | 0 => perr "too deep"
  | depth + 1 => do
    if i % 5 == 4 then
      modify fun s => { s with inTemp := true }
      let r ← stmt (i + 1) depth
      modify fun s => { s with inTemp := false }
      return r
    if i % 7 == 6 then
      if (← get).count > 1000000 then perr s!"too many {i}"
    ins i depth
    return {}

def ins (i : Nat) : Nat → SM Unit
  | 0 => perr "too deep"
  | depth + 1 => do
  for r in [0:i % 3 + 1] do
    let s ← get
    let n := s.pg.flags.size
    let j := (i + r) % n
    let v := scratchSum (i % 8 + 1) + (pickU [1, 2, 5] (i % 4)).getD 0
    if v == 7 then perr "seven"
    set { s with pg := { s.pg with flags := s.pg.flags.set! j 1, sizes := s.pg.sizes.set! j v, writes := s.pg.writes + 1 },
                 count := s.count + 1, last := v }
    bump () (i % 17)
    if i % 97 == 0 then
      let _ ← stmt (i + 1) depth
end

@[noinline] def run (k : Nat) : SM Unit := do
  for i in [0:k] do
    try let _ ← stmt i 4 catch e => if e.kind == 1 then pure () else throw e

@[expect run, herr ": box (EStateM\\.Result Err St|Option) lcAny for a conversion" under "--explain" × 0]
def main (args : List String) : IO Unit := do
  let pages := (args.head? >>= String.toNat?).getD 1000
  let k := ((args.drop 1).head? >>= String.toNat?).getD 20000
  let m0 : Mark := ⟨pages, #[], true, 0, #[]⟩
  let s0 : St := { pg := { flags := Array.replicate pages 0, sizes := Array.replicate pages 0, txn := m0, stmt := m0, writes := 0 }, count := 0, last := 0 }
  match (run k).run s0 with
  | .ok _ s => IO.println s!"{s.count} {s.last} {s.pg.writes} {s.pg.flags.foldl (fun a b => a + b.toNat) 0} {s.pg.sizes.foldl (· + ·) 0}"
  | .error e _ => IO.println s!"error {e.msg}"
