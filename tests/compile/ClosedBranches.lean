import Leaner.Annot.Expect
inductive Value where
  | null
  | int (i : Int64)
  | real (f : Float)
  | text (s : String)
  deriving Inhabited

@[inline] def boolV (b : Bool) : Value := .int (if b then 1 else 0)

@[noinline, expect decl, noc "lean_alloc" in "^cmpA$"] def cmpA (a b : Int64) : Value := boolV (a < b)

@[inline] def boolV2 (b : Bool) : Value := if b then .int 1 else .int 0

@[noinline, expect decl, noc "lean_alloc" in "^cmpB$"] def cmpB (a b : Int64) : Value := boolV2 (a < b)

@[noinline] def wrap (n : Nat) : List Nat := [n, n + 1]

@[noinline, expect decl, noc "lean_alloc" in "^pick$"] def pick (b : Bool) : List Nat := wrap (if b then 1 else 2)

structure P where
  a : UInt64
  b : UInt64

@[noinline, expect decl, noc "lean_alloc" in "^ptOf$"] def ptOf (n : UInt64) (b : Bool) : P := if b then ⟨1, 2⟩ else ⟨n, n + 3⟩

def score : Value → Int64
  | .int i => i
  | _ => 0

@[expect run] def main (args : List String) : IO Unit := do
  let n := args.length * 1000 + 300
  let mut acc : Int64 := 0
  let mut t := 0
  for i in [0:n] do
    acc := acc + score (cmpA i.toInt64 7) + score (cmpB 5 i.toInt64)
    t := t + (pick (i % 3 == 0)).foldl (· + ·) 0
    let q := ptOf i.toUInt64 (i % 2 == 0)
    t := t + (q.a + q.b).toNat
  IO.println s!"{acc} {t}"
