import tests.run.SpecLib

def dot (xs : Array P) : UInt64 := xs.foldl (fun s p => s + p.a * p.b) 0

def evens (n : Nat) : Std.HashMap UInt64 UInt64 := Id.run do
  let mut m : Std.HashMap UInt64 UInt64 := {}
  for i in [0:n] do
    m := m.insert (2 * i.toUInt64) i.toUInt64
  return m

def main (args : List String) : IO Unit := do
  let n := 2000 + args.length
  let xs : Array P := (Array.range n).map fun i => ⟨i.toUInt64, 3⟩
  IO.println (dot xs + SpecLib.sumP xs)
  let m := evens n
  let l := SpecLib.fill n
  let mut s : UInt64 := 0
  for i in [0:2 * n] do
    s := s + m.getD i.toUInt64 7 + SpecLib.look l i.toUInt64 + SpecLib.lookWith (· + 1) l i.toUInt64
  IO.println s
