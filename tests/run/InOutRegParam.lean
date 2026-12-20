import Leaner.Annot.Expect
structure V where
  a : UInt64
  b : UInt64

structure Tot where
  s : UInt64
  t : UInt64
  u : UInt64

@[noinline, expect decl] def runTot (v : V) (n : Nat) (s : Tot) : Tot := Id.run do
  let mut s := s
  for i in [0:n] do
    s := { s := s.s + v.a + i.toUInt64, t := s.t + v.b * 2, u := s.u ^^^ (v.a + i.toUInt64) }
  return s

@[expect run] def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  let r := runTot { a := z + 5, b := z + 7 } (args.length + 9) { s := z, t := 1, u := 2 }
  IO.println s!"{r.s} {r.t} {r.u}"
