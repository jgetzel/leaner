import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs : @& Array Nat) : Array Nat := xs.push 1
@[noinline, expect decl] def g (a b : @& Int) : Nat × Int × Int := (a.natAbs, a, b)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  record "unique" "note" "*note[borrow.owned-use]*"]
def main : IO Unit := do
  let xs := Array.range 3
  IO.println (f xs)
  IO.println xs
  let a : Int := 2 ^ 70 + (xs.size : Int)
  IO.println (g a (-a))
  IO.println a
