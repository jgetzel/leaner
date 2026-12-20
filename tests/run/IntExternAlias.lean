import Leaner.Annot.Expect
@[extern "lean_int_add"] def myAdd (m n : @& Int) : Int := m + n
@[extern "lean_int_neg"] def myNeg (m : @& Int) : Int := -m

@[noinline, expect decl] def sumAll (xs : List Int) : Int := xs.foldl myAdd 0
@[noinline, expect decl] def negSum (xs : List Int) : Int := myNeg (sumAll xs)

@[expect run] def main (args : List String) : IO Unit := do
  let z : Int := args.length
  IO.println s!"{sumAll [z, 3, -7, 2^70, -(2^63)]} {negSum [z + 1, 2^64]} {myAdd (2^62) (2^62)}"
