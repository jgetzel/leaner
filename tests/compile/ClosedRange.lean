import Leaner.Annot.Expect
@[noinline, expect decl,
  c "___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*\\(\\)" in "^twice$" × 1,
  noc "List_(range_loop|replicateTR_loop|lengthTRAux)|lean_alloc_ctor" in "^twice$"] def twice (k : Nat) : Nat :=
  let xs := List.range 1000
  xs.foldl (· + ·) k + xs.length * k

@[noinline, expect decl,
  c "___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*\\(\\)" in "^reps$" × 1,
  noc "List_(range_loop|replicateTR_loop|lengthTRAux)|lean_alloc_ctor" in "^reps$"] def reps (k : Nat) : Nat :=
  let ys := List.replicate 500 (7 : Nat)
  ys.foldl (· + ·) k + ys.length * k

@[noinline, expect decl, noc "___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*\\(\\)" in "^fusedOnce", noc "lean_alloc_ctor" in "^fusedOnce"] def fusedOnce (k : Nat) : Nat :=
  (List.range 1000).foldl (· + ·) k

@[expect run] def main (args : List String) : IO Unit := do
  let mut s := 0
  for i in [0:200 + args.length] do
    s := s + twice i + reps i + fusedOnce i
  IO.println s!"{s}"
