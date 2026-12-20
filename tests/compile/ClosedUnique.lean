import tests.compile.ClosedUniqueLib
import Leaner.Annot
import Leaner.Annot.Expect

@[noinline, expect decl] def setFirst (a : unique (Array Nat)) (v : Nat) : unique (Array Nat) := a.set! 0 v

@[noinline, expect decl] def setInf (a : Array Nat) (v : Nat) : Array Nat := a.set! 0 v

@[noinline, expect decl] def viaInfer (v : Nat) : Array Nat := setInf #[4, 5, 6] v

@[noinline, expect decl] def twice (v : Nat) : Nat := (setInf #[1, 2, 3] v)[0]! + (setInf #[1, 2, 3] (v + 1))[0]! + #[1, 2, 3][0]!

@[expect run, leanlib "ClosedUniqueLib"] def main (args : List String) : IO Unit := do
  let n := args.length
  IO.println s!"{viaInfer n} {viaInfer (n + 7)} {twice n} {twice (n + 3)}"
  let mut s := 0
  for i in [0:4] do
    s := s + (setInf #[30, 40] (i + n))[0]! + #[30, 40][0]!
  IO.println s!"{s} {closedShared setFirst}"
