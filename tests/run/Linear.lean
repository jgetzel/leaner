import Leaner.Annot.Expect
@[expect decl]
def nonlin (n : Nat) : Array UInt64 × Array UInt64 :=
  let a := (Array.replicate n (7 : UInt64)).markLinear
  let b := a.set! 0 9
  (a, b)

@[expect run,
  exec env "LEAN_ABORT_ON_NONLINEAR=1" exit 1 stderr "markLinear. was used non-linearly"]
def main (args : List String) : IO UInt32 := do
  IO.println s!"{nonlin (2 + args.length)}"
  return 0
