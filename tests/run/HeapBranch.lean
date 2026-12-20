import Leaner.Annot.Expect
@[noinline, expect decl] unsafe def sizeOrTwiceU (isArr : Bool) (x : NonScalar) : List Nat :=
  if isArr then [(unsafeCast x : Array Nat).size] else (unsafeCast x : List Nat) ++ (unsafeCast x : List Nat)

unsafe def runU (isArr : Bool) (l : List Nat) (a : Array Nat) : List Nat :=
  sizeOrTwiceU isArr (if isArr then unsafeCast a else unsafeCast l)
@[implemented_by runU] opaque run (isArr : Bool) (l : List Nat) (a : Array Nat) : List Nat

@[expect run] def main : IO Unit := do
  let z := (← IO.getEnv "HPL_Z").map (·.length) |>.getD 0
  IO.println s!"{run (z == 0) [] #[1, 2, 3]} {run (z != 0) [] #[1]} {run (z != 0) [4, 5 + z] #[]}"
