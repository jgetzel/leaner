import Leaner.Annot
import Leaner.Annot.NoAlloc
import LeanerPar

@[noinline, no_alloc] def frame (xs : unique FloatArray) (dt : Float) : unique FloatArray :=
  let xs := xs.parMap (fun x => x + dt * 0.5)
  xs.parMap (fun x => if x > 10.0 then x - 10.0 else x)

@[noinline] def frames (a : unique FloatArray) : Nat → FloatArray
  | 0 => a
  | k + 1 => frames (frame a 0.25) k

def main : IO Unit := do
  let mut a := FloatArray.emptyWithCapacity 4096
  for i in [0:4096] do
    a := a.push ((i % 17).toFloat / 4.0)
  let b := frames a 200
  let mut s := 0.0
  for i in [0:b.size] do
    s := s + b[i]!
  IO.println s!"{b.size} {s}"
