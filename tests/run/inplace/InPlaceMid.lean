import InPlaceLib

@[noinline] def keepPush (rows : Array Nat) (r : Nat) : Except String (Array Nat) := pure (rows.push r)

def runHandoff (_m k n : Nat) : Nat :=
  match foldRows 0 keepPush (mkXs k 0) n with
  | .ok a => sumXs a
  | .error _ => 0

abbrev Update := Array Nat → Nat → Array Nat

@[noinline] def both (f g : Update) (frame : Frame (Array Nat)) : Nat :=
  let a := applyFrame f frame
  let b := applyFrame g frame
  a[0]! + b[0]!

@[noinline] def runMixed (f : Update) (k n : Nat) : Nat := Id.run do
  let mut a := Array.replicate k 3
  let old := both f (fun b i => b.set! 0 (i + 2)) (.nested (.entry a 1))
  for i in [:n] do
    a := applyFrame f (.entry a i)
  return old + a[0]! + a.size
