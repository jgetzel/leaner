import Leaner.Annot.Expect
@[noinline, expect decl] def mapCast (xs : Array Nat) : Array Int := xs.map Int.ofNat
@[noinline, expect decl] def mapCast2 (xs : List Nat) : List Int := xs.map (fun n => ((n : Nat) : Int))
@[noinline, expect decl] def apply1 (f : Nat → Int) (n : Nat) : Int := f n
@[noinline, expect decl] def viaInst (n : Nat) : Int := apply1 (NatCast.natCast) (n + 1) - apply1 Int.ofNat n
@[noinline, expect decl] def mkArr (xs : List Nat) : List (Array Nat) := xs.map (fun n => Array.mk [n])
@[noinline, expect decl] def mkArr2 (xs : List (List Nat)) : List (Array Nat) := xs.map Array.mk

@[expect run] def main (args : List String) : IO Unit := do
  let z := args.length
  IO.println s!"{mapCast #[z, 3, 2^70]} {mapCast2 [z, 5]} {viaInst z} {mkArr [z, 4]} {mkArr2 [[z], [1, 2]]}"
