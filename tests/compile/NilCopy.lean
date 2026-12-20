import Leaner.Annot.Expect
import Std.Data.HashMap
open Std

structure MPath where
  fs : List Nat := []
  below : Bool := false
  deriving BEq, Hashable, Inhabited

@[noinline] def jumpsAdd (m : HashMap Nat (Array (Nat × HashMap Nat Nat))) (j n : Nat) (h : HashMap Nat Nat) :
    HashMap Nat (Array (Nat × HashMap Nat Nat)) :=
  m.insert j ((m.getD j #[]).push (n, h))

@[noinline] def firstFields (m : HashMap Nat (List MPath)) (x : Nat) : List Nat :=
  (m.getD x []).foldl (init := []) fun out π => match π.fs with
    | i :: _ => if out.contains i then out else out ++ [i]
    | [] => out

@[expect run]
def main (args : List String) : IO UInt32 := do
  let m : HashMap Nat (List MPath) := ({} : HashMap Nat (List MPath)).insert 3 [{ fs := [1, 2] }, { fs := [4] }, { fs := [1] }]
  let js := jumpsAdd (jumpsAdd {} 1 2 {}) 1 args.length (({} : HashMap Nat Nat).insert 5 6)
  IO.println s!"{firstFields m 3} {firstFields m 7} {(js.getD 1 #[]).size} {((js.getD 1 #[]).map (·.2.size)).toList}"
  return 0
