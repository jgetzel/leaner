import Leaner.Annot.Expect
inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)

def Tree.root : Tree α → Option α
  | .leaf => none
  | .node _ v _ => some v

@[noinline, expect decl] def dag (n : Nat) (acc : Tree UInt64) : Tree UInt64 :=
  match n with
  | 0 => acc
  | k + 1 => dag k (.node acc k.toUInt64 acc)

@[noinline] def lst (n : Nat) : List UInt64 := (List.range n).map (·.toUInt64)

@[noinline, expect decl] def rep (n m : Nat) : Array (List UInt64) := Array.replicate n (lst m)

@[expect run]
def main (args : List String) : IO UInt32 := do
  IO.println s!"{(dag (60 + args.length / 100) .leaf).root}"
  IO.println s!"{(rep (2000 + args.length) 2000).foldl (fun a l => a + l.length) 0}"
  return 0
