import Leaner.Annot.Expect
inductive Tree where
  | nil
  | node (l r : Tree)

@[expect emitted] def make : Nat → UInt64 → Tree
  | 0, _ => .node .nil .nil
  | d + 1, i => .node (make d (2 * i)) (make d (2 * i + 1))

@[expect emitted] def check : Tree → UInt64
  | .nil => 1
  | .node l r => 1 + check l + check r

@[expect emitted] def fresh (d : Nat) : UInt64 := check (make d 1)

@[expect emitted] def twice (d : Nat) : UInt64 :=
  let t := make d 3
  check t + 2 * check t

@[expect emitted] def sharedArg (d : Nat) : UInt64 :=
  let t := make d 5
  let u := Tree.node t t
  check t + check u

def kept (d : Nat) : UInt64 × Tree :=
  let t := make d 7
  (check t, t)

@[expect run]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 0
  for d in [0:8] do
    let (a, t) := kept (d + n)
    IO.println s!"{d} {fresh (d + n)} {twice (d + n)} {sharedArg (d + n)} {a} {check t}"
