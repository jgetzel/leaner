import Leaner.Annot.Expect

def phase2 (b : Bool) (n : Nat) (s : String) (acc : Nat) : List Nat → Nat
  | [] => acc + s.length + (if b then 1 else 0)
  | x :: xs => phase2 b n s (acc + x * n + (if b then 1 else 0)) xs

def phase1 (n : Nat) (b : Bool) (s : String) (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => phase2 b n s (acc + x + n) xs

@[expect emitted]
def total (k : Nat) (b : Bool) (s : String) : Nat :=
  phase1 (k % 7 + 2) b s 0 ((List.range k).filter fun i => i % 3 != 1)

@[expect run]
def main (args : List String) : IO Unit := do
  let k := (args.head? >>= String.toNat?).getD 0
  for n in [0, 1, 2, 3, 5, 8, 13 + k, 100] do
    IO.println s!"{n} {total n true "ab"} {total n false "xyz"}"
