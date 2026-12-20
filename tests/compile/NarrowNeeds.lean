import Leaner.Annot.Expect
@[expect decl,
  oracle "^oracle\tsummary\t" under "-T oracle-main 3"]
def f (p j : Nat) : Nat → Nat × Nat
  | 0 => if j < 100 then (p * p * p * p * p * p * p * p, 0) else (0, 0)
  | k + 1 => f p j k

@[expect decl] def g (a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let r := f a b 3
    g a b i (acc + (r.1 + r.1) % 1000003)

@[expect run] def main (args : List String) : IO Unit := do
  let n := args.length
  IO.println s!"{g (4000 + n) (5 + n) 3 0} {g (3 + n) (5 + n) 3 0} {g (3 + n) (500 + n) 3 0} {g (400000 + n) (5 + n) 3 0}"
