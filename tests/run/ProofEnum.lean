import Leaner.Annot.Expect
inductive Prog (a b : Nat) : Type where
  | stay : a = b → Prog a b
  | moved : a < b → Prog a b

@[noinline, expect decl] def mk (a b : Nat) (h : a ≤ b) : Prog a b :=
  if e : a = b then .stay e else .moved (by omega)

@[expect decl] def score (a b : Nat) (h : a ≤ b) : Nat :=
  match mk a b h with
  | .stay _ => 1
  | .moved _ => 2

@[expect decl] def run (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := s + (if h : i ≤ n / 2 then score i (n / 2) h else 0)
  return s

@[expect run] def main : IO Unit := IO.println (run 100)
