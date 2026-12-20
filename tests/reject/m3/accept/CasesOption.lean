import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs : unique (Array Nat)) (o : Option Nat) : unique (Array Nat) :=
  match o with
  | some n => xs.push n
  | none => xs

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f (copy #[1]) (some 2), f #[1] none)
