import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs : unique (Array Nat)) (n : Nat) : unique (Array Nat) :=
  if n == 0 then #[] else xs.push n

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f (copy #[1]) 0, f #[1] 2)
