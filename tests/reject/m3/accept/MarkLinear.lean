import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs : Array Nat) : unique (Array Nat) := (Array.markLinear xs).push 1

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f #[3])
