import Leaner.Annot.Expect
import Leaner.Annot
def K : Array Nat := #[1, 2, 3]
@[noinline, expect decl] def f (n : Nat) : unique (Array Nat) := (copy K).push n

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f 4)
