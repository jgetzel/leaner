import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def keep (xs : Array Nat) : Array Nat := xs.push 0
@[noinline, expect decl] def f (xs : unique (Array Nat)) : Array Nat := keep (xs.push 1)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f #[])
