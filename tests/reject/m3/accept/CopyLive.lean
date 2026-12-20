import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def g (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 9
@[noinline, expect decl] def f (xs : unique (Array Nat)) : unique (Array Nat) × Nat :=
  let n := (g (copy xs)).size
  (xs.push n, n)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f #[1, 2])
