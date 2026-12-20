import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def both (xs : unique (Array Nat)) (n : Nat) : unique (Array Nat) × Nat := (xs.push n, n + 1)
@[noinline, expect decl] def use (xs : unique (Array Nat)) : unique (Array Nat) :=
  let p := both xs 3
  p.1.push p.2

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (use #[1])
