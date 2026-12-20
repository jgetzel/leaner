import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def total (xs : @& Array Nat) : Nat := xs.foldl (· + ·) 0
@[noinline, expect decl] def f (xs : unique (Array Nat)) : unique (Array Nat) :=
  let s := total xs
  xs.push s

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f #[1, 2, 3])
