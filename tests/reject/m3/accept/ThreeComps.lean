import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs ys : unique (Array Nat)) (n : Nat) : unique (Array Nat) × Nat × unique (Array Nat) :=
  (xs.push n, n, ys.push (n + 1))

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f (copy #[]) #[] 4)
