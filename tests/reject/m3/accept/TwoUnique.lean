import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs : unique (Array Nat)) (ys : unique (Array Nat)) : unique (Array Nat) × unique (Array Nat) :=
  (xs.push 1, ys.push 2)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f #[] #[0])
