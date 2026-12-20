import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] partial def f (xs : unique (Array Nat)) (i : Nat) : unique (Array Nat) :=
  if i < xs.size then f (xs.set! i (xs[i]! + 1)) (i + 1) else xs

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f #[1, 2, 3] 0)
