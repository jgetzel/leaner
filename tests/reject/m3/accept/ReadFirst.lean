import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs : unique (Array Nat)) : unique (Array Nat) :=
  let n := xs.size
  let m := xs[0]!
  xs.push (n + m)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f #[5])
