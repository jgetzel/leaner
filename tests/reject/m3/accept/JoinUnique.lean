import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs : unique (Array Nat)) (b : Bool) : unique (Array Nat) :=
  let ys := if b then xs.push 1 else xs.push 2
  ys.set! 0 7

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f (copy #[0]) true, f #[0] false)
