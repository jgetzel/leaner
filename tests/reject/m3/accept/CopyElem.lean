import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def g (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 1
@[noinline, expect decl] def f (xss : @& Array (Array Nat)) : unique (Array Nat) := g (copy xss[0]!)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f #[#[5]])
