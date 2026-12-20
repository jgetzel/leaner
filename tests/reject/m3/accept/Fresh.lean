import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (n : Nat) : unique (Array Nat) × unique (Array Nat) := (Array.replicate n 1, (Array.mkEmpty n).push n)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f 3)
