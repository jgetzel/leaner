import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (n : Nat) : unique (Array Nat) :=
  let xs := Array.replicate n 0
  copy xs

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  record "unique" "note" "*note[unique.copy-unneeded]*"]
def main : IO Unit := IO.println (f 3)
