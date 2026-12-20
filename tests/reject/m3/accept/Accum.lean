import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def g (xs : unique (Array Nat)) (i : Nat) : unique (Array Nat) := xs.push (i * 2)
@[noinline, expect decl] partial def go (acc : unique (Array Nat)) (i n : Nat) : unique (Array Nat) :=
  if i < n then go (g acc i) (i + 1) n else acc

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (go #[] 0 4)
