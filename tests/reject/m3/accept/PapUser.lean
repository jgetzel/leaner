import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def push2 (k : Nat) (xs : unique (Array Nat)) : unique (Array Nat) := xs.push k
@[noinline] def ap1 (f : Array Nat → Array Nat) (a : Array Nat) : Array Nat := f a
@[noinline, expect decl] def use (k : Nat) (a : Array Nat) : Array Nat := ap1 (push2 k) a

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (use 3 #[1])
