import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] partial def fill (xs : unique (Array Nat)) (i n : Nat) : unique (Array Nat) :=
  if i < n then fill (xs.set! i (i * i)) (i + 1) n else xs

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (fill (Array.replicate 10 0) 0 10)
