import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
@[noinline, no_alloc, expect decl] partial def f (xs : unique FloatArray) (i : Nat) (v : Float) : unique FloatArray :=
  if i < xs.size then f (xs.set! i v) (i + 1) (v + 1.0) else xs

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f (copy ⟨#[0.0, 0.0, 0.0]⟩) 0 1.0).data
