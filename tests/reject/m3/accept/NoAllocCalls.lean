import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
@[noinline, no_alloc, expect decl] def g (xs : unique FloatArray) (v : Float) : unique FloatArray := xs.set! 0 v
@[noinline, no_alloc, expect decl] def f (xs : unique FloatArray) (v : Float) : unique FloatArray := g (g xs v) (v * 2.0)

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f (copy ⟨#[1.0]⟩) 3.0).data
