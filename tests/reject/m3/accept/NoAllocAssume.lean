import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
@[noinline, no_alloc, expect decl] def f (xs : unique FloatArray) (n : Nat) (v : Float) : unique FloatArray := xs.set! (assume_no_alloc (n * 2 + 1)) v

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f (copy ⟨#[1.0, 2.0, 3.0]⟩) 1 5.0).data
