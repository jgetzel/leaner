import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.bignum" "f._hpl_slow@2" at "5:85" other "*", refuse "no_alloc.bignum" "f._hpl_slow@4" at "5:84" other "*"]
def f (xs : unique FloatArray) (n : Nat) (v : Float) : unique FloatArray := xs.set! (n * 2 + 1) v
def main : IO Unit := IO.println (f (copy ⟨#[1.0, 2.0, 3.0]⟩) 1 5.0).data
