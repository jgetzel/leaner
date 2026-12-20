import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.bignum" "f._hpl_slow@1" at "5:74" other "*"]
def f (xs : unique FloatArray) (i j : Nat) : unique FloatArray := xs.set! (i * j) 1.0
