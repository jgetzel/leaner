import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.call" "f#0" at "4|5:70" other "*"]
def f (k : FloatArray → FloatArray) (xs : FloatArray) : FloatArray := k xs
