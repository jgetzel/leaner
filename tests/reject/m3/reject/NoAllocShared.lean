import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.copy" "f#0" at "5:52" other "*"]
def f (xs : FloatArray) (v : Float) : FloatArray := xs.set! 0 v
