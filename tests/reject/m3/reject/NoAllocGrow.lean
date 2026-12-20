import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.grow" "f@1" at "5:66" other "*"]
def f (xs : unique FloatArray) (v : Float) : unique FloatArray := xs.push v
