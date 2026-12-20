import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.copy" "f#0" at "5:59" other "*"]
def f (xs : FloatArray) (v : Float) : unique FloatArray := (copy xs).set! 0 v
