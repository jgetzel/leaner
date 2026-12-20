import Leaner.Annot
import Leaner.Annot.NoAlloc
import LeanerPar
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, flags "--runtime" "lean", refuse "no_alloc.alloc" "f#0" at "5" other "f@0"]
def f (a : unique FloatArray) (k : Float) : FloatArray := a.parMap (· * k)
