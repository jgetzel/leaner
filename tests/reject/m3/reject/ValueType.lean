import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "annot.value-type" "f@0" at "3"]
def f (x : unique UInt64) : UInt64 := x + 1
