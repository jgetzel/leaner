import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "annot.nested" "f@0" at "3"]
def f (xs : Array (unique (Array Nat))) : Nat := xs.size
