import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "annot.abi-borrowed" "f@0" at "3"]
def f (xs : unique (Array Nat)) : Nat := xs.size + 1
