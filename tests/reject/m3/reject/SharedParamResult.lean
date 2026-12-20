import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "unique.shared.param" "f@1" at "3|4:47" other "*"]
def f (xs : Array Nat) : unique (Array Nat) := xs
