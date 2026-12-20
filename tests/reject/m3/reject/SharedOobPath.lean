import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "unique.shared.oob-path" "f@4" at "4:57" other "*"]
def f (xs : Array Nat) (i : Nat) : unique (Array Nat) := xs.set! i 0
