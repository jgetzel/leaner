import Leaner.Annot
import Leaner.Annot.Expect
@[expect decl, refuse "annot.needs-noinline" "f@0" at "3"]
def f (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 1
