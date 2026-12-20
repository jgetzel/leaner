import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def g (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 1
@[noinline, expect decl, refuse "unique.shared.param" "f@1" at "6:47" other "*"]
def f (xs : Array Nat) : unique (Array Nat) := g xs
