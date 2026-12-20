import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def g (xs : unique (Array Nat)) (ys : Array Nat) : unique (Array Nat) := xs.push ys.size
@[noinline, expect decl, refuse "unique.aliased-arg" "f@1" at "6:56" other "*"]
def f (xs : unique (Array Nat)) : unique (Array Nat) := g xs xs
