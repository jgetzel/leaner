import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def g (xs : unique (Array Nat)) (ys : unique (Array Nat)) : Nat := (xs.push 1).size + (ys.push 2).size
@[noinline, expect decl, refuse "unique.aliased-arg" "f@4" at "6:25" other "*"]
def f (n : Nat) : Nat := g (Array.replicate 64 n) (Array.replicate 64 n)
