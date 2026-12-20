import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def g (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 1
@[noinline, expect decl, refuse "unique.used-after-consume" "f@1" at "7:12" other "*"]
def f (xs : unique (Array Nat)) : Nat :=
  let ys := g xs
  ys.size + xs.size
