import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def g (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 1
@[noinline, expect decl, refuse "unique.used-after-consume" "f@13" at "7:22" other "*"]
def f (xs : unique (Array Nat)) (b : Bool) : Nat :=
  let ys := if b then g xs else #[]
  ys.size + xs.size
