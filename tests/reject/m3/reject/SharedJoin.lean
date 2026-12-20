import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "unique.shared.join" "f@5" at "6:2" other "*"]
def f (xs : unique (Array Nat)) (ys : Array Nat) (b : Bool) : unique (Array Nat) :=
  let zs := if b then xs else ys
  zs.push 1
