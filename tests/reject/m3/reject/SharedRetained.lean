import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "unique.shared.retained" "f@8" at "6:2" other "*"]
def f (xs : unique (Array Nat)) : unique (Array Nat) :=
  let n := (xs.extract 0 1).size
  xs.push n
