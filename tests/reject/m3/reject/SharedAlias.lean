import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def keep (xs : Array Nat) : Nat := (xs.push 0).size
@[noinline, expect decl, refuse "unique.shared.alias" "f@4" at "8:2" other "*"]
def f (xs : unique (Array Nat)) : unique (Array Nat) :=
  let n := keep xs
  xs.push n
