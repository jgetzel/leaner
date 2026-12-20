import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "unique.shared.alias" "f@3" at "4:77" other "*"]
def f (xs : unique (Array Nat)) : unique (Array Nat) × Option (Array Nat) := (xs, some xs)
