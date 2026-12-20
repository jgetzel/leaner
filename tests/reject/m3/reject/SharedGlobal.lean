import Leaner.Annot
import Leaner.Annot.Expect
def K : Array Nat := #[1, 2, 3]
@[noinline, expect decl, refuse "unique.shared.global" "f@4" at "5:40" other "*"]
def f (n : Nat) : unique (Array Nat) := K.push n
