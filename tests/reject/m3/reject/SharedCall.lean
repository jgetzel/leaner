import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def g (n : Nat) : Array Nat := Array.replicate n 0
@[noinline, expect decl, refuse "unique.shared.call" "f@2" at "6:40" other "*"]
def f (n : Nat) : unique (Array Nat) := g n
