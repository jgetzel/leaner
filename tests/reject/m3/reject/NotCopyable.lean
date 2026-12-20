import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "annot.not-copyable" "f@0" at "3"]
def f (g : unique (Nat → Nat)) (k : Nat) : Nat := g k
