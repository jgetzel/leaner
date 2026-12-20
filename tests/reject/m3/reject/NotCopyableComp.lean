import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "annot.not-copyable" "f@0" at "3"]
def f (p : unique (Nat → Nat) × Array Nat) (k : Nat) : Nat := p.1 k + p.2.size
