import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl, refuse "annot.not-copyable" "f@0" at "3"]
def f (n : Nat) : Nat := let b := n + 2^70; copy b + b
