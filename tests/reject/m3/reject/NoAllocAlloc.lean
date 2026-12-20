import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.alloc" "f#0" at "5:46" other "*"]
def f (xs : List Nat) (n : Nat) : List Nat := n :: xs
