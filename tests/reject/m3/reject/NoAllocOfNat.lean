import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.bignum" "f@1" at "5:29" other "*"]
def f (n : Nat) : Float32 := Float32.ofNat n
