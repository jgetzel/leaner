import Leaner.Annot
import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb, expect fail "an element is a C scalar or a @\\[c_layout\\] structure"]
def f (xs : Leaner.Ring 8 Nat) : UInt32 := xs.size.toUInt32
