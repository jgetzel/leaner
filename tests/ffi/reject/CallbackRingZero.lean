import Leaner.Annot
import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb, expect fail "the capacity must be 1 to 65536, not 0"]
def f (xs : Leaner.Ring 0 UInt32) : UInt32 := xs.size.toUInt32
