import Leaner.Annot
import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb, expect fail "the capacity must be a literal"]
def f (n : UInt32) (xs : Leaner.Ring n.toNat UInt32) : UInt32 := xs.size.toUInt32
