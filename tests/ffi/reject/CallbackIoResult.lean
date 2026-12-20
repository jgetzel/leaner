import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb, expect fail "is an `IO` action"]
def f (x : UInt32) : IO UInt32 := pure (x + 1)
