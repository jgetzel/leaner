import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[extern "g_lean", c_ffi g] opaque g (x : Leaner.UnsafePtr UInt32) : UInt32
@[expect fail "UnsafePtr is an array's element pointer without the length"]
def f (x : UInt32) : UInt32 := g x
