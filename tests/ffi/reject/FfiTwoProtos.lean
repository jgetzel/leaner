import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[extern "g_lean", c_ffi g] opaque g (x : Leaner.CRef UInt32) : UInt32
@[extern "g2_lean", c_ffi g] opaque g2 (x : UInt32) : UInt32
@[expect fail "`g` and `g2` give the C function `g` two prototypes"]
def f (x : UInt32) : UInt32 := g x + g2 x
