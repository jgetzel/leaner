import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[extern "g_lean", c_ffi g] opaque g (x : Leaner.COut UInt32) : Float
@[expect fail "must be the out-parameters' values, after C's own result if it has one: `UInt32` \\(C returns void\\) or `R × UInt32`"]
def f (x : UInt32) : Float := g x
