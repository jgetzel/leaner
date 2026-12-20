import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[extern "g_lean", c_ffi g] opaque g (xs : Leaner.CRef (Array Float)) : UInt32
@[expect fail "C gets a pointer to one C value"]
def f (xs : Array Float) : UInt32 := g xs
