import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[c_ffi g] opaque g (x : UInt32) : UInt32
@[expect fail "needs @\\[extern \"GLUE\"\\] too"]
def f (x : UInt32) : UInt32 := g x + 1
