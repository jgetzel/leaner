import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[extern "g_lean", c_ffi g] opaque g (xs : @& Array Float) : Array Float
@[expect fail "must be an owned \\(not @&\\) parameter of that type"]
def f (xs : Array Float) : Array Float := g xs
