import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[extern "g_lean", c_ffi g] opaque g (xs : Array Float) : Array Float
@[expect fail "drop -Z no-unbox", flags "-Z" "no-unbox"]
def f (xs : Array Float) : Array Float := g xs
