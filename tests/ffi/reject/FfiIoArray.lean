import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[extern "g_lean", c_ffi g, expect fail "would put the in-place array in a result object in Lean's layout \\(an O\\(n\\) conversion\\); declare it `BaseIO"]
opaque g (xs : Array Float) : IO (Array Float)
def f (xs : Array Float) : IO (Array Float) := g xs
