import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb, expect fail "is not the result: only the in-place buffer can be an array"]
def f (xs : Array Float32) (ys : Array Float32) : Array Float32 := ys.set! 0 (xs[0]!)
