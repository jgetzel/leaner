import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb "void(void* buf, unsigned int frames)", expect fail "no parameter of `void\\(void\\* buf, unsigned int frames\\)` is named `out`"]
def f (o : UInt32) (out : Array Float32) : UInt32 × Array Float32 := (o, out)
