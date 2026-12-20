import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb "void(void* out, unsigned int frames)", expect fail "its one buffer and ports, nothing else"]
def f (o : UInt32) (g : Float32) (out : Array Float32) : UInt32 × Array Float32 := (o, out.set! 0 g)
