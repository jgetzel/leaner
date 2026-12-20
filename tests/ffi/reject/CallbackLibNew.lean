import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb "void(void* out, unsigned int frames)"] def g (o : UInt32) (out : Array Float32) : UInt32 × Array Float32 := (o, out)
@[extern "cb_new_lean", c_ffi cb_new] opaque mk (o : UInt32) (cap : UInt32) : IO Bool
@[expect fail "hpl defines `cb_new` for @\\[c_callback cb\\] as `uint8_t cb_new\\(uint32_t, size_t\\)`"]
def f (x : UInt32) : IO Bool := mk x 8
