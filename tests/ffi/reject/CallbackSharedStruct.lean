import Leaner.Annot
import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[c_layout] structure P where
  x : Float32
  y : Float32
@[noinline, c_callback cb, expect fail "a structure is not one atomic value"]
def f (p : shared P) : Float32 := p.x + p.y
