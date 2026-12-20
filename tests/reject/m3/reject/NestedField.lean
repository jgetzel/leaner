import Leaner.Annot
import Leaner.Annot.Expect
structure W where
  es : unique (Array UInt64)
  n : UInt64
@[noinline, expect decl, refuse "annot.nested" "step@0" at "6"]
def step (w : W) : UInt64 := w.n
