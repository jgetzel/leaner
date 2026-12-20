import Leaner.Annot
import Leaner.Annot.Expect
structure W where
  es : Array UInt64
  n : UInt64
@[noinline, expect decl, refuse "annot.value-type" "step@0" at "6", refuse "annot.value-type" "step@0" at "6"]
def step (w : unique W) : unique W := { w with es := w.es.push w.n }
