import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl,
  explain "closure" "x_*" "?" "flat" "sig=* args=1" × 1,
  refuse "no_alloc.box" "f#0" at "8:51" other "f@0" says "*(box f64 allocates)",
  refuse "no_alloc.call" "f#1" at "4|8:49" other "f@0" says "*(apply args=1)"]
def f (k : Float → Float) (v : Float) : Float := k (v * 2.0)
