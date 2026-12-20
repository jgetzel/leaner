import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
structure Pt where
  x : Float
  y : Float
inductive Path where
  | stop
  | step (p : Pt) (rest : Path)
@[unboxed] structure Bag where
  items : Path
  n : UInt32
@[expect decl, refuse "unboxed.type" "f:x_0" at "16" says "*`Bag` is @[unboxed], but hpl has no by-value form for it*"]
def f (b : Bag) : Bag := { b with n := b.n + 1 }
