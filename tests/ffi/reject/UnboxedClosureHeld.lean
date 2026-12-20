import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[expect decl, refuse "unboxed.convert" "f._hpl:x_4" at "7" says "*`Ent` is @[unboxed]: box Ent for a value the closure of `*", refuse "unboxed.convert" "f._lam_0._hpl_f1:x_5" at "7"]
def f (e : Ent) : List (Nat → Float32) := [fun i => e.x + i.toFloat32]
