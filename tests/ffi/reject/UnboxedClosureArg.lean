import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[expect decl, refuse "unboxed.convert" "f._hpl:x_11" at "7" says "*`Ent` is @[unboxed]: box Ent for an argument of a closure call*"]
def f (e : Ent) (g : Ent → Float32) : Float32 := g e + 1
