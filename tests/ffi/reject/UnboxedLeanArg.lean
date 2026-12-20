import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[extern "c_g"] opaque g (e : Ent) : UInt32
@[expect decl, fail "; fix: remove `@\\[unboxed\\]` from `Ent`; hint: ", refuse "unboxed.convert" "f._hpl:x_4" at "8" says "*`Ent` is @[unboxed]: box Ent for an argument of `g`*"]
def f (e : Ent) : UInt32 := g e + 1
