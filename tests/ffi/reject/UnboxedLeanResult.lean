import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[extern "c_mk"] opaque mk (x : Float32) : Ent
@[expect decl, refuse "unboxed.convert" "f:x_2" at "8" says "*`Ent` is @[unboxed]: unbox Ent (x_1, the result of `mk`)*"]
def f (x : Float32) : Float32 := (mk x).x
