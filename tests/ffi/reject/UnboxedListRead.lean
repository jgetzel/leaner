import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[expect decl, flags "-Z" "disable=cellstruct", refuse "unboxed.convert" "f:x_5" at "7" says "*`Ent` is @[unboxed]: unbox Ent (x_3, a field of x_0)*"]
def f (l : List Ent) : Float32 := match l with | e :: _ => e.x | [] => 0
