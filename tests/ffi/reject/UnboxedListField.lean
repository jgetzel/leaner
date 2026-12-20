import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[expect decl, flags "-Z" "disable=cellstruct", refuse "unboxed.convert" "f._hpl:x_3" at "7" says "*`Ent` is @[unboxed]: box Ent for a field of a constructor in Lean's layout*"]
def f (e : Ent) : List Ent := [e]
