import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[c_layout] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[expect decl, fail "; fix: remove `@\\[c_layout\\]` from `Ent`", flags "-Z" "disable=cellstruct", refuse "unboxed.convert" "f._hpl:x_3" at "7" says "*`Ent` is @[c_layout] (so @[unboxed]): box Ent for a field of a constructor in Lean's layout*"]
def f (e : Ent) : List Ent := [e]
