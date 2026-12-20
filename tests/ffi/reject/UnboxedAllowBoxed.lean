import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[expect decl, flags "-Z" "allow-boxed" "-Z" "disable=cellstruct", herr "[A-Za-z]+\\.lean:[0-9]+: warning\\[unboxed\\.convert\\] f\\._hpl:x_[0-9]+: "]
def f (e : Ent) : List Ent := [e]
