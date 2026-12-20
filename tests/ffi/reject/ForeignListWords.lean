import Leaner.Annot.Expect
structure Pt where
  x : Float
  y : Float
inductive Path where
  | stop
  | step (p : Pt) (rest : Path)
@[extern "c_llp"] opaque cllp (l : @& List (List Path)) : UInt64
@[expect decl, refuse "foreign.layout" "f:x_0" at "9" says "*the `List Path` inside the `List (List Path)` is in hpl's layout*"]
def f (l : List (List Path)) : UInt64 := cllp l + 1
