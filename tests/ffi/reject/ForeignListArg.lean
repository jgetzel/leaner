import Leaner.Annot.Expect
structure Pt where
  x : Float
  y : Float
inductive Path where
  | stop
  | step (p : Pt) (rest : Path)
@[extern "c_sum"] opaque csum (l : @& List Path) : UInt64
@[expect decl, refuse "foreign.layout" "f:x_0" at "9" says "*the `Path` inside the `List Path` is in hpl's layout*"]
def f (l : List Path) : UInt64 := csum l + 1
