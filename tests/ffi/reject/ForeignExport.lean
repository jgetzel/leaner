import Leaner.Annot.Expect
structure Pt where
  x : Float
  y : Float
inductive Path where
  | stop
  | step (p : Pt) (rest : Path)
@[export foreign_total, expect decl, refuse "foreign.layout" "f:x_0" at "8" says "*parameter x_0 of `f`, which C calls*"]
def f (l : List Path) : UInt32 := l.length.toUInt32
