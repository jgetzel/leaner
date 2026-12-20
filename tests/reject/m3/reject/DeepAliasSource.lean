import Leaner.Annot
import Leaner.Annot.Expect
inductive Mx where
  | e
  | a (x : UInt64) (t : Mx)
  | b (t : Mx) (y : UInt64)
  | c (t : Mx) (u : Mx)
def Mx.sh : Mx → String
  | .e => "e"
  | .a x t => s!"a{x}({t.sh})"
  | .b t y => s!"b({t.sh}){y}"
  | .c t u => s!"c({t.sh},{u.sh})"
@[noinline, expect decl]
def uIncMx (m : unique Mx) (k : UInt64) : unique Mx :=
  match m with
  | .e => .e
  | .a x t => .a (x + k) (uIncMx t k)
  | .b t y => .b (uIncMx t k) (y + k)
  | .c t u => .c (uIncMx t k) (uIncMx u k)

@[noinline, expect decl, refuse "unique.shared.alias" "f@2" at "25:18" other "*"]
def f (x : unique Mx) (k : UInt64) : String :=
  let v1 : Mx := match x with | .c (.b t _) _ => t | .b (.c _ u) _ => u | .a _ (.c _ t) => t | _ => .e
  let v1d : Mx := match v1 with | .a _ t => t | .b t _ => t | .c t _ => t | _ => .e
  let v1u : Mx := uIncMx x k
  s!"{v1.sh} {v1d.sh} {v1u.sh}"
