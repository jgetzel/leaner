module

public import Hpl.Front.IR.Ty

public section

namespace Hpl

def AOp.argTys (e : Ty) (op : AOp) (a : Ty := .arr e) : List Ty :=
  match op with
  | .size | .usize | .pop | .small _ | .reverse => [a]
  | .get! | .getBor! => [if (a matches .struct ..) || e.strided || e.isScalar || e.keptInSlot then e else .obj, a, .obj]
  | .get | .getBor | .shrink => [a, .obj]
  | .uget | .ugetBor => [a, .usize]
  | .set! | .set => [a, .obj, e]
  | .uset => [a, .usize, e]
  | .push => [a, e]
  | .swap | .swapIfInBounds | .extract => [a, .obj, .obj]
  | .replicate => [.obj, e]
  | .mkEmpty => [.obj]
  | .append => [a, a]

def AOp.resAt (e a : Ty) : AOp → Ty
  | .size => .obj
  | .usize => .usize
  | .get! | .get | .uget | .getBor! | .getBor | .ugetBor => e
  | .small _ => .bool
  | .set! | .set | .uset | .push | .pop | .swap | .swapIfInBounds | .replicate | .mkEmpty | .append | .reverse | .shrink | .extract => a

end Hpl
