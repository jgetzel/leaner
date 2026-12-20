module

public import Hpl.Back.EmitC.ArrOp
public import Hpl.Back.EmitC.Names
public import Hpl.Pass.Report

public section

namespace Hpl.Goals
open Lean Hpl EmitC ArrOp

def ArrRes (env : Env) : AOp → C.Ty
  | .get! | .get | .uget | .ugetBor | .getBor | .getBor! => cTyC env.e
  | .size => .obj
  | .usize => .size
  | .small _ => .bool
  | .set! | .set | .uset | .push | .pop | .swap | .swapIfInBounds | .replicate | .mkEmpty | .append | .reverse | .shrink | .extract =>
    match env.place with
    | .fixed _ => .named (tyName env.t)
    | .ptr | .contig | .planar | .strided _ => .obj

def ArrOpSpec : Prop :=
  (∀ (lay : Gear.Layout.Data) (t : Ty) (env : Env) (o : AOp) (args : List C.Expr), Env.of? lay t = some env → env.place.supports o →
    (∃ r, emit env (.aop o false) args = .ok r) ∧
    ((env.place matches .fixed _) = false → Report.aopUnchecked o env.e → ∃ r, emit env (.aop o true) args = .ok r)) ∧
  (∀ (env : Env) (o : Op) (f : C.Top), row env o = some f → o ∈ order env.place ∧ f.syms = [env.sym o] ∧ f ∈ defs env) ∧
  (∀ (env : Env) (o : Op) (args : List C.Expr) (sym : String) (as : List C.Expr), emit env o args = .ok (.call (.c (.var sym)) as) →
    sym = env.sym o ∧ as = args ∧ ∃ f ∈ defs env, f.syms = [sym]) ∧
  (∀ (lay : Gear.Layout.Data) (t : Ty) (env : Env) (o : AOp) (u : Bool) (f : C.Fn), Env.of? lay t = some env → row env (.aop o u) = some (.item (.fn f)) → f.ret = ArrRes env o) ∧
  (∀ (lay : Gear.Layout.Data) (t : Ty) (env : Env), Env.of? lay t = some env → (t.arrPlace?.map (·.1)) = some env.place)

end Hpl.Goals
