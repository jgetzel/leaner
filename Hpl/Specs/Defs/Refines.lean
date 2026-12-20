module

public import Hpl.Sem.Interp.Plain
public import Hpl.Front.IRUtil
public import Hpl.Spec.Interp
public import Hpl.Spec.Wf

@[expose] public section

namespace Hpl.Interp
def num : Val → Option Nat
  | .box k => if k < 2 ^ 63 then some k else none
  | .int k => some k.toNat
  | _ => none
def RawOk (p : RawPrim) : Prop :=
  ∀ counted (call call' : Lean.Name → List Val → M Val), (∀ f xs, Le (call f xs) (call' f xs)) →
    ∀ args, Le (p counted call args) (p counted call' args)
structure Ctx.Mono (cx : Ctx) : Prop where
  prims : ∀ (s : Lean.Name) p, cx.prims[s]? = some p → PrimOk p
  raw : ∀ (s : Lean.Name) p, cx.raw[s]? = some p → RawOk p
end Hpl.Interp
namespace Hpl.Pass
open Hpl.Interp
def WS (p : Program) : Prop :=
  ∀ d ∈ p.decls, Scoped (d.params.map (·.1)) [] d.body ∧ (d.params.map (·.1) ++ (Code.binders d.body).map (·.1)).Nodup
def Unknown (cx : Ctx) (f : Lean.Name) : Prop :=
  cx.aux[f]? = none ∧ cx.exts[f]? = none ∧ cx.prims[f]? = none
end Hpl.Pass
