module

public import Hpl.Specs.Defs.Refines
public import Hpl.Spec.Oracle

@[expose] public section

open Hpl Hpl.Interp Hpl.Oracle

namespace Hpl.Interp

def Sim (m m' : M α) : Prop :=
  ∀ st v st' j, m.run st = .ok (v, st') → ∃ k, j ≤ k ∧ m'.run (st.up j) = .ok (v, st'.up k)

end Hpl.Interp

namespace Hpl.Imply

def PrimSim (p : Prim) : Prop :=
  ∀ ap ap' : Val → List Val → M Val, (∀ f xs, Sim (ap f xs) (ap' f xs)) → ∀ args, Sim (p ap args) (p ap' args)

structure Hyp (cx : Ctx) : Prop where
  mono : Ctx.Mono cx
  facts : cx.facts = false
  prims : ∀ (s : Lean.Name) p, cx.prims[s]? = some p → PrimSim p
  spec : ∀ b, ArithSpec { cx with counted := b }

end Hpl.Imply

namespace Hpl.Interp.Prims

structure PrimAssumed (cx : Ctx) : Prop where
  numBits : System.Platform.numBits = 64
  lean : ∀ (s : Lean.Name) (p : Prim), cx.prims[s]? = some p → handMap[s]? = none → PrimOk p ∧ Imply.PrimSim p
  spec : ∀ b, PrimSpec { cx with counted := b }

end Hpl.Interp.Prims
