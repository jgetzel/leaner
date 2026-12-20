module

public import Hpl.Driver.Goals
public import Hpl.Pass.Lower
public import Hpl.Front.Layout.Heads

@[expose] public section

namespace Hpl.Lower
open Hpl.Goals Hpl.Pipeline

def StageLowerSpec : Prop :=
  StageRefines Passes.lower

def SafeLowerSpec : Prop :=
  StageSafe Passes.lower

def LowerSpec : Prop :=
  ∀ tgt pol elide (p q : Program), Lower.program tgt pol elide p = .ok q →
    Layout.wtProgram q = true ∧ Lower.inKey tgt pol q = true ∧ ∀ d ∈ q.decls, d.wants.isEmpty = true

def LayoutHeadsSpec : Prop :=
  ∀ pol (p q : Program) ctx ref w w', Layout.heads pol p ctx ref w = .ok q w' →
    ∃ hs : List TypeHead, q = { p with heads := hs } ∧ (hs.map (·.name)).Nodup ∧
      (∀ k ∈ Layout.programKeys p, ∀ h ∈ k.heads, ∃ r ∈ hs, r.name = h) ∧
      (∀ h ∈ Layout.madeHeads, ∃ r ∈ hs, r.name = h) ∧
      ∀ r ∈ hs, (∀ i ∈ r.ind, ∀ c ∈ i.ctors, ∃ k ∈ r.ctors, k.name = c) ∧ ∀ k ∈ r.ctors, ∀ h ∈ k.heads, ∃ r' ∈ hs, r'.name = h

def LayoutTotalSpec : Prop :=
  ∀ (cx : Layout.Ctx) (hs : List TypeHead) (m : Layout.Memo) (k : Ty.Lean) (e : Lean.Expr) (q : Import.Layout.Query),
    cx.decls = .ofHeads hs →
    (∀ r ∈ hs, (∀ i ∈ r.ind, ∀ c ∈ i.ctors, ∃ k ∈ r.ctors, k.name = c) ∧ ∀ c ∈ r.ctors, ∀ h ∈ c.heads, ∃ r' ∈ hs, r'.name = h) →
    (∀ h ∈ k.heads, (∃ r ∈ hs, r.name = h) ∨ h = Ty.productHead) → k.expr? = some e →
    (Layout.layoutOf cx m e).1 ≠ .error (.need q)

end Hpl.Lower
