module

public import Hpl.Pass.SlotPlan
public import Hpl.Front.IRUtil
public import Hpl.Spec.Place

@[expose] public section

namespace Hpl.Spec.SlotPlan
open Hpl

def SameLeaves (lay : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (a b : Ty) : Prop :=
  ∃ la lb, Slot.placedLeaves lay adts a = some la ∧ Slot.placedLeaves lay adts b = some lb ∧ la.map (fun l => (l.1, l.2.1)) = lb.map (fun l => (l.1, l.2.1))

def SlotPlanSpec : Prop := ∀ (lay : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (d : Decl) (x : Var) (locals : List (Var × Ty)) (io : Lean.Name → Option (Nat × Ty)) (pl : Decl.SlotPlan),
  Slot.plan lay adts d x locals io = some pl →
    pl.x = x ∧ (Place.lays d.params).lookup x = some pl.ty ∧
    (∀ l, l ∈ Slot.leaves pl.ty → ¬ (l.1 matches .sum _)) ∧
    (∀ g i t, (g, i, t) ∈ pl.io → io g = some (i, t) ∧ SameLeaves lay adts t pl.ty) ∧
    (∀ y k, (y, k) ∈ pl.bind → (∀ u, (y, u) ∉ d.params) ∧ (∀ K K' t ct n src mv k', ¬ Place.Occ K d.body K' (.let y t ct (.reset n src mv) k')) ∧
      locals.lookup y = (Slot.leaves pl.ty)[k]?.map (·.1)) ∧
    (∃ K K' r t ct g xs k, Place.Occ K d.body K' (.let r t ct (.call g xs) k) ∧ (pl.pass g (xs.map (·.var))).isSome ∧
      ¬ (g = d.name ∧ ∃ r', k = .ret r')) ∧
    Slot.holds d pl = true

end Hpl.Spec.SlotPlan
