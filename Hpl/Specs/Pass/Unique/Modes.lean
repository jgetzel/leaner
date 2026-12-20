module

public import Hpl.Pass.Unique.Modes
public import Hpl.Spec.Place

@[expose] public section

namespace Hpl.Unique

open Std

def ModesSpec : Prop :=
  (∀ (c : ModeCx) (d : Decl), (initDecl c d).name = d.name ∧ (initDecl c d).params = d.params ∧ (initDecl c d).body = d.body ∧ (initDecl c d).noAlloc = false) ∧
  (∀ (c : ModeCx) (d : Decl) (x : Var) (m : Mode), (x, m) ∈ (initDecl c d).pmodes → ∃ t, (x, t) ∈ d.params) ∧
  (∀ (c : ModeCx) (d : Decl) (p : Decl.Param) (m : Mode), paramMode c d p = some m →
    (p.tl.lay.isObj = true → p.tl.copies = true) ∧
    (∀ i ∈ m.fields, (c.components.get p.tl).copiesAt i = true) ∧
    (∀ i, m.comps[i]? = some true → (c.components.get p.tl).copiesAt i = true))

end Hpl.Unique

namespace Hpl.Goals.Places
open Hpl Hpl.Place Hpl.Interp Hpl.Interp.Heap

def ModesSpecUniqueSpec : Prop :=
  ∀ (G : Types) (P : Program) (cfg : Cfg) (m m' : Lean.Name → Var → Place → Level),
      ModesSpec G P cfg m → ModesSpec G P cfg m' → m = m'

def ExclusiveOwnsSpec : Prop :=
  ∀ (G : Types) (P : Program) (cfg : Cfg) (f : Lean.Name) (q : Var) (w : Walk), cfg.fixed f = false →
      Dem G P cfg (.var f q) w .exclusive → Owns G P cfg f q

def HeldOwnsSpec : Prop :=
  ∀ (G : Types) (P : Program) (cfg : Cfg) (f : Lean.Name) (i : Nat) (q : Var), Param P f i q →
      (∀ K e, ¬ Lets P f K q e) → (∀ y, ¬ Jumps P f q y) → Held G P cfg f q → Owns G P cfg f q

end Hpl.Goals.Places
