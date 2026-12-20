module

public import Gear.Graph
public import Std.Data.HashMap.Lemmas
public import Std.Data.HashSet.Lemmas

@[expose] public section

namespace Gear.Graph

open Std (HashMap HashSet)

variable {α β : Type} [BEq α] [Hashable α]

inductive Reaches (g : Graph α) (stop : α → Bool) (roots : List α) : α → Prop
  | root {x : α} : x ∈ roots → stop x = false → Reaches g stop roots x
  | step {x y : α} {ss : List α} : Reaches g stop roots x → g[x]? = some ss → y ∈ ss → stop y = false → Reaches g stop roots y

inductive Path (g : Graph α) : α → α → Prop
  | refl {x : α} : x ∈ g → Path g x x
  | step {x y z : α} {ss : List α} : g[x]? = some ss → y ∈ ss → y ∈ g → Path g y z → Path g x z

def GraphSpec : Prop :=
  (∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (g : Graph α) (roots : List α) (stop : α → Bool) (x : α),
    x ∈ reach g roots stop ↔ Reaches g stop roots x) ∧
  (∀ {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] (g : Graph α) (roots : List (α × β)) (stop : α → Bool),
    (visit g roots stop).2.toList.Nodup ∧
    (∀ x, x ∈ (visit g roots stop).2 ↔ x ∈ (visit g roots stop).1) ∧
    (∀ x b, (visit g roots stop).1[x]? = some b → ∃ r, (r, b) ∈ roots ∧ Reaches g stop [r] x)) ∧
  (∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (g : Graph α) (nodes : List α),
    (sccs g nodes).toList.flatten.Nodup ∧
    (∀ c ∈ (sccs g nodes).toList, c ≠ []) ∧
    (∀ x, x ∈ (sccs g nodes).toList.flatten ↔ x ∈ g) ∧
    (∀ c ∈ (sccs g nodes).toList, ∀ x ∈ c, ∀ y, (y ∈ c ↔ Path g x y ∧ Path g y x)) ∧
    (∀ i j (hi : i < (sccs g nodes).size) (hj : j < (sccs g nodes).size), i < j →
      ∀ x ∈ (sccs g nodes)[i], ∀ y ∈ (sccs g nodes)[j], ¬ Path g x y))

def TopoSpec : Prop :=
  ∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (g : Graph α) (roots : List α) (out : Array α),
    topo? g roots = some out → out.toList.Nodup ∧ (∀ r ∈ roots, r ∈ out) ∧
      ∀ i j (hi : i < out.size) (hj : j < out.size), out[j] ∈ g.getD out[i] [] → j < i

def CondenseSpec : Prop :=
  ∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (g : Graph α) (nodes : List α),
    (condense g nodes).map (·.1) = (sccs g nodes).reverse ∧
    ∀ i j (hi : i < (condense g nodes).size) (hj : j < (condense g nodes).size),
      (j ∈ (condense g nodes)[i].2 ↔ j ≠ i ∧ ∃ x ∈ (condense g nodes)[j].1, ∃ y ∈ (condense g nodes)[i].1, y ∈ g.getD x [])

end Gear.Graph
