module

public section

universe u

inductive Rose (α : Type u) where
  | node : α → List (Rose α) → Rose α

mutual
inductive Rose.Emb {α : Type u} (r : α → α → Prop) : Rose α → Rose α → Prop
  | dive {a : Rose α} {x : α} {cs : List (Rose α)} {c : Rose α} : c ∈ cs → Rose.Emb r a c → Rose.Emb r a (.node x cs)
  | node {x y : α} {as bs : List (Rose α)} : r x y → Rose.EmbL r as bs → Rose.Emb r (.node x as) (.node y bs)
inductive Rose.EmbL {α : Type u} (r : α → α → Prop) : List (Rose α) → List (Rose α) → Prop
  | nil {bs : List (Rose α)} : Rose.EmbL r [] bs
  | skip {as : List (Rose α)} {b : Rose α} {bs : List (Rose α)} : Rose.EmbL r as bs → Rose.EmbL r as (b :: bs)
  | cons {a b : Rose α} {as bs : List (Rose α)} : Rose.Emb r a b → Rose.EmbL r as bs → Rose.EmbL r (a :: as) (b :: bs)
end

def Rose.Kruskal : Prop := ∀ (k : Nat) (f : Nat → Rose (Fin k)), ∃ i j, i < j ∧ Rose.Emb (· = ·) (f i) (f j)
