module

public import Hpl.Sem.Interp

public section

namespace Hpl.Interp

def Obj.refs (o : Obj) : List Nat := o.children.flatMap Val.refs

def Cell.out (c : Cell) : List Nat := if c.freed then [] else c.obj.refs

end Hpl.Interp

namespace Hpl.Interp.Heap

def edges (h : Array Cell) : List Nat := h.toList.flatMap Cell.out

def Live (h : Array Cell) (a : Nat) : Prop := ∃ c, h[a]? = some c ∧ c.freed = false

structure CountRel where
  P : Nat → Nat → Prop
  one : P 1 1
  add : ∀ n r k, P n r → P (n + k) (r + k)
  sub : ∀ n r, P n r → 0 < n → 1 < r → P (n - 1) (r - 1)
  last : ∀ n r, P n r → 0 < n → r ≤ 1 → n = 1

def Inv (P : CountRel) (h : Array Cell) (R : List Nat) : Prop :=
  (∀ a ∈ R ++ edges h, Live h a) ∧
  ∀ a c, h[a]? = some c → c.freed = false → c.persistent = false → P.P ((R ++ edges h).count a) c.rc

def atLeast : CountRel where
  P n r := n ≤ r
  one := Nat.le_refl 1
  add _ _ _ h := Nat.add_le_add_right h _
  sub _ _ h _ _ := Nat.sub_le_sub_right h 1
  last _ _ h h0 h1 := by omega

def exactly : CountRel where
  P n r := n = r ∧ 0 < r
  one := ⟨rfl, Nat.one_pos⟩
  add _ _ _ h := ⟨by rw [h.1], by have := h.2; omega⟩
  sub _ _ h _ h1 := ⟨by rw [h.1], by omega⟩
  last _ _ h _ h1 := by have := h.2; omega

def WF (h : Array Cell) (R : List Nat) : Prop := Inv atLeast h R

def Exact (h : Array Cell) (R : List Nat) : Prop := Inv exactly h R

def Refers (h : Array Cell) (b a : Nat) : Prop := ∃ c, h[b]? = some c ∧ c.freed = false ∧ a ∈ c.obj.refs

def Acyclic (h : Array Cell) : Prop := WellFounded (Refers h)

inductive Reach (h : Array Cell) (R : List Nat) : Nat → Prop
  | root {a : Nat} : a ∈ R → Reach h R a
  | pers {a : Nat} {c : Cell} : h[a]? = some c → c.freed = false → c.persistent = true → Reach h R a
  | step {b a : Nat} : Reach h R b → Refers h b a → Reach h R a

end Hpl.Interp.Heap
