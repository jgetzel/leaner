module

@[expose] public section

namespace HplRt.Array

def revLoop (p : Array α) (i j : Nat) (hj : j < p.size) : Array α :=
  if h : i < j then revLoop (p.swap i j (by omega) hj) (i + 1) (j - 1) (by simp; omega)
  else p
termination_by j - i

def revPrefix (p : Array α) (k : Nat) : Array α :=
  if h : 0 < min k p.size then revLoop p 0 (min k p.size - 1) (by omega) else p

def ofList (l : List α) : Array α := l.foldl Array.push (Array.emptyWithCapacity l.length)

def toList (a : Array α) : List α := a.foldr List.cons []

def replicateLoop (v : α) (n i : Nat) (a : Array α) : Array α :=
  if i < n then replicateLoop v n (i + 1) (a.push v) else a
termination_by n - i

def replicate (n : Nat) (v : α) : Array α := replicateLoop v n 0 (Array.emptyWithCapacity n)

def ArraySpec : Prop :=
  (∀ (α : Type) (l : List α), ofList l = Array.mk l) ∧
  (∀ (α : Type) (a : Array α), toList a = a.toList) ∧
  (∀ (α : Type) (n : Nat) (v : α), replicate n v = Array.replicate n v)

end HplRt.Array
