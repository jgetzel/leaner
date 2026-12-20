module

public import Hpl.Pass.Unique.Roots

@[expose] public section

namespace Hpl.Unique

open Std

def RootsSpec : Prop :=
  (∀ (p : Program) (root : Decl → Bool) (skip : HashMap Lean.Name Lean.Name) (stop : Lean.Name → Bool) (d : Decl),
    d ∈ p.decls → root d = true → skip.contains d.name = false → (nbRoots p root skip stop)[d.name]? = some d.name) ∧
  (∀ (p : Program) (root : Decl → Bool) (skip : HashMap Lean.Name Lean.Name) (stop : Lean.Name → Bool) (x r : Lean.Name),
    (nbRoots p root skip stop)[x]? = some r → skip.contains x = false ∧
      ((∃ d ∈ p.decls, root d = true ∧ d.name = x ∧ r = x) ∨
       ∃ (y : Lean.Name) (ss : List Lean.Name), (nbRoots p root skip stop)[y]? = some r ∧ (callGraph p stop)[y]? = some ss ∧ x ∈ ss)) ∧
  (∀ (p : Program) (stop : Lean.Name → Bool) (y x : Lean.Name) (ss : List Lean.Name), (callGraph p stop)[y]? = some ss → x ∈ ss → stop x = false) ∧
  (∀ (p : Program) (d : Decl), d ∈ p.decls → d.nonblocking = true → (checkedFns p).contains d.name = true)

end Hpl.Unique
