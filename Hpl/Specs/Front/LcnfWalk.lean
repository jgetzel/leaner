module

public import Hpl.Front.LcnfWalk

@[expose] public section

namespace Hpl.Lcnf

open Lean.Compiler.LCNF

inductive Sub : Code .pure → Code .pure → Prop
  | refl {c : Code .pure} : Sub c c
  | «let» {c : Code .pure} {d : LetDecl .pure} {k : Code .pure} : Sub c (.let d k) → Sub c k
  | funBody {c : Code .pure} {d : FunDecl .pure} {k : Code .pure} {h : Purity.pure = .pure} : Sub c (.fun d k h) → Sub c d.value
  | funK {c : Code .pure} {d : FunDecl .pure} {k : Code .pure} {h : Purity.pure = .pure} : Sub c (.fun d k h) → Sub c k
  | jpBody {c : Code .pure} {d : FunDecl .pure} {k : Code .pure} : Sub c (.jp d k) → Sub c d.value
  | jpK {c : Code .pure} {d : FunDecl .pure} {k : Code .pure} : Sub c (.jp d k) → Sub c k
  | alt {c : Code .pure} {cs : Cases .pure} {a : Alt .pure} : Sub c (.cases cs) → a ∈ cs.alts → Sub c a.getCode

def LcnfWalkSpec : Prop :=
  (∀ (p : Code .pure → Bool) (c : Code .pure), any p c = true ↔ ∃ c', Sub c c' ∧ p c' = true) ∧
  (∀ (c : Code .pure), rewrite (fun _ fc => fc.embed) c = c) ∧
  (∀ (g : LetDecl .pure → Code .pure → Code .pure) (c : Code .pure),
    (∀ d k, g d k = .let d k) → mapLets g c = c)

end Hpl.Lcnf
