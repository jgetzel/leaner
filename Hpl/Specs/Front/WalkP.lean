module

public import Hpl.Front.WalkP
public import Hpl.Front.LcnfWalk

@[expose] public section

namespace Hpl

open Lean.Compiler.LCNF in
def WalkPSpec : Prop :=
  (∀ {ρ γ : Type} (s : ρ → Code → Code.F (Code × (ρ → γ)) → γ) (r : ρ) (c : Code),
    Code.walkP s r c = s r c (c.out.map fun a => (a, (Code.walkP s · a)))) ∧
  (∀ {ρ γ : Type} (s : ρ → Code → Code.F (ρ → γ) → γ) (r : ρ) (c : Code),
    Code.walk s r c = Code.walkP (fun r c fc => s r c (fc.map Prod.snd)) r c) ∧
  (∀ {ρ γ : Type} (s : ρ → Lean.Compiler.LCNF.Code .pure → Lcnf.F (Lean.Compiler.LCNF.Code .pure × (ρ → γ)) → γ) (r : ρ),
    (∀ d k, Lcnf.walkP s r (.let d k) = s r (.let d k) (.let d (k, (Lcnf.walkP s · k)))) ∧
    (∀ d k h, Lcnf.walkP s r (.fun d k h) = s r (.fun d k h) (.fun d (d.value, (Lcnf.walkP s · d.value)) (k, (Lcnf.walkP s · k)))) ∧
    (∀ d k, Lcnf.walkP s r (.jp d k) = s r (.jp d k) (.jp d (d.value, (Lcnf.walkP s · d.value)) (k, (Lcnf.walkP s · k)))) ∧
    (∀ x as, Lcnf.walkP s r (.jmp x as) = s r (.jmp x as) (.jmp x as)) ∧
    (∀ cs, Lcnf.walkP s r (.cases cs) = s r (.cases cs) (.cases cs (cs.alts.map fun a => (a, (a.getCode, (Lcnf.walkP s · a.getCode)))))) ∧
    (∀ x, Lcnf.walkP s r (.return x) = s r (.return x) (.ret x)) ∧
    (∀ t, Lcnf.walkP s r (.unreach t) = s r (.unreach t) (.unreach t)))

end Hpl
