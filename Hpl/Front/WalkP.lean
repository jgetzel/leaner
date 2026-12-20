module

public import Hpl.Front.IR.Code

public section

namespace Hpl

@[inline] def Code.walkP {ρ γ : Type} (s : ρ → Code → Code.F (Code × (ρ → γ)) → γ) (r : ρ) (c : Code) : γ :=
  (Code.walk (ρ := Unit) (γ := Code × (ρ → γ)) (fun _ c fc => (c, fun r => s r c (fc.map (· ())))) () c).2 r

theorem Code.walkP_eq {ρ γ : Type} (s : ρ → Code → Code.F (Code × (ρ → γ)) → γ) (r : ρ) (c : Code) :
    Code.walkP s r c = s r c (c.out.map fun a => (a, (Code.walkP s · a))) := by
  unfold Code.walkP
  rw [Code.walk_eq, Code.F.map_map]
  show s r c _ = _
  congr 1
  congr 1
  funext a
  show Code.walk (ρ := Unit) (γ := Code × (ρ → γ)) _ () a = (a, fun x => (Code.walk (ρ := Unit) (γ := Code × (ρ → γ)) _ () a).2 x)
  rw [Code.walk_eq]

section
variable {ρ γ : Type} (s : ρ → Code → Code.F (Code × (ρ → γ)) → γ) (r : ρ)

end

end Hpl
