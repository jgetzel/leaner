module

public import Hpl.Front.Boundary

@[expose] public section

namespace Hpl.Boundary

def LeanPlaced (t : Ty) : Prop := (t.place matches .word | .float | .tagged | .lean) = true

def BoundarySpec : Prop :=
  (∀ (s : Site) (t : Ty), requires s = none → s.lay t = t) ∧
  (∀ (s : Site) (t : Ty), requires s = some .lean → LeanPlaced (s.lay t) ∧ (LeanPlaced t → s.lay t = t)) ∧
  (∀ (s : Site) (t : Ty) (a : Option CArg), requires s = some (.c a) → s.lay t = CArg.want t a) ∧
  (∀ (s : Site) (t : Ty), s.lay (s.lay t) = s.lay t) ∧
  (∀ (s : Site) (t : Ty), requires s = some .slot →
    (s.lay t).isObj = true ∧ (t.keptInSlot = true → s.lay t = t) ∧ (t.keptInSlot = false → s.lay t = .obj)) ∧
  (∀ c : Bool, requires (.cloLeanEntry c) = some .slot) ∧
  requires .constRead = requires .leanResult ∧
  requires .callback = requires .leanParam ∧
  requires (.externResult false) = some .lean ∧
  (∀ (t : Ty) (e : Bool), requires (.externParam t e true) = some .slot) ∧
  requires (.externResult true) = some .slot

end Hpl.Boundary
