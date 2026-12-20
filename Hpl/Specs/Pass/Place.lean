module

public import Hpl.Spec.Place

@[expose] public section

namespace Hpl.Goals.Places
open Hpl Hpl.Place Hpl.Interp Hpl.Interp.Heap

def PlacesFiniteSpec : Prop :=
  ∀ (G : Types) (t : LTy), ∃ L : List Place, ∀ w π, summary G t w = some π → π ∈ L

def ExclAtPrefixSpec : Prop :=
  ∀ (G : Types) (h : Array Cell) (w u : Walk) (tl : TL) (v : Val),
      ExclAt G h (w ++ u) tl v → ExclAt G h w tl v

def ChildStepSpec : Prop :=
  ∀ (G : Types) (h : Array Cell) (tl tl' : TL) (v v' : Val) (s : Step),
      Child G h tl v s tl' v' → G.step tl.ty s = some tl'.ty

def ChildLaysSpec : Prop :=
  ∀ (G : Types) (cfg : Cfg) (P : Program) (h : Array Cell) (tl tl' : TL) (v v' : Val) (s : Step),
      TypesOk G cfg P → Lays G tl.ty tl.lay → Child G h tl v s tl' v' → Lays G tl'.ty tl'.lay

def DeepSepSpec : Prop :=
  ∀ (G : Types) (h : Array Cell) (tl : TL) (v : Val), Covered G h tl v → (∀ w, ExclAt G h w tl v) → Sep h v

def SupplyDeepSepSpec : Prop :=
  ∀ (G : Types) (h : Array Cell) (tl : TL) (v : Val) (s : Supply), Covered G h tl v →
      s.deep G tl.ty → s.Holds G h tl v → Sep h v

def EnsureExistsSpec : Prop :=
  ∀ (G : Types) (tl : TL) (A : List Place) (st : St) (v : Val),
      (∀ π, π ∈ A → Ensurable G tl.ty π) → (∃ n o s, observe n v st = .ok (o, s)) →
      ∃ st' v', Ensured G tl A st v st' v'

end Hpl.Goals.Places
