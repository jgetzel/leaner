module

public import Hpl.Spec.Place
public import Hpl.Pass.Place

public import Hpl.Specs.LTy

public import Hpl.Spec.Rose

@[expose] public section

namespace Hpl.Spec.Place
open Hpl Hpl.Place Hpl.Interp

def SummarySnocSpec : Prop :=
  ∀ (G : Types) (t : LTy) (w : Walk) (s : Step),
      summary G t (w ++ [s]) = (summary G t w).bind (·.snoc G t s)

def SummarySoundSpec : Prop :=
  ∀ (G : Types) (t : LTy) (w : Walk), (G.walk t w).isSome → (summary G t w).isSome

def SummaryExactSpec : Prop :=
  ∀ (G : Types) (t : LTy) (w : Walk) (π : Place), summary G t w = some π →
      π.root ≠ .wide → (∀ p ∈ π.steps, p.2 ≠ .wide) → G.walk t w = (π.tys G t).getLast?

def SummaryAcyclicSpec : Prop :=
  ∀ (G : Types) (t : LTy) (w : Walk) (π : Place), summary G t w = some π →
      ((π.tys G t).take (π.wildFrom.getD (π.tys G t).length)).Nodup ∧ ((π.tys G t).drop (π.wildFrom.getD (π.tys G t).length)).Nodup

def PlacesFiniteSpec : Prop :=
  ∀ (G : Types) (t : LTy), ∃ L : List Place, ∀ w π, summary G t w = some π → π ∈ L

def MeetHoldsSpec : Prop :=
  ∀ (G : Types) (h : Array Cell) (tl : TL) (v : Val) (a b : Supply),
      a.Holds G h tl v ∨ b.Holds G h tl v → (a.meet b).Holds G h tl v

def InstAtVarNilSpec : Prop :=
  ∀ (c i : Nat) (σ : List LTy) (s : LTy), c ≤ i → σ[i - c]? = some s →
      (LTy.var i []).instAt c σ = s.shift c 0

def ShiftInstAtSpec : Prop :=
  ∀ (d j : Nat) (σ : List LTy) (c : Nat) (t : LTy),
      (t.instAt c σ).shift d (c + j) = (t.shift d (c + j + σ.length)).instAt c (LTy.shifts d j σ)

def ShiftBetaSpec : Prop :=
  ∀ (d j : Nat) (as : List LTy) (c : Nat) (t : LTy),
      (t.beta c as).shift d (c + j) = (t.shift d (c + j + as.length)).beta c (LTy.shifts d j as)

def BetaShiftSpec : Prop :=
  ∀ (as : List LTy) (c : Nat) (t : LTy), (t.shift as.length c).beta c as = t

def InstAtEqBetaSpec : Prop :=
  ∀ (σ : List LTy) (c : Nat) (t : LTy), t.betaSafe σ c → t.instAt c σ = t.beta c σ
end Hpl.Spec.Place
