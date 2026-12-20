module

public import Hpl.Pass.Unbox.Conv
public import Hpl.Pass.Realize

@[expose] public section

namespace Hpl.Unbox
open Hpl

def Conv.ShapeOk (hv want : Ty) : Conv.Shape → Prop
  | .same => Ty.sameRep hv want = true
  | .toFixedArr k he e => hv = .arr he ∧ want.fixed? = some (k, e)
  | .toFixedFixed k he e => hv.fixed? = some (k, he) ∧ want.fixed? = some (k, e)
  | .ofFixed k he e => hv.fixed? = some (k, he) ∧ want = .arr e
  | .unbox => hv = .obj ∧ want ≠ .obj
  | .box => want = .obj ∧ hv ≠ .obj
  | .fields fs => ∃ wn wr hn hr, want = .struct wn wr ∧ hv = .struct hn hr ∧ wn.head = hn.head ∧ wr.cidx = hr.cidx ∧
      fs.length = wr.fields.length ∧ ∀ (i : Nat) (ht wt : Ty), (i, ht, wt) ∈ fs →
        ∃ s, wr.fields[i]? = some (s, wt) ∧ (hr.fields[i]?).map (fun f => (f.1.sameAt s, f.2)) = some (true, ht)
  | .ofCtor hn wr => ∃ wn, want = .struct wn wr ∧ hv = .adt hn ∧ wn.head = hn.head
  | .sums hn wn => hv = .sum hn ∧ want = .sum wn ∧ hn.head = wn.head
  | .viaLean => hv ≠ .obj ∧ want ≠ .obj ∧ hv.isScalar = false ∧ want.isScalar = false ∧ Ty.sameRep hv want = false

def OfCtorFieldsOk (adts : Std.HashMap Ty.Key AdtInfo) (hn : Ty.Key) (wr : Rec) (fs : List (Ty × Rec.Field)) : Prop :=
  ∃ a k, adts[hn]? = some a ∧ k ∈ a.ctors ∧ k.cidx = wr.cidx ∧ fs.length = wr.fields.length ∧
    ∀ (i : Nat) (ft : Ty) (f : Rec.Field), fs[i]? = some (ft, f) → f ∈ k.placed ∧ ∃ s, wr.fields[i]? = some (s, ft) ∧ f.lean.sameAt s = true

def KeySubstitutionSpec : Prop :=
  ∀ ps r args expected ks result,
    Ty.Lean.specialize? ps r args expected = some (ks, result) →
      ks.length = args.length ∧
      (∀ (i : Nat) k, args[i]? = some (some k) → ks[i]? = some k) ∧
      (∀ k, expected = some k → result = k) ∧
      ∃ σ : List Ty.Lean, ks = ps.map (·.inst σ) ∧ result = r.inst σ

def ConversionKeysSpec : Prop :=
  ∀ (t : Place.TL) (σ : List Ty.Lean) (x : Var) (ct : Bool) (e : Expr) (k : Code),
    (t.instKeys σ).key = t.key.inst σ ∧
    Code.instKeys σ (.let x t ct e k) = .let x (t.instKeys σ) ct e (Code.instKeys σ k)

def ConvSpec : Prop :=
  (∀ hv want s, Conv.shape hv want = .ok s → Conv.ShapeOk hv want s ∧ (Ty.sameRep hv want = true → s = .same)) ∧
    ∀ adts hn wr fs, Realize.ofCtorFields adts hn wr = .ok fs → OfCtorFieldsOk adts hn wr fs

end Hpl.Unbox
