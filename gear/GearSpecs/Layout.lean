module

public import Gear.Layout

@[expose] public section

namespace Gear.Layout

def Fits (fs : List Field) (p : Placed) : Prop :=
  p.offsets.length = fs.length ∧
  (∀ i (hf : i < fs.length) (ho : i < p.offsets.length), p.offsets[i] + fs[i].size ≤ p.size) ∧
  (∀ i j (hi : i < fs.length) (hj : j < fs.length) (oi : i < p.offsets.length) (oj : j < p.offsets.length), i ≠ j →
    p.offsets[i] + fs[i].size ≤ p.offsets[j] ∨ p.offsets[j] + fs[j].size ≤ p.offsets[i]) ∧
  ∀ f ∈ fs, f.align ≤ p.align

def Class.rank : Class → Nat
  | .ptr => 0
  | .word => 1
  | .scalar => 2

def ClassFirst (fs : List Field) (p : Placed) : Prop :=
  ∀ i j (hi : i < fs.length) (hj : j < fs.length) (oi : i < p.offsets.length) (oj : j < p.offsets.length),
    Class.rank fs[i].cls < Class.rank fs[j].cls → p.offsets[i] < p.offsets[j]

def LayoutEngineSpec : Prop :=
  (∀ (o : Order) (fs : List Field), (∀ f ∈ fs, 0 < f.align) →
    Fits fs (place o fs) ∧ (place o fs).align ∣ (place o fs).size ∧
    (∀ i (hf : i < fs.length) (ho : i < (place o fs).offsets.length), fs[i].align ∣ (place o fs).offsets[i]) ∧
    (o = .byClassThenAlignDesc → (∀ f ∈ fs, 0 < f.size) → ClassFirst fs (place o fs))) ∧
  (∀ fs : List Field, (∀ f ∈ fs, 0 < f.align) → (∀ f ∈ fs, 0 < f.size) → (∀ f ∈ fs, f.cls ≠ .scalar → f.size = f.align) →
    Fits fs (cell fs) ∧ ClassFirst fs (cell fs) ∧
    ∀ i (hf : i < fs.length) (ho : i < (cell fs).offsets.length), fs[i].cls = .scalar →
      (∀ g ∈ fs, g.cls = .scalar → g.align ∣ g.size) → fs[i].align ∣ (cell fs).offsets[i] - areaStart fs) ∧
  (∀ (tag : Field) (ps : List Placed), 0 < tag.align →
    Fits [tag, union ps] (tagged tag ps) ∧ ∀ p ∈ ps, p.size ≤ (union ps).size ∧ p.align ≤ (union ps).align)

end Gear.Layout
