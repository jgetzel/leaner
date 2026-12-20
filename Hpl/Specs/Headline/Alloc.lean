module

public import HplRt.Mem
public import Hpl.Specs.Defs.Alloc
public import Hpl.Specs.Defs.OfPass.Alloc
public import HplRt.Alloc

@[expose] public section
namespace Hpl.Spec.Alloc
open HplRt.Mem HplRt.Alloc Hpl.Alloc

def StartSpec : Prop :=
  ∀ {m : Mem} (h : Start m), Good m []

def AllocSpec : Prop :=
  ∀ {m : Mem} {live : List (USize × USize)} (h : Good m live) (n : USize), Allocated live n ((HplRt.Alloc.alloc n : M USize) m).1 ((HplRt.Alloc.alloc n : M USize) m).2

def AllocSmallSpec : Prop :=
  ∀ {m : Mem} {live : List (USize × USize)} (h : Good m live) (sz : USize) (hs : SmallSize sz), (((HplRt.Alloc.allocSmall sz : M USize) m).1 = 0 ∧ Good ((HplRt.Alloc.allocSmall sz : M USize) m).2 live) ∨
      (((HplRt.Alloc.allocSmall sz : M USize) m).1 ≠ 0 ∧
        AllocatedAs live ((HplRt.Alloc.allocSmall sz : M USize) m).1 sz ((HplRt.Alloc.allocSmall sz : M USize) m).2)

def FreeSpec : Prop :=
  ∀ {m : Mem} {live : List (USize × USize)} (h : Good m live) (p sz : USize) (hq : (p, sz) ∈ live), Good ((HplRt.Alloc.free p : M UInt8) m).2 (live.erase (p, sz))

def UsableSpec : Prop :=
  ∀ {m : Mem} {live : List (USize × USize)} (h : Good m live) (p sz : USize) (hq : (p, sz) ∈ live), (HplRt.Alloc.usable p : M USize) m = (sz, m)

def WriteSpec : Prop :=
  ∀ {m : Mem} {live : List (USize × USize)} (h : Good m live) (p sz a : USize) (v : UInt8) (hq : (p, sz) ∈ live) (ha : p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + sz.toNat), Good { m with bytes := fun b => if b = a then v else m.bytes b } live

def ApartSpec : Prop :=
  ∀ {m : Mem} {live : List (USize × USize)} (h : Good m live), live.Pairwise Apart ∧ ∀ q ∈ live, InPages m q.1 q.2
end Hpl.Spec.Alloc
