module

public import HplRt.Alloc
public import Hpl.Specs.Defs.Alloc

@[expose] public section
namespace Hpl.Alloc
open HplRt.Mem HplRt.Alloc

abbrev AllocatedAs (live : List (USize × USize)) (p sz : USize) (m' : Mem) : Prop :=
  Good m' ((p, sz) :: live) ∧ InPages m' p sz ∧ (∀ q ∈ live, Apart (p, sz) q) ∧ ((usable p : M USize) m').1 = sz

abbrev Allocated (live : List (USize × USize)) (n p : USize) (m' : Mem) : Prop :=
  (p = 0 ∧ Good m' live) ∨ (p ≠ 0 ∧ ∃ sz, n.toNat ≤ sz.toNat ∧ AllocatedAs live p sz m')

end Hpl.Alloc
