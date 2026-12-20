module

public import Hpl.Sem.Interp
public import Hpl.Sem.Interp.Heap
public import Hpl.Specs.WP

@[expose] public section

namespace Hpl.Interp

namespace Heap

def ncCaps (cap : Nat) (r : Val) (c0 : Nat → Nat) : Nat → Nat :=
  match r with
  | .ref a => fun b => if b == a then max (c0 b) cap else c0 b
  | _ => c0

def Desc (h h' : Array Cell) : Prop :=
  h'.size = h.size ∧ ∀ (b : Nat) (c' : Cell), h'[b]? = some c' → ∃ c : Cell, h[b]? = some c ∧ c'.obj = c.obj ∧ c'.persistent = c.persistent ∧
    (c'.freed = false → c.freed = false) ∧ (c.persistent = true → c'.freed = c.freed)

end Heap
end Hpl.Interp
