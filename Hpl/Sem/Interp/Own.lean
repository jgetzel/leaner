module

public import Hpl.Sem.Interp
public import Hpl.Sem.WP
import Hpl.Sem.Interp.Heap

public section

namespace Hpl.Interp.Own
open Heap

def HeapBug : Err → Prop
  | .bug s => ∃ a : Nat, s = s!"dangling reference #{a}" ∨ s = s!"use of a released object #{a} (a missing inc or an extra dec)"
  | _ => False

abbrev Safe {α} (m : M α) (st : St) (P : α → St → Prop) : Prop := WP (fun e => ¬ HeapBug e) m st P

def Ext (h h' : Array Cell) : Prop :=
  h.size ≤ h'.size ∧ ∀ (b : Nat) (c : Cell), h[b]? = some c → ∃ c' : Cell, h'[b]? = some c' ∧ c'.obj = c.obj ∧
    c'.persistent = c.persistent ∧ (c.persistent = true → c'.freed = c.freed)

end Hpl.Interp.Own

namespace Hpl.Interp.Own
open Heap

def FragLit : Lit → Prop
  | .boxed .. | .static _ => False
  | .bool _ | .int .. | .f64 _ | .f32 _ | .nat _ | .erased | .str _ => True

end Hpl.Interp.Own
