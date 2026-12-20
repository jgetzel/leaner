module

public import Hpl.Sem.Interp
public import Hpl.Sem.Interp.Heap
import Hpl.Specs.Heap

@[expose] public section

namespace Hpl.Spec.Heap
open Hpl Hpl.Interp Hpl.Interp.Heap

def EmptySpec : Prop :=
  Exact #[] []

def AllocWfSpec : Prop :=
  ∀ {R : List Nat} {o : Obj} {p : Bool} {st st' : St} {v : Val} (hI : WF st.heap (o.refs ++ R)) (hok : Interp.alloc o p st = .ok (v, st')), v = .ref st.heap.size ∧ WF st'.heap (st.heap.size :: R)

def IncRefWfSpec : Prop :=
  ∀ {R : List Nat} {a n : Nat} {st st' : St} (hI : WF st.heap R) (hok : Interp.incRef a n st = .ok ((), st')), WF st'.heap (List.replicate n a ++ R)

def SetObjWfSpec : Prop :=
  ∀ {R : List Nat} {a : Nat} {o : Obj} {c : Cell} {st st' : St} (hI : WF st.heap (o.refs ++ R)) (hc : st.heap[a]? = some c) (hok : Interp.setObj a o st = .ok ((), st')), WF st'.heap (c.obj.refs ++ R)

def DecRefsWfSpec : Prop :=
  ∀ {R work : List Nat} {fuel : Nat} {st st' : St} (hI : WF st.heap (work ++ R)) (hok : Interp.decRefs fuel work st = .ok ((), st')), WF st'.heap R

def DecRefsNoBugSpec : Prop :=
  ∀ {R work : List Nat} {fuel : Nat} {st : St} {s : String} (hI : WF st.heap (work ++ R)), Interp.decRefs fuel work st ≠ .error (.bug s)

def DecRefsFreesSpec : Prop :=
  ∀ {R work : List Nat} {fuel : Nat} {st st' : St} {b : Nat} {c c' : Cell} (hI : Exact st.heap (work ++ R)) (hok : Interp.decRefs fuel work st = .ok ((), st')) (hb : st.heap[b]? = some c) (hl : c.freed = false) (hb' : st'.heap[b]? = some c'), c'.freed = true ↔ c'.persistent = false ∧ (R ++ edges st'.heap).count b = 0

def DecRefsFreesUnreachableSpec : Prop :=
  ∀ {R work : List Nat} {fuel : Nat} {st st' : St} {b : Nat} (hI : Exact st.heap (work ++ R)) (hA : Acyclic st.heap) (hok : Interp.decRefs fuel work st = .ok ((), st')), Live st'.heap b ↔ Reach st'.heap R b
end Hpl.Spec.Heap
