module

public import Hpl.Sem.Interp.Conv
public import Hpl.Sem.Interp.Heap
import Hpl.Specs.Conv

@[expose] public section

namespace Hpl.Spec.Conv
open Hpl Hpl.Interp Hpl.Interp.Conv

def BoxGoodSpec : Prop :=
  ∀ (n : Nat), ∀ fuel cx t u st a, Frag t → uv n st.heap t u = some a →
      Good (boxU fuel cx t u st) (fun v st' => Ext st.heap st'.heap ∧ lv n st'.heap t v = some a)

def UnboxGoodSpec : Prop :=
  ∀ (n : Nat), ∀ fuel cx t v st a, Frag t → lv n st.heap t v = some a →
      Good (unboxU fuel cx t v st) (fun u st' => Ext st.heap st'.heap ∧ uv n st'.heap t u = some a)

def UnboxBoxSpec : Prop :=
  ∀ {t : Ty} (hT : Frag t) {n : Nat} {u : Val} {st : St} {a : OV} (hu : uv n st.heap t u = some a) (fuel fuel' : Nat) (cx cx' : Ctx), Good ((boxU fuel cx t u >>= unboxU fuel' cx' t) st) (fun u' st' => Ext st.heap st'.heap ∧ uv n st'.heap t u' = some a)

def BoxUnboxSpec : Prop :=
  ∀ {t : Ty} (hT : Frag t) {n : Nat} {v : Val} {st : St} {a : OV} (hv : lv n st.heap t v = some a) (fuel fuel' : Nat) (cx cx' : Ctx), Good ((unboxU fuel cx t v >>= boxU fuel' cx' t) st) (fun v' st' => Ext st.heap st'.heap ∧ lv n st'.heap t v' = some a)

def BoxUnboxConfSpec : Prop :=
  ∀ {t : Ty} (hT : Frag t) {v : Val} {st : St} (hv : Conf st.heap v t) (fuel fuel' : Nat) (cx cx' : Ctx), Good ((unboxU fuel cx t v >>= boxU fuel' cx' t) st) (fun v' st' => Conf st'.heap v' t)

def UnboxBoxEqSpec : Prop :=
  ∀ {t : Ty} (hT : Frag t) (hI : IntFlat t) {n : Nat} {u : Val} {st : St} {a : OV} (hu : uv n st.heap t u = some a) (fuel fuel' : Nat) (cx cx' : Ctx), Good ((boxU fuel cx t u >>= unboxU fuel' cx' t) st) (fun u' _ => u' = u)
end Hpl.Spec.Conv
