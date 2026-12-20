module

public import Hpl.Pass.Elems
public import Hpl.Driver.Goals

@[expose] public section

namespace Hpl.Elems

def ElemsSolveSpec : Prop :=
  ∀ (bits : Nat) (p : Program) (opn : Lean.Name → Bool),
    let prob := problem bits p opn
    let r := solve bits p opn
    let fixed (k : Cell) (vs : List Val) :=
      let current := r.cx.input.get k
      (meetArgs current vs).map (Val.restrict prob.domain) = current
    ∀ d ∈ prob.nodes,
      let st := walkDecl prob.domain r.cx.input d d.body.recursiveJps
      r.states[d.name]? = some st ∧
      (∀ v ∈ st.rets, fixed (.sum d.name) [v]) ∧
      (∀ (x : Var) g vs, st.calls[x]? = some (g, vs) → fixed (.pf g) vs) ∧
      (∀ (x : Var) k ofs, st.sites[x]? = some (k, ofs) →
        ∀ j < k.size, fixed (.field (k, j)) [(ofs.lookup j).getD {}])

end Hpl.Elems

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageFixedSpec : Prop :=
  StageRefines Passes.fixed

def StageElemsSpec : Prop :=
  StageRefines Passes.elems

def SafeFixedSpec : Prop :=
  StageSafe Passes.fixed

def SafeElemsSpec : Prop :=
  StageSafe Passes.elems

end Hpl.Goals
