module

public import Hpl.Front.IrFold

@[expose] public section

namespace Hpl

open Lean

inductive FnBody.Sub : IR.FnBody → IR.FnBody → Prop
  | refl {b : IR.FnBody} : FnBody.Sub b b
  | jpBody {b : IR.FnBody} {j : IR.JoinPointId} {xs : Array IR.Param} {v k : IR.FnBody} : FnBody.Sub b (.jdecl j xs v k) → FnBody.Sub b v
  | jpK {b : IR.FnBody} {j : IR.JoinPointId} {xs : Array IR.Param} {v k : IR.FnBody} : FnBody.Sub b (.jdecl j xs v k) → FnBody.Sub b k
  | alt {b : IR.FnBody} {t : Name} {x : IR.VarId} {xt : IR.IRType} {alts : Array IR.Alt} {a : IR.Alt} :
      FnBody.Sub b (.case t x xt alts) → a ∈ alts → FnBody.Sub b a.body
  | next {b c : IR.FnBody} : FnBody.Sub b c → c.isTerminal = false → (∀ j xs v k, c ≠ .jdecl j xs v k) → FnBody.Sub b c.body

def IrFoldSpec : Prop :=
  ∀ (p : IR.Expr → Bool) (body : IR.FnBody),
    FnBody.anyExpr p body = true ↔ ∃ x ty e k, FnBody.Sub body (.vdecl x ty e k) ∧ p e = true

end Hpl
