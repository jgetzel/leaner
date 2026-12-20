module

public import Lean.Compiler.IR.Basic
import Hpl.Front.LeanWf

public section

namespace Hpl

open Lean

@[specialize] def FnBody.fold {β : Type} (f : β → IR.FnBody → β) (b : β) (body : IR.FnBody) : β :=
  let b' := f b body
  match body with
  | .jdecl _ _ v k => FnBody.fold f (FnBody.fold f b' v) k
  | .case _ _ _ alts => alts.attach.foldl (fun b ⟨a, _⟩ => FnBody.fold f b a.body) b'
  | c => if _h : c.isTerminal then b' else FnBody.fold f b' c.body
termination_by sizeOf body
decreasing_by all_goals first | decreasing_trivial | (simp; omega)

@[specialize] def FnBody.foldPost {β : Type} (f : β → IR.FnBody → β) (b : β) (body : IR.FnBody) : β :=
  match body with
  | .jdecl _ _ v k => f (FnBody.foldPost f (FnBody.foldPost f b v) k) body
  | .case _ _ _ alts => f (alts.attach.foldl (fun b ⟨a, _⟩ => FnBody.foldPost f b a.body) b) body
  | c => if _h : c.isTerminal then f b c else f (FnBody.foldPost f b c.body) c
termination_by sizeOf body
decreasing_by all_goals first | decreasing_trivial | (simp; omega)

@[inline] def FnBody.foldExprs {β : Type} (f : β → IR.Expr → β) (b : β) (body : IR.FnBody) : β :=
  FnBody.fold (fun b c => match c with
    | .vdecl _ _ e _ => f b e
    | _ => b) b body

@[inline] def FnBody.anyExpr (p : IR.Expr → Bool) (body : IR.FnBody) : Bool :=
  FnBody.foldExprs (fun b e => b || p e) false body

def FnBody.callees (body : IR.FnBody) (paps := true) : Array Name :=
  FnBody.foldExprs (fun acc e => match e with
    | .fap f _ => acc.push f
    | .pap f _ => if paps then acc.push f else acc
    | _ => acc) #[] body

end Hpl
