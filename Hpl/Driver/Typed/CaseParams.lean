module

public import Hpl.Driver.Typed.Base
public import Hpl.Front.Typed.Input
import Lean.Compiler.LCNF.InferType
import Lean.Meta.Check

namespace Hpl.Typed

open Lean Compiler.LCNF Meta

private abbrev BaseCode := Compiler.LCNF.Decl .pure

private def specializeParam (xs : Array Expr) (decl : BaseCode) (type major owner : Expr)
    (ind : InductiveVal) (ctor : Name) : MetaM (Option Expr) := do
  let args := owner.getAppArgs
  let indices := args.extract ind.numParams
  unless indices.all (fun e => e.isFVar && xs.contains e) &&
      indices.toList.eraseDups.length == indices.size do return none
  let con := mkAppN (mkConst ctor owner.getAppFn.constLevels!) (args.extract 0 ind.numParams)
  forallTelescope (← inferType con) fun fields ret => do
    unless ret.isAppOf ind.name do return none
    let src := indices.push major
    let dst := (ret.getAppArgs.extract ind.numParams).push (mkAppN con fields)
    let t := type.replaceFVars src dst
    unless ← isTypeCorrect t do return none
    let .ok t := Kernel.whnf (← getEnv) (← getLCtx) t | return none
    let t ← toLCNFType t
    if t.isAny || t.hasAnyFVar (fun x => !xs.contains (mkFVar x)) then return none
    return some (t.replaceFVars xs (decl.params.map (·.toExpr)))

private def parameterTypes (xs : Array Expr) (decl : BaseCode) (k : Nat) (type index rhs : Expr) :
    MetaM (Array CaseParameter) := do
  unless index.isFVar && type.containsFVar index.fvarId! && !rhs.containsFVar index.fvarId! do return #[]
  let type := type.replaceFVar index rhs
  let mut out := #[]
  for major in rhs.getAppArgs do
    let some i := xs.idxOf? major | continue
    let owner ← inferType major
    let .const induct _ := owner.getAppFn | continue
    let some (.inductInfo ind) := (← getEnv).find? induct | continue
    unless decl.params[i]!.type.isAppOf induct && !ind.ctors.isEmpty do continue
    let mut types := #[]
    for ctor in ind.ctors do
      if let some t ← specializeParam xs decl type major owner ind ctor then
        types := types.push (ctor, t)
    if !types.isEmpty then
      out := out.push { major := decl.params[i]!.fvarId, param := decl.params[k]!.fvarId, induct, types }
  return out

private def caseParameters (decl : BaseCode) (info : ConstantInfo) : MetaM (Array CaseParameter) := do
  unless info.levelParams == decl.levelParams && eqvTypes (← toLCNFType info.type) decl.type do return #[]
  forallBoundedTelescope info.type decl.params.size fun xs _ => do
    unless xs.size == decl.params.size do return #[]
    let mut out := #[]
    for x in xs do
      let some (_, lhs, rhs) := (← inferType x).eq? | continue
      for k in [:xs.size] do
        unless decl.params[k]!.type.isAny do continue
        let type ← inferType xs[k]!
        for (i, r) in [(lhs, rhs), (rhs, lhs)] do
          out := out ++ (← parameterTypes xs decl k type i r)
    return out

public def gatherCaseParams (origins : Std.HashMap Name BaseOrigin) (base : BaseProgram) :
    CoreM (Std.HashMap Name (Array CaseParameter)) := do
  let mut params := {}
  for d in base.decls do
    let decl := d.decl
    unless (decl.value matches .code _) && decl.params.any (·.type.isAny) &&
        decl.params.any (·.type.isErased) do continue
    let some origin := origins[decl.name]? | throwError "leaner: missing origin of `{decl.name}`"
    let some info := origin.env.find? decl.name | continue
    let ps ← withEnv origin.env (MetaM.run' (caseParameters decl info))
    unless ps.isEmpty do params := params.insert decl.name ps
  return params

end Hpl.Typed
