module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Eqns
public meta import Lean.Meta.Tactic.Simp.Main
public meta import Lean.Meta.Tactic.Delta

public section

namespace Hpl.CtorEqns

syntax (name := ctorEqns) "hpl_ctor_eqns " ident " using " ident,+ : command

end Hpl.CtorEqns

end

public meta section

namespace Hpl.CtorEqns
open Lean Elab Command Meta

meta initialize ext : SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (f, ns) => m.insert f ns
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m (f, ns) => m.insert f ns) m) {}
  }

meta initialize registerGetEqnsFn fun n => do return (ext.getState (← getEnv)).find? n

def simpCtx (ls : Array Name) : MetaM Simp.Context := do
  let mut s : SimpTheorems := {}
  for l in ls do
    s ← if ← isProp (← getConstInfo l).type then s.addConst l else s.addDeclToUnfold l
  Simp.mkContext (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)

def etaAll : Expr → Expr
  | .lam n t b bi => (Expr.lam n (etaAll t) (etaAll b) bi).eta
  | .forallE n t b bi => .forallE n (etaAll t) (etaAll b) bi
  | .letE n t v b nd => .letE n (etaAll t) (etaAll v) (etaAll b) nd
  | .app f a => .app (etaAll f) (etaAll a)
  | .mdata d e => .mdata d (etaAll e)
  | .proj s i e => .proj s i (etaAll e)
  | e@(.bvar _) | e@(.fvar _) | e@(.mvar _) | e@(.sort _) | e@(.const ..) | e@(.lit _) => e

def applied (arg : Bool) (e : Expr) : MetaM Expr := do
  let .const c lv := e.getAppFn | return e
  let some info ← getProjectionFnInfo? c | return e
  unless arg && e.getAppNumArgs == info.numParams do return e
  let .forallE n d _ _ ← instantiateForall (← inferType (mkConst c lv)) e.getAppArgs | return e
  return .lam n d (mkApp (e.liftLooseBVars 0 1) (.bvar 0)) .default

def applyProjs (arg : Bool) : Expr → MetaM Expr
  | .app f a => do applied arg (.app (← applyProjs false f) (← applyProjs true a))
  | e@(.const ..) => applied arg e
  | .lam n t b bi => return .lam n (← applyProjs true t) (← applyProjs true b) bi
  | .forallE n t b bi => return .forallE n (← applyProjs true t) (← applyProjs true b) bi
  | .letE n t v b nd => return .letE n (← applyProjs true t) (← applyProjs true v) (← applyProjs true b) nd
  | .mdata d b => return .mdata d (← applyProjs true b)
  | .proj s i b => return .proj s i (← applyProjs true b)
  | e@(.bvar _) | e@(.fvar _) | e@(.mvar _) | e@(.sort _) | e@(.lit _) => return e

def target (xs : Array Expr) : MetaM (Nat × InductiveVal × Array Expr × List Level) := do
  let mut found := #[]
  for i in [0:xs.size] do
    let d ← xs[i]!.fvarId!.getDecl
    if d.binderInfo.isExplicit then
      if let .const ind lv := (← whnfR d.type).getAppFn then
        if let some (.inductInfo v) := (← getEnv).find? ind then
          found := found.push (i, v, (← whnfR d.type).getAppArgs, lv)
  match found with
  | #[t] =>
    unless t.2.1.numIndices == 0 do throwError "hpl_ctor_eqns: {t.2.1.name} is an indexed family"
    return t
  | _ => throwError "hpl_ctor_eqns: expected exactly one explicit argument of an inductive type, found {found.size}"

def gen (fn : Name) (ls : Array Name) : MetaM (Array Name) := do
  let info ← getConstInfoDefn fn
  let lvs := info.levelParams.map mkLevelParam
  let ctx ← simpCtx ls
  let unfold ← ls.filterM fun l => return !(← isProp (← getConstInfo l).type)
  forallTelescope info.type fun xs _ => do
    let (i, ind, params, lv) ← target xs
    ind.ctors.toArray.mapM fun c => do
      let ctor := mkAppN (mkConst c lv) params
      forallTelescope (← inferType ctor) fun fs _ => do
        let args := xs.set! i (mkAppN ctor fs)
        let (r, _) ← simp ((info.value.instantiateLevelParams info.levelParams lvs).beta args) ctx
        let rhs ← applyProjs true (etaAll (← deltaExpand (← instantiateMVars r.expr) unfold.contains))
        let others := (xs.toList.eraseIdx i).toArray
        let stmt ← withNewBinderInfos (fs.map (·.fvarId!, .implicit)) do
          mkForallFVars (fs ++ others) (← mkEq (mkAppN (mkConst fn lvs) args) rhs)
        let pf ← mkLambdaFVars (fs ++ others) (← match r.proof? with
          | some p => pure p
          | none => mkEqRefl r.expr)
        let name := fn.appendAfter ("_" ++ c.getString!)
        addDecl (.thmDecl { name, levelParams := info.levelParams, type := ← instantiateMVars stmt, value := ← instantiateMVars pf })
        return name

@[command_elab ctorEqns] def elabCtorEqns : CommandElab
  | `(hpl_ctor_eqns $fn:ident using $ls,*) => do
    let fn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo fn
    let ls ← liftCoreM <| ls.getElems.mapM realizeGlobalConstNoOverloadWithInfo
    let ns ← liftTermElabM <| gen fn ls
    modifyEnv (ext.addEntry · (fn, ns))
  | _ => throwUnsupportedSyntax

end Hpl.CtorEqns
