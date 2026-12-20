module

public import Hpl.Pass.CSimpLogical
public import Hpl.Front.Import.Monad
import Lean.Compiler.CSimpAttr
import Lean.Meta.Match.MatcherInfo
import Lean.Meta.Eqns
import Lean.Util.FoldConsts
import Lean.Compiler.Old
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.MetaAttr

public section

namespace Hpl.Driver.CSimp

open Lean Compiler LCNF Hpl.CSimpLogical

private def factsOf (env : Environment) (decl : Name → Option (LCNF.Decl .pure)) : Facts where
  decl
  ctor n := env.find? n matches some (.ctorInfo _)
  matcher := Meta.isMatcherCore env
  implementedBy n := (Compiler.getImplementedBy? env n).isSome
  extern := isExtern env
  recursor n := (isAuxRecursor env n && !isCasesOnRecursor env n) || isRecCore env n

private def facts (env : Environment) : Facts :=
  factsOf env (getDeclCore? env monoExt)

private def localDefs (env : Environment) : List DefinitionVal :=
  env.constants.map₂.toList.filterMap fun
    | (_, .defnInfo d) => some d
    | _ => none

private def install (before : DeclExtState .impure) : CoreM (Array Name) := do
  let mut made := #[]
  for (n, imp) in (impureExt.getState (← getEnv)).toArray do
    if before.contains n then continue
    match relabel (← getMonoDecl? n) imp with
    | .same => made := made.push n
    | .rewrite mono imp =>
      mono.forM Decl.saveMono
      imp.saveImpure
      made := made.push n
    | .library mono sig =>
      mono.forM Decl.saveMono
      modifyEnv (impureExt.modifyState · (·.erase n))
      modifyEnv (impureSigExt.addEntry · sig)
      modifyEnv (Import.addLogicalLib · sig.name)
      made := made.push sig.name
  return made

private def reserved (env : Environment) (name : Name) : Bool :=
  let env := env.setExporting false
  env.contains name || env.contains (mkUnsafeRecName name)

private def compileLogical (f : Name) (compile : Name → CoreM Bool) : CoreM Bool := do
  let env ← getEnv
  let l := logicalName f
  let u := mkUnsafeRecName l
  if reserved env l then return false
  let some cf := env.find? f | return false
  let us := cf.levelParams.map mkLevelParam
  let value : Option Lean.Expr ← Meta.MetaM.run' do
    let some eq ← Meta.getUnfoldEqnFor? f (nonRec := true) | return none
    let eqn ← getConstInfo eq
    unless eqn.levelParams.length == us.length do return none
    Meta.forallTelescope (eqn.type.instantiateLevelParams eqn.levelParams us) fun xs body => do
      let some (_, lhs, rhs) := body.eq? | return none
      unless lhs == mkAppN (mkConst f us) xs do return none
      some <$> Meta.mkLambdaFVars xs rhs
  let some v := value | return false
  let env := (← getEnv).setExporting false
  unless v.foldConsts true (fun n available => available && env.contains n) do return false
  let v := v.replace fun | .const n ls => if n == f then some (.const u ls) else none | _ => none
  withOptions (fun o => Elab.async.set o false) do
    addDecl (.defnDecl { name := u, levelParams := cf.levelParams, type := cf.type, value := v, hints := .opaque, safety := .unsafe, all := [u] })
    addDecl (.defnDecl { name := l, levelParams := cf.levelParams, type := cf.type, value := .const f us, hints := .opaque, safety := .safe, all := [l] })
    compile l

private def logical (f : Name) : CoreM Bool := do
  let saved ← Core.saveState
  let compiled ← try
    compileLogical f fun n => do
      compileDecls #[n]
      return true
  catch e =>
    if e.isInterrupt then
      saved.restore
      throw e
    pure false
  unless compiled do
    saved.restore
    return false
  discard <| install (impureExt.getState saved.env)
  return true

structure Alternatives where
  copies : Array Lowered := #[]
  loops : NameSet := {}
  made : NameSet := {}

private def baseFacts (env priv : Environment) : Facts :=
  factsOf env fun n => getDeclCore? priv baseExt n <|> getDeclCore? env baseExt n

private def generated (before : DeclExtState .pure) (env : Environment) : Array Name :=
  (baseExt.getState env).foldl (fun ns n _ => if before.contains n then ns else ns.push n) #[]

private def compileLogicalCandidate (n : Name) : CoreM Bool := do
  try
    compileDecls #[n]
    return true
  catch e =>
    if e.toMessageData.errorName? == some `lean.dependsOnNoncomputable then return false
    throw e

def alternatives (priv : Environment) : CoreM Alternatives := do
  let env ← getEnv
  let base := baseFacts env priv
  let defs := (localDefs env).filter fun d =>
    getIRPhases env d.name != .comptime &&
      (base.decl d.name).any fun decl => !decl.params.isEmpty && (decl.value matches .code _)
  let used := defs.foldl (init := ({} : NameSet)) fun s d =>
    d.value.foldConsts s fun n s => s.insert n
  let rules := (Compiler.CSimp.ext.getState env).map.toList.mergeSort fun a b => Name.quickLt a.1 b.1
  let mut pref := #[]
  for (f, e) in rules do
    unless used.contains f do continue
    let g := e.toDeclName
    let some gd := base.decl g | continue
    unless gd.type.getForallBody.isAppOf ``List do continue
    let saved ← Core.saveState
    unless ← compileLogical f compileLogicalCandidate do
      saved.restore
      continue
    let .ok entry := CSimpLogical.check (baseFacts (← getEnv) priv) (logicalName f) g
      | saved.restore; continue
    pref := pref.push { entry with f }
  if pref.isEmpty then return {}
  let mut copies := #[]
  for d in candidates base pref defs do
    let saved ← Core.saveState
    let before ← getEnv
    let copy := copyDef (reserved before) pref d
    if reserved before copy.name then continue
    withOptions (fun o => Elab.async.set o false) do
      addDecl (.defnDecl copy)
      compileDecls #[copy.name]
    let after ← getEnv
    let made := generated (baseExt.getState before) after
    if let some l := lowered? (baseFacts after priv) pref d.name copy.name made then
      copies := copies.push l
      continue
    saved.restore
  let loops := pref.foldl (fun ns e => e.loops.foldl (·.insert ·) ns) ({} : NameSet)
  return { copies, loops, made := NameSet.ofList (generated (baseExt.getState env) (← getEnv)).toList }

private def entries : CoreM (Array Entry) := do
  let env ← getEnv
  let s := Compiler.CSimp.ext.getState env
  let es := s.map.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let used := (localDefs env).foldl (init := ({} : Std.HashSet Name)) fun s d =>
    d.value.foldConsts s fun n s => s.insert n
  let mut pref := #[]
  for (f, e) in es do
    if used.contains f && (← getMonoDecl? f).isNone then
      unless ← logical f do continue
    if let .ok entry := CSimpLogical.check (facts (← getEnv)) f e.toDeclName then
      pref := pref.push entry
  return pref

private def lowerOne (pref : Array Entry) (d : DefinitionVal) : CoreM (Option Lowered) := do
  let env ← getEnv
  let copy := copyDef env.contains pref d
  try
    withOptions (fun o => Elab.async.set o false) do
      addDecl (.defnDecl copy)
      compileDecls #[copy.name]
    let made ← install (impureExt.getState env)
    if let some l := lowered? (facts (← getEnv)) pref d.name copy.name made then return some l
    setEnv env
    return none
  catch e =>
    setEnv env
    throw e

structure Result where
  lowered : Array Lowered := #[]
  fails : Array (Name × String) := #[]
  subst : Import.Subst := {}

def relower : CoreM Result := do
  let pref ← entries
  if pref.isEmpty then return {}
  let env ← getEnv
  let cands := candidates (facts env) pref (localDefs env)
  let loops := pref.foldl (· ++ ·.loops) #[]
  if cands.isEmpty then return { subst := { csimpLoops := loops } }
  let s := Compiler.CSimp.ext.getState env
  let drop : Std.HashSet Name := pref.foldl (fun s e => s.insert e.f) {}
  let kept := s.map.toList.filter (!drop.contains ·.1)
  let s' := { s with map := kept.foldl (fun m (f, e) => m.insert f e) {} }
  modifyEnv (Compiler.CSimp.ext.modifyState · fun _ => s')
  try
    let mut lowered := #[]
    let mut fails := #[]
    for d in cands do
      try
        if let some l ← lowerOne pref d then lowered := lowered.push l
      catch e =>
        fails := fails.push (d.name, (← e.toMessageData.toString).replace "\n" " ")
    return { lowered, fails, subst := {
      csimpLoops := loops
      csimpCopies := lowered.foldl (fun m l => m.insert l.fn l.copy) {}
      csimpMade := lowered.foldl (fun m l => l.made.foldl (·.insert · l.fn) m) {} } }
  finally
    modifyEnv (Compiler.CSimp.ext.modifyState · fun _ => s)

end Hpl.Driver.CSimp
