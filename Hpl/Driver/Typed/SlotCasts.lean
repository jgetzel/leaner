module

public import Hpl.Driver.Typed.Base
public import Hpl.Front.Typed.Input
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.LCNF.InferType
import Lean.Meta.Check
import Lean.Meta.ForEachExpr
import Lean.Meta.Match.MatcherApp.Basic

namespace Hpl.Typed

open Lean Compiler.LCNF Meta

namespace SlotCasts

private structure Context where
  params : Array (Param .pure)
  xs : Array Expr

private def Context.param? (ctx : Context) (x : Expr) : Option (Param .pure) := do
  ctx.params[← ctx.xs.idxOf? x]?

private def projection? (ctx : Context) (e : Expr) : MetaM (Option (Param .pure × Name × Nat)) := do
  let .proj n i x ← whnf e | return none
  let some p := ctx.param? x | return none
  unless p.type.consumeMData.isAppOf n do return none
  return some (p, n, i)

private def opaquePayload? (t : Expr) : MetaM (Option Expr) := do
  let .proj n i obj ← whnf t | return none
  let .const name us := obj.getAppFn | return none
  let some (.opaqueInfo info) := (← getEnv).find? name | return none
  let body := info.value.instantiateLevelParamsNoCache info.levelParams us
  let .ok payload := Kernel.whnf (← getEnv) (← getLCtx) (.proj n i (mkAppN body obj.getAppArgs)) | return none
  return some payload

private abbrev M := StateT (Array SlotCast) MetaM

private def record (cast : SlotCast) : M Unit := do
  unless (← get).contains cast do modify (·.push cast)

private def path? (ctx : Context) (e : Expr) : MetaM (Option SlotPath) := do
  let mut path := []
  let mut x := e
  repeat
    if let some p := ctx.param? x then
      unless path.head?.all (fun (root, _) => p.type.consumeMData.isAppOf root) do return none
      return some (p.fvarId, path.reverse)
    let .proj n i base ← whnf x | return none
    path := (n, i) :: path
    x := base

private def arrays? (ctx : Context) (arg : Expr) : MetaM (Option (Array SlotPath)) := do
  if let some path ← path? ctx arg then return some #[path]
  let .fvar x := arg | return none
  let some value := (← x.getDecl).value? | return none
  let some app ← matchMatcherApp? value | return none
  unless app.remaining.isEmpty do return none
  let mut paths := #[]
  for alt in app.alts do
    let some path ← lambdaTelescope alt fun _ body => path? ctx body | return none
    paths := paths.push path
  return some paths

private def keyPath? (ctx : Context) (arg target : Expr) : MetaM (Option SlotPath) := do
  let .proj n _ owner ← whnf arg | return none
  let ty ← whnf (← inferType owner)
  unless ty.isAppOf n && ty.getAppArgs.contains target do return none
  path? ctx arg

private def element (ctx : Context) (args : Array Expr) (source target : Expr)
    (callback : Option FVarId := none) : M Unit := do
  unless (← opaquePayload? source).isSome do return
  let t ← toLCNFType target
  if t.hasLooseBVars || t.isAny || t.isErased || t.isVoid ||
      t.hasAnyFVar (fun x => !(ctx.param? (mkFVar x)).any (·.type.isSort)) then return
  let t := t.replaceFVars ctx.xs (ctx.params.map (·.toExpr))
  let mut containers := #[]
  let mut keys := #[]
  for arg in args do
    let ty ← whnf (← inferType arg)
    if ty.isAppOfArity ``Array 1 && ty.appArg! == source then
      containers := containers.push (← arrays? ctx arg)
    if ty.isConstOf ``Nat then
      if let some key ← keyPath? ctx arg target then keys := keys.push key
  let #[key] := keys | return
  let #[arrays] := containers | return
  if !t.isFVar && arrays.isNone then return
  record ⟨.element key arrays callback, t⟩

private def cast (ctx : Context) (e : Expr) : M Unit := do
  let #[src, dst, value] := e.getAppArgs | return
  if value.isApp then element ctx value.getAppArgs src dst
  if dst.isFVar then return
  let some payload ← opaquePayload? src | return
  unless ← isDefEq payload dst do return
  let t ← toLCNFType dst
  if t.hasFVar || t.hasLevelParam || t.hasLooseBVars || t.isAny || t.isErased || t.isVoid then return
  if let some p := ctx.param? value then
    if p.type.isAny then record ⟨.param p.fvarId, t⟩
  else if let some (p, owner, index) ← projection? ctx value then
    record ⟨.field p.fvarId owner index, t⟩

private def payloads (ctx : Context) (app : MatcherApp) : M Unit := do
  let #[discr] := app.discrs | return
  let #[alt] := app.alts | return
  unless discr.isAppOfArity ``unsafeCast 3 && app.remaining.isEmpty do return
  let #[src, dst, x] := discr.getAppArgs | return
  let some p := ctx.param? x | return
  let some payload ← opaquePayload? src | return
  unless p.type.isAny && (← isDefEq payload dst) do return
  let .const n us := dst.getAppFn | return
  let some (.inductInfo ind) := (← getEnv).find? n | return
  let [ctor] := ind.ctors | return
  unless ind.numIndices == 0 do return
  let con := mkAppN (mkConst ctor us) dst.getAppArgs
  lambdaTelescope alt fun fields body => do
    let major := mkAppN con fields
    unless ← isTypeCorrect major do return
    withLocalDeclD `arm (← inferType alt) fun arm => do
      let copy := { app with discrs := #[major], alts := #[arm] }
      let .ok result := Kernel.whnf (← getEnv) (← getLCtx) copy.toExpr | return
      unless result == mkAppN arm fields do return
      forEachExpr body fun e => do
        let .const dest _ := e.getAppFn | return
        let some (.ctorInfo c) := (← getEnv).find? dest | return
        unless e.getAppNumArgs == c.numParams + c.numFields do return
        for arg in e.getAppArgs.extract c.numParams, i in [:c.numFields] do
          unless arg.isAppOfArity ``unsafeCast 3 do continue
          let #[source, target, field] := arg.getAppArgs | continue
          let some j := fields.idxOf? field | continue
          let some a := ctx.param? target | continue
          unless a.type.isSort && (source.isConstOf ``NonScalar || source.isConstOf ``PNonScalar) do continue
          record ⟨.payload p.fvarId ctor j dest i, a.toExpr⟩

private def inspect (ctx : Context) (e : Expr) : M Unit := do
  if e.isAppOfArity ``unsafeCast 3 then cast ctx e
  let .app f (.lam _ dom body _) := e | return
  let .letE _ _ rhs after _ := body.consumeMData | return
  unless rhs.isAppOfArity ``unsafeCast 3 do return
  let #[source, target, .bvar 0] := rhs.getAppArgs | return
  unless dom == source && !target.hasLooseBVars do return
  let .letE _ _ (.app fn (.bvar 0)) out _ := after.consumeMData | return
  let some callback := ctx.param? fn | return
  unless out.isAppOfArity ``unsafeCast 3 && out.getAppArgs == #[target, source, .bvar 0] do return
  element ctx f.getAppArgs source target (some callback.fvarId)

private abbrev Frame := Expr × LocalContext × LocalInstances × NameSet

private def scan (ctx : Context) (body : Expr) : M Unit := do
  let env ← getEnv
  let mut todo := [(body, ← getLCtx, ← getLocalInstances, ({} : NameSet))]
  while let (term, lctx, insts, path) :: rest := todo do
    todo ← withLCtx lctx insts <| Prod.snd <$> (forEachExpr (m := StateT (List Frame) M) term fun e => do
      liftM (inspect ctx e)
      if let some app ← matchMatcherApp? e then liftM (payloads ctx app)
      let .const n us := e.getAppFn | return
      let impl := Compiler.getImplementedBy? env n
      unless e.isApp && (impl.isSome || Compiler.hasInlineAttribute env n) do return
      let some info := env.find? (impl.getD n) | return
      unless info.isUnsafe && !path.contains info.name do return
      let some val := info.value? | return
      unless val.getNumHeadLambdas == e.getAppNumArgs do return
      let val := val.instantiateLevelParamsNoCache info.levelParams us
      let src := (val.beta e.getAppArgs, ← getLCtx, ← getLocalInstances, path.insert info.name)
      modify (src :: ·)).run rest

private def gather (d : Compiler.LCNF.Decl .pure) (info : ConstantInfo) : MetaM (Array SlotCast) := do
  let some val := info.value? | return #[]
  unless info.levelParams == d.levelParams && eqvTypes (← toLCNFType info.type) d.type do return #[]
  lambdaTelescope val fun xs body => do
    unless xs.size == d.params.size do return #[]
    return (← (scan ⟨d.params, xs⟩ body).run #[]).2

end SlotCasts

public def gatherSlotCasts (origins : Std.HashMap Name BaseOrigin) (base : BaseProgram) :
    CoreM (Std.HashMap Name (Array SlotCast)) := do
  let mut casts := {}
  for d in base.decls do
    let decl := d.decl
    unless (decl.value matches .code _) && d.refs.types.contains ``lcAny do continue
    let some origin := origins[decl.name]? | throwError "leaner: missing origin of `{decl.name}`"
    let some info := origin.env.find? decl.name | continue
    unless info.isUnsafe || (info.value?.any fun body =>
        (body.find? fun e => e.constName?.any fun n =>
          (Compiler.getImplementedBy? origin.env n).any fun k => Compiler.hasAlwaysInlineAttribute origin.env k).isSome) do
      continue
    let cs ← withEnv origin.env <| MetaM.run' <| withTransparency .all <| SlotCasts.gather decl info
    unless cs.isEmpty do casts := casts.insert decl.name cs
  return casts

end Hpl.Typed
