module

public import Hpl.Front.Typed.Input
public import Hpl.Front.Typed.Types
public import Hpl.Front.Typed.Captures
public import Hpl.Front.Typed.Primitive
import Hpl.Front.Typed.Refine
import Hpl.Front.LcnfWalk
import Lean.Compiler.LCNF.InferType

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

structure Field where
  ctor : Name
  index : Nat
  view : View
  formal : Lean.Expr
  runtimeCtor : Name
  runtimeIndex : Nat
  location : CtorFieldInfo

structure Cell where
  ctor : Name
  induct : Name
  owner : Lean.Expr
  fields : Array Field
  runtime : CtorLayout
  trivial : Option TrivialStructureInfo
  impureTrivial : Option TrivialStructureInfo

inductive Value where
  | lit (v : LitValue)
  | erased
  | const (name : Name) (app : Application) (cell : Option Cell) (primitive : Option Primitive.ValuePlan)
  | alias (source : FVarId)
  | requireCast (x : FVarId) (source target : View)
  | quot (kind : BaseIntrinsicKind) (app : Application)
  | fvar (callee : FVarId) (app : Application)
  | proj (induct : Name) (base : FVarId) (field : Field) (primitive : Option Primitive.ValuePlan)

def Value.transfer (source target : Binder) : Value :=
  if source.role == target.role && eqvTypes source.view.logical target.view.logical &&
      eqvTypes source.view.storage target.view.storage then
    .alias source.fvarId
  else
    .requireCast source.fvarId source.view target.view

structure Arm where
  cell : Cell
  params : Array Binder

inductive Body where
  | «let» (binder : Binder) (value : Value) (next : Body)
  | jp (id : FVarId) (sig : Signature) (body next : Body)
  | «fun» (id : FVarId) (sig : Signature) (captures : Captures) (body next : Body)
  | jmp (id : FVarId) (app : Application)
  | cases (name : Name) (discr : FVarId) (result : View) (alts : Array (Option Arm × Body))
      (primitive : Option Primitive.CasesPlan)
  | ret (id : FVarId)
  | unreach (result : View)

structure Program where
  input : Input
  signatures : Std.HashMap Name Signature
  bodies : Std.HashMap Name Body
  specializations : Std.HashMap Name Name := {}
  slotCasts : Std.HashMap Name (Array SlotCast) := input.slotCasts

def TypeFacts.runtimeHead? (types : TypeFacts) (head : TypeHead) : Option TypeHead :=
  match head.implementation with
  | some impl => types.heads[impl]?
  | none => some head

def TypeFacts.selects (facts : TypeFacts) (owner : Lean.Expr) (n : Name) : Bool :=
  owner.isAppOf n || owner.getAppFn.constName?.any fun logical =>
    facts.heads[logical]?.any (·.implementation == some n)

def TypeFacts.cell (facts : TypeFacts) (ctorName : Name) (owner : Lean.Expr)
    (instances : Array Lean.Expr := #[]) : Except String Cell := do
  let c ← facts.constructor ctorName
  let n := c.info.induct
  let some head := facts.heads[n]? | throw s!"missing owner `{n}` for `{ctorName}`"
  let owner := owner.consumeMData
  let known := facts.selects owner n
  unless known || (← facts.storage owner).consumeMData.isAny do
    throw s!"cannot select constructor `{ctorName}` on `{owner}`"
  let args := if known then owner.getAppArgs else Array.replicate c.info.numParams anyExpr
  let us := if known then owner.getAppFn.constLevels! else []
  if known && us.length != c.info.levelParams.length then
    throw s!"malformed universe instantiation of `{owner}`"
  let tps ← c.fieldTypes us args instances
  let raw := getParamTypes c.type
  let physical ← match head.implementation with
    | none => pure c
    | some impl => do
      let some h := facts.runtimeHead? head | throw s!"missing implementation `{impl}` of `{n}`"
      let some k := h.ctors[c.info.cidx]? | throw s!"missing constructor {c.info.cidx} of `{impl}`"
      let r ← facts.constructor k
      unless k == ctorName ++ `_impl && r.info.numParams == c.info.numParams && r.info.numFields >= c.info.numFields do
        throw s!"`{impl}` does not mirror constructor `{ctorName}`"
      pure r
  let offset := physical.info.numFields - c.info.numFields
  let fields ← tps.mapIdxM fun i t => do
    let some declared := raw[c.info.numParams + i]? | throw s!"missing declared field {i} of `{ctorName}`"
    let t ← if !known && t.hasLevelParam then pure anyExpr else normalize t
    let some location := physical.layout.fieldInfo[offset+i]?
      | throw s!"missing physical field for `{ctorName}` field {i}"
    let formal ← facts.storage declared
    return { ctor := ctorName, index := i, view := ⟨t, ← facts.storage t⟩, formal, runtimeCtor := physical.info.name,
             runtimeIndex := offset+i, location : Field }
  return { ctor := ctorName, induct := n, owner,
           fields, runtime := physical.layout, trivial := head.trivial, impureTrivial := head.impureTrivial }

private structure Context where
  types : TypeFacts
  schemes : Std.HashMap Name Scheme
  captures : CapturePlan
  scope : Scope := {}
  functions : FVarIdMap Scheme := {}
  joins : FVarIdMap Scheme := {}

private def Context.bind (ctx : Context) (ps : Array Binder) : Context :=
  { ctx with scope := ps.foldl (fun s b => s.insert b.fvarId b) ctx.scope }

private def Context.get (ctx : Context) (id : FVarId) : Except String Binder := do
  let some b := ctx.scope.get? id | throw s!"unbound variable {id.name}"
  return b

private def Context.value (ctx : Context) (target : Binder) (v : LetValue .pure) : Except String Value := do
  match v with
  | .lit value => return .lit value
  | .erased => return .erased
  | .const n us args =>
    let some s := ctx.schemes[n]? | throw s!"no typed signature for `{n}`"
    let app ← (s.apply ctx.types ctx.scope us args).mapError fun m => s!"call to `{n}`: {m}"
    let cell ← if ctx.types.ctors.contains n && args.size >= s.arity then
      let instances := (app.args.extract s.numCtorParams s.arity).map Operand.substitution
      some <$> ctx.types.cell n app.result.logical instances
    else pure none
    return .const n app cell (← Primitive.value? v)
  | .fvar f args =>
    let b ← ctx.get f
    if args.isEmpty then return .transfer b target
    let s := (ctx.functions.get? f).getD b.scheme
    return .fvar f (← s.apply ctx.types ctx.scope [] args)
  | .proj n i x =>
    let some head := ctx.types.heads[n]? | throw s!"missing projection type `{n}`"
    let #[ctor] := head.ctors | throw s!"projection requires a structure, got `{n}`"
    let cell ← ctx.types.cell ctor (← ctx.get x).view.logical
    let some field := cell.fields[i]? | throw s!"invalid field {i} of `{n}`"
    return .proj n x field (← Primitive.value? v)

private def Context.bindLet (ctx : Context) (b : Binder) (value : Value) : Context := Id.run do
  let next := ctx.bind #[b]
  match value with
  | .alias id =>
    let some scheme := ctx.functions.get? id | return next
    return { next with functions := next.functions.insert b.fvarId scheme }
  | .const _ app _ _ | .fvar _ app =>
    if app.residual.arity > 0 && eqvTypes b.view.logical app.result.logical then
      return { next with functions := next.functions.insert b.fvarId app.residual }
    return next
  | _ => return next

private def bodyStep (ctx : Context) (_ : Compiler.LCNF.Code .pure)
    (fc : Lcnf.F (Context → Except String Body)) : Except String Body := do
  let storage := ctx.types.storage
  match fc with
  | .let d k =>
    let b ← letBinder storage ctx.scope d
    let value ← ctx.value b d.value
    return .let b value (← k (ctx.bindLet b value))
  | .jp d body k =>
    let sig ← localSignature storage ctx.scope d
    let inner ← body (ctx.bind sig.params)
    let next := { ctx with joins := ctx.joins.insert d.fvarId sig.scheme }
    return .jp d.fvarId sig inner (← k next)
  | .fun d body k =>
    let sig ← localSignature storage ctx.scope d
    let some captures := ctx.captures[d.fvarId]? | throw s!"missing captures for {d.fvarId.name}"
    let inner ← body { ctx.bind sig.params with joins := {} }
    let next := { ctx with functions := ctx.functions.insert d.fvarId sig.scheme }
    return .fun d.fvarId sig captures inner (← k (next.bind #[← funBinder storage ctx.scope d]))
  | .jmp id args =>
    let some sig := ctx.joins.get? id | throw s!"missing jump target {id.name}"
    return .jmp id (← sig.apply ctx.types ctx.scope [] args)
  | .cases c alts =>
    let discr ← ctx.get c.discr
    let arms ← alts.mapM fun (alt, body) => do
      match alt with
      | .default _ => return (none, ← body ctx)
      | .alt n ps _ =>
        let ctor ← ctx.types.constructor n
        unless ctor.info.induct == c.typeName do throw s!"arm `{n}` does not belong to `{c.typeName}`"
        unless ctor.info.numFields == ps.size do throw s!"wrong field count in arm `{n}`"
        let mut branch := ctx
        let mut params := #[]
        for p in ps do
          let b ← binder storage branch.scope p
          params := params.push b
          branch := branch.bind #[b]
        let instances := params.map fun b => if b.role == .type then mkFVar b.fvarId else anyExpr
        let cell ← ctx.types.cell n discr.view.logical instances
        return (some { cell, params : Arm }, ← body branch)
    return .cases c.typeName c.discr (← view storage ctx.scope c.resultType) arms (← Primitive.cases? c)
  | .ret id => return .ret id
  | .unreach t => return .unreach (← view storage ctx.scope t)

def Input.schemes (input : Input) : Std.HashMap Name Scheme := Id.run do
  let mut schemes : Std.HashMap Name Scheme := {}
  for entry in input.base.decls do
    let d := entry.decl
    schemes := schemes.insert d.name (Scheme.ofDecl d)
  for (_, c) in input.types.ctors do
    let cv := c.info
    schemes := schemes.insert cv.name {
      levelParams := cv.levelParams, type := c.type, arity := cv.numParams + cv.numFields, numCtorParams := cv.numParams }
  for q in input.base.intrinsics do
    schemes := schemes.insert q.info.name {
      levelParams := q.info.levelParams, type := q.baseType, arity := q.baseType.getForallArity }
  return schemes

def Program.schemes (p : Program) : Std.HashMap Name Scheme :=
  p.signatures.fold (fun m n sig => m.insertIfNew n sig.scheme) p.input.schemes

def prepareDecl (types : TypeFacts) (schemes : Std.HashMap Name Scheme) (d : Compiler.LCNF.Decl .pure) :
    Except String (Signature × Option Body) := do
  let sig ← signature types.storage d
  let .code c := d.value | return (sig, none)
  let ctx : Context := { types, schemes, captures := ← capturePlan d, scope := { levelParams := d.levelParams } }
  let body ← Lcnf.walk bodyStep (ctx.bind sig.params) c
  return (sig, some body)

structure Prepared where
  private mk ::
  program : Program
  templates : Std.HashMap Name (Compiler.LCNF.Decl .pure)

def prepare (input : Input) : Except String Prepared := do
  let schemes := input.schemes
  let safe := input.base.decls.foldl (init := ({} : NameSet)) fun names entry =>
    if entry.decl.safe && (entry.decl.value matches .code _) then names.insert entry.decl.name else names
  let mut templates : Std.HashMap Name (Compiler.LCNF.Decl .pure) := {}
  let mut signatures : Std.HashMap Name Signature := {}
  let mut bodies : Std.HashMap Name Body := {}
  for entry in input.base.decls do
    let d := Refine.locals input.types schemes safe entry.decl
    let (sig, body) ← (prepareDecl input.types schemes d).mapError fun e => s!"`{d.name}` in `{entry.owner}`: {e}"
    templates := templates.insert d.name d
    signatures := signatures.insert d.name sig
    if let some body := body then bodies := bodies.insert d.name body
  return ⟨{ input, signatures, bodies }, templates⟩

end Hpl.Typed
