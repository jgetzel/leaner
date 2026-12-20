module

public import Hpl.Front.Typed.Extern
import Hpl.Front.PrimSym
import Std.Data.HashMap.AdditionalOperations
import Lean.Compiler.LCNF.InferType

public section

namespace Hpl.Typed

open Lean Compiler.LCNF Transport

inductive SiteKind where
  | param (join? : Option FVarId) (index : Nat) (binder : FVarId)
  | rhs (binder : FVarId) (value : Value) (call? : Option CallPlan)
  | argument (id : FVarId) (call : CallPlan) (position : Position) (field? : Option Field)
  | callee (binder callee : FVarId) (call : CallPlan)
  | tail (binder : FVarId) (call : CallPlan)
  | projection (induct : Name) (base : FVarId) (field : Field)
  | discr (induct : Name) (id : FVarId)
  | arm (discr binder : FVarId) (field : Field)
  | casesResult (discr : FVarId)
  | jumpResult (id : FVarId) (call : CallPlan)
  | ret (id : FVarId)

def SiteKind.describe : SiteKind → String
  | .param _ i x => s!"parameter {i} ({x.name})"
  | .rhs x _ _ => s!"binding {x.name}"
  | .argument x call p none =>
    match call.entryIndex? p.index with
    | some i => s!"argument {i} at {x.name}"
    | none => s!"boxed argument at source position {p.index} at {x.name}"
  | .argument x _ p (some f) => s!"argument {p.index} at {x.name}, field {f.ctor}[{f.index}]"
  | .callee x f _ => s!"callee {f.name} at {x.name}"
  | .tail x _ => s!"boxed application at {x.name}"
  | .projection _ x f => s!"projection {f.ctor}[{f.index}] on {x.name}"
  | .discr n x => s!"cases on {x.name} at {n}"
  | .arm _ x f => s!"arm field {f.ctor}[{f.index}] bound to {x.name}"
  | .casesResult x => s!"result of cases on {x.name}"
  | .jumpResult x _ => s!"jump to {x.name}"
  | .ret x => s!"return {x.name}"

structure ClearedSlot where
  private mk ::
  decl : Name
  array : FVarId
  writer : Name
  position : Position

structure Site where
  decl : Name
  owner : Name
  kind : SiteKind
  role : Role
  source : Endpoint
  target : Endpoint
  castFrom? : Option View
  fieldOwner? : Option View := none
  origin? : Option Provenance.Producer := none
  cleared? : Option ClearedSlot := none

def Site.imageCall? (site : Site) : Option CallPlan :=
  match site.kind with
  | .argument _ call _ none | .rhs _ _ (some call) | .tail _ call => some call
  | _ => none

private def SiteKind.sourceId? : SiteKind → Option FVarId
  | .argument _ _ p _ => match p.operand.arg with
    | .fvar x => some x
    | .erased | .type .. => none
  | .arm x .. | .rhs _ (.proj _ x ..) _ => some x
  | .ret x | .rhs x .. => some x
  | _ => none

private def SiteKind.accept (kind : SiteKind) (source target : Endpoint) (slot : SlotSource) (v : View) : Bool := Id.run do
  if source.convention != .native || !source.view.storage.isAny || !source.formal.isAny then return false
  match slot with
  | .param _ => return source.view.logical.isAny && (kind matches .arm .. | .rhs _ (.proj ..) _)
  | .field .. =>
    return source.view.logical.isAny && eqvTypes v.logical target.view.logical &&
      v.storage == target.view.storage && !v.logical.hasFVar
  | .element _ arrays callback =>
    unless source.view.logical.isAny && v == target.view do return false
    if let .argument _ call _ none := kind then
      if call.target matches .jump .. then
        return arrays.isSome && callback.isNone && target.convention == .native && target.formal == v.storage
    unless v.logical.isFVar && v.storage.isAny && target.formal.isAny do return false
    match kind, callback with
    | .ret _, none => return target.convention == .native
    | .argument _ call p none, some x =>
      let .boxed b := call.target | return false
      return b.fvarId == x && p.index == 0 && p.convention == .boxed && target.convention == .slot
    | _, _ => return false
  | .payload _ _ _ ctor field =>
    let .argument _ _ _ (some f) := kind | return false
    return v == target.view && target.formal.isAny && f.ctor == ctor && f.index == field &&
      f.runtimeCtor == ctor && f.runtimeIndex == field && f.formal.isAny &&
      (source.view.logical.isConstOf ``NonScalar || source.view.logical.isConstOf ``PNonScalar)

private def Site.field (site : Site) (facts : Facts) (e : Endpoint) (f : Field) : Except String Port := do
  let some parent := site.fieldOwner? | throw s!"missing owner for field {f.ctor}[{f.index}]"
  e.atField facts parent f

def Site.transportOrigin? (site : Site) (facts : Facts) : Option Provenance.Producer :=
  match site.kind with
  | .arm _ _ f | .rhs _ (.proj _ _ f _) _ => do
    let p ← site.origin?
    p.project? facts.types (← facts.nested?) (← site.fieldOwner?) f
  | _ => site.origin?

def Site.plan (site : Site) (facts : Facts) : Except String (Option Plan) := do
  if let some origin := site.origin? then
    unless origin.name == site.decl && site.kind.sourceId? == some origin.id do
      throw "cast provenance belongs to a different source"
  if let some clear := site.cleared? then
    let .argument id call p none := site.kind | throw "array placeholder outside an argument"
    let .named n _ := call.target | throw "indirect array placeholder"
    unless clear.decl == site.decl && clear.array == id && clear.writer == n && clear.position == p &&
        p.operand.castFrom? == some site.source.view && site.castFrom? == p.operand.castFrom? &&
        (call.nativeAt? facts site.target matches some (.slots _, _) | some (.arr .., _)) do
      throw "invalid array placeholder"
    return none
  match site.kind with
  | .argument _ call p _ =>
    if let some dynamic := call.tail?.bind (·.dynamic?) then
      if p.index >= dynamic.start then
        unless p.convention == .boxed && site.target.convention == .slot &&
            site.target.formal.isAny && site.castFrom?.isNone &&
            (site.role != .value || site.source.view == site.target.view) do
          throw s!"invalid boxed argument {p.index} on {dynamic.callee.logical}"
  | _ => pure ()
  if site.role == .value then
    let source ← match site.kind with
      | .arm _ _ f | .rhs _ (.proj _ _ f _) _ => site.field facts site.source f
      | _ => site.source.port facts
    let target ← match site.kind with
      | .argument _ _ _ (some f) => site.field facts site.target f
      | _ => site.target.port facts
    let resolved : Option (Native × Port × Port) := match site.kind with
      | .argument _ call _ none =>
        (call.nativeAt? facts target.endpoint).map fun (n, t) => (n, source, { target with endpoint := t })
      | .rhs _ _ (some call) | .tail _ call =>
        (call.nativeAt? facts source.endpoint).map fun (n, s) => (n, { source with endpoint := s }, target)
      | _ => none
    let (source, target) := (resolved.map Prod.snd).getD (source, target)
    let plan ← Transport.plan facts source target site.imageCall? site.castFrom? (site.transportOrigin? facts)
    return some { plan with native? := resolved.map Prod.fst }
  if site.castFrom?.isSome then throw "cast obligation on a non-value"
  if site.source.view.role != site.role && site.source.view.role != .erased && site.role != .erased then
    unless (site.kind matches .argument ..) && site.role == .void && site.target.view.role == .void &&
        site.source.view.isUnitLike facts.types do
      throw s!"unexpected non-value operand of type {site.source.view.logical}"
  return none

namespace Sites

private structure Write where
  name : Name
  result : View
  arrayArg : Nat
  index : FVarId
  valueArg : Nat

private def write? (n : Name) (app : Application) : Option Write := do
  guard (app.extra == 0 && app.residual.arity == 0)
  let row ← Prim.row? n
  let .arr .arr op := row.op | none
  guard (op matches .set | .uset | .set!)
  let roles := row.layout n
  guard (roles.length == app.args.size)
  let arrayArg ← roles.idxOf? .arr
  let arr ← app.args[arrayArg]?
  let idx ← (roles.idxOf? .idx).bind (app.args[·]?)
  let .fvar _ := arr.arg | none
  let .fvar i := idx.arg | none
  guard (arr.castFrom?.isNone && idx.castFrom?.isNone && arr.expected == app.result)
  return ⟨n, app.result, arrayArg, i, ← roles.idxOf? .val⟩

private def Write.sameSlot (a b : Write) : Bool :=
  a.name == b.name && a.result == b.result && a.index == b.index

private inductive Use where
  | overwrite (write : Write)
  | other

private abbrev Uses := FVarIdMap Use

private def Uses.record (uses : Uses) (x : FVarId) (use : Use) : Uses :=
  match uses.get? x, use with
  | none, _ => uses.insert x use
  | some .other, _ => uses
  | some (.overwrite a), .overwrite b =>
    if a.sameSlot b then uses else uses.insert x .other
  | some (.overwrite _), .other => uses.insert x .other

private def Uses.application (uses : Uses) (app : Application)
    (writeAt? : Nat → Option Write := fun _ => none) : Uses := Id.run do
  let mut uses := uses
  for op in app.args, i in [:app.args.size] do
    let .fvar x := op.arg | continue
    let use := ((writeAt? i).map Use.overwrite).getD .other
    uses := uses.record x use
  return uses

private def Uses.value (uses : Uses) : Value → Uses
  | .const n app _ _ =>
    let write := write? n app
    uses.application app fun i => write.filter (·.arrayArg == i)
  | .fvar f app => (uses.record f .other).application app
  | .quot _ app => uses.application app
  | .proj _ x .. | .alias x | .requireCast x .. => uses.record x .other
  | .erased | .lit _ => uses

private def Uses.jump (uses : Uses) (params : Array Binder) (app : Application) : Uses :=
  let forwarded := fun (i : Nat) => do
    let p ← params[i]?
    let op ← app.args[i]?
    let .fvar x := op.arg | none
    guard (p.role == .value && op.role == .value && op.castFrom?.isNone &&
      p.view.storage == op.formal && op.formal == op.expected.storage)
    return (p, x, op.expected)
  uses.application app fun i => do
    let (p, _, result) ← forwarded i
    let .overwrite w ← uses.get? p.fvarId | none
    guard (p.view == w.result)
    let j ← params.findIdx? (·.fvarId == w.index)
    let (_, index, _) ← forwarded j
    return { w with index, result }

private def Uses.collect (uses : Uses) (body : Body) (joins : FVarIdMap (Array Binder) := {}) : Uses := Id.run do
  match body with
  | .let _ v next => return (uses.value v).collect next joins
  | .fun _ _ _ inner next => return (uses.collect inner).collect next joins
  | .jp id sig inner next =>
    let uses := uses.collect inner joins
    return uses.collect next (joins.insert id sig.params)
  | .cases _ x _ alts _ =>
    let mut uses := uses.record x .other
    for ⟨(_, k), _h⟩ in alts.attach do
      uses := uses.collect k joins
    return uses
  | .jmp id app => return uses.jump ((joins.get? id).getD #[]) app
  | .ret x => return uses.record x .other
  | .unreach _ => return uses
termination_by sizeOf body
decreasing_by
  all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem _h; simp at *; omega)

private def Uses.permits (uses : Uses) (x : FVarId) (w : Write) : Bool :=
  match uses.get? x with
  | none => true
  | some (.overwrite other) => other.sameSlot w
  | some .other => false

private def clearedSlot? (types : TypeFacts) (decl : Name) (b : Binder) (n : Name) (app : Application)
    (uses : Thunk Uses) : Option ClearedSlot := do
  guard (app.args.any (·.castFrom?.isSome))
  let w ← write? n app
  let op ← app.args[w.valueArg]?
  let source ← op.castFrom?
  guard (!Provenance.forgets op.expected.logical source.logical)
  guard (source.isUnitLike types && b.view == w.result)
  guard (uses.get.permits b.fvarId w)
  return ⟨decl, b.fvarId, n, ⟨w.valueArg, op, .direct⟩⟩

private abbrev M := StateT (Array Site) (Except String)

private structure Context where
  types : TypeFacts
  intrinsics : Array BaseIntrinsic
  schemes : Std.HashMap Name Scheme
  externs : NameSet
  decl : Name
  owner : Name
  scope : Scope := {}
  closures : FVarIdMap ClosureKey := {}
  joins : FVarIdMap (Scheme × Option Endpoint) := {}
  producers : Provenance.Producers
  uses : Thunk Uses

private def Context.lookup (ctx : Context) (id : FVarId) : M Binder := do
  let some b := ctx.scope.get? id | throw s!"unbound operand {id.name}"
  return b

private def Context.emit (ctx : Context) (kind : SiteKind) (source target : Endpoint)
    (role : Role := target.view.role) (castFrom? : Option View := none) (fieldOwner? : Option View := none)
    (cleared? : Option ClearedSlot := none) : M Unit :=
  fun s => do
    let origin? := if source.view == target.view then none else kind.sourceId?.bind fun x =>
      ctx.producers.find? x (kind.accept source target)
    let site : Site := { decl := ctx.decl, owner := ctx.owner, kind, source, target, role,
                         castFrom?, fieldOwner?, origin?, cleared? }
    return ((), s.push site)

private def native (v : View) : Endpoint := ⟨v, v.storage, .native⟩

private def stored (field : Field) : Endpoint := ⟨field.view, field.formal, .native⟩

private def Context.enter (ctx : Context) (sig : Signature) (join? : Option FVarId) :
    M (Context × Endpoint) := do
  let outer : Scope := if join?.isSome then ctx.scope else { levelParams := sig.scheme.levelParams }
  let scope := sig.params.foldl (fun s b => s.insert b.fvarId b) outer
  let args := sig.params.map fun b => Arg.fvar (pu := .pure) b.fvarId
  let app ← sig.scheme.apply ctx.types scope (sig.scheme.levelParams.map mkLevelParam) args
  let some result := app.entryResult? | throw s!"unsaturated signature {sig.name}"
  unless app.extra == 0 && result.instantiated == sig.result do throw s!"invalid signature result {sig.name}"
  for op in app.args, b in sig.params, i in [:sig.params.size] do
    ctx.emit (.param join? i b.fvarId) ⟨op.expected, op.formal, .native⟩ (native b.view)
  return ({ ctx with scope }, ⟨sig.result, result.formal, .native⟩)

private def Context.convention (ctx : Context) (call : CallTarget) (form : CallForm)
    (index : Option Nat) : Convention :=
  match form, call with
  | .boxed, _ => .slot
  | .direct, .named n _ => if ctx.externs.contains n then .boundary n index else .native
  | _, _ => .native

private def Context.named (ctx : Context) (n : Name) : M CallTarget := do
  let some s := ctx.schemes[n]? | throw s!"missing scheme for {n}"
  return .named n s

private def Context.application (ctx : Context) (id : FVarId) (target : CallTarget)
    (app : Application) (cell? : Option Cell := none) (callee? : Option FVarId := none)
    (cleared? : Option ClearedSlot := none) : M (CallPlan × Endpoint) := do
  let call ← (target.check ctx.decl ctx.types ctx.scope app).mapError fun e => s!"application at {id.name}: {e}"
  if let some x := callee? then
    let v := (← ctx.lookup x).view
    ctx.emit (.callee id x call) (native v) ⟨v, v.storage, .slot⟩
  for p in call.positions do
    let op := p.operand
    let source ← match op.arg with
      | .fvar x => do pure (native (← ctx.lookup x).view)
      | .type .. | .erased => pure (native ⟨erasedExpr, erasedExpr⟩)
    let field? ← match cell?, target with
      | some c, .named _ s => do
        if p.index < s.numCtorParams then pure none else
          let some f := c.fields[p.index - s.numCtorParams]? | throw s!"missing field at argument {p.index}"
          pure (some f)
      | _, _ => pure none
    let dest : Endpoint := ⟨op.expected, op.formal, ctx.convention target p.convention (some p.index)⟩
    if field?.any (fun f => stored f != dest) then throw s!"field disagrees with argument {p.index} at {id.name}"
    ctx.emit (.argument id call p field?) source dest op.role op.castFrom? (field?.map fun _ => app.result)
      (cleared?.filter (·.position.index == p.index))
  if let some c := cell? then
    let .named n _ := target | throw s!"unnamed constructor at {id.name}"
    let some entry := call.entryResult? | throw s!"partial constructor at {id.name}"
    let ctor ← ctx.types.constructor n
    unless c.ctor == n && ctor.info.induct == c.induct && c.owner == entry.instantiated.logical.consumeMData &&
        app.args.size == ctor.info.numParams + ctor.info.numFields && call.form == .direct && call.tail?.isNone do
      throw s!"invalid constructor result for {n} at {id.name}"
    if c.runtime.fieldInfo.any (·.spillDepth > 0) then throw s!"unsupported spilled constructor {n}"
    return (call, native entry.instantiated)
  let some entry := call.entryResult? | return (call, native app.result)
  let result : Endpoint := ⟨entry.instantiated, entry.formal, ctx.convention target call.form none⟩
  let some tail := call.tail? | return (call, result)
  unless target matches .boxed _ do
    ctx.emit (.tail id call) result ⟨tail.callee, tail.callee.storage, .slot⟩
  return (call, ⟨tail.result, tail.result.storage, .slot⟩)

private def Context.value (ctx : Context) (b : Binder) (v : Value) : M (Option ClosureKey) := do
  let id := b.fvarId
  let bind (source : Endpoint) (castFrom? : Option View := none) :=
    ctx.emit (.rhs id v none) source (native b.view) b.role castFrom?
  let applyCall (target : CallTarget) (app : Application) (cell? : Option Cell) (callee? : Option FVarId) := do
    let cleared? := match target, cell? with
      | .named n _, none => clearedSlot? ctx.types ctx.decl b n app ctx.uses
      | _, _ => none
    let (call, result) ← ctx.application id target app cell? callee? cleared?
    ctx.emit (.rhs id v (some call)) result (native b.view)
    return if eqvTypes app.result.logical b.view.logical then call.partial? else none
  match v with
  | .lit value =>
    let t := InferType.Pure.inferLitValueType value
    bind (native ⟨t, ← ctx.types.storage t⟩)
  | .erased => bind (native ⟨erasedExpr, erasedExpr⟩)
  | .alias x =>
    bind (native (← ctx.lookup x).view)
    return ctx.closures.get? x
  | .requireCast x source target =>
    unless source == (← ctx.lookup x).view && target == b.view do throw s!"invalid cast at {id.name}"
    bind (native source) (some source)
  | .proj n x field none =>
    let major := native (← ctx.lookup x).view
    ctx.emit (.projection n x field) major major
    ctx.emit (.rhs id v none) (stored field) (native b.view) b.role (fieldOwner? := some major.view)
  | .const n app cell none =>
    if valueAnnotation n then
      let some entry := app.entryResult? | throw s!"partial application of annotation `{n}`"
      let #[ty, x] := app.args.take (app.args.size - app.extra) | throw s!"invalid arity of annotation `{n}`"
      unless ty.role == .type && x.role == .value && x.expected == entry.instantiated do
        throw s!"invalid argument of annotation `{n}`"
    return ← applyCall (← ctx.named n) app cell none
  | .quot kind app =>
    let some q := ctx.intrinsics.find? (·.kind == kind) | throw s!"missing intrinsic at {id.name}"
    return ← applyCall (← ctx.named q.info.name) app none none
  | .fvar f app =>
    let b ← ctx.lookup f
    let some key := ctx.closures.get? f | return ← applyCall (.boxed b) app none (some f)
    unless eqvTypes b.view.logical key.residual.type do throw s!"wrong residual type for {f.name}"
    return ← applyCall (.known key) app none (some f)
  | .proj _ _ _ (some _) | .const _ _ _ (some _) => throw s!"unlowered primitive at {id.name}"
  return none

private def refinedResult? (v : View) (result : Endpoint) : Option Endpoint := do
  guard (v.role == .value && result.view.role == .value)
  let annotation := v.logical.consumeMData
  let expected := result.view.logical.consumeMData
  guard (Provenance.forgets annotation expected ||
    annotation.isAny && annotation.getAppArgs.isEqv expected.getAppArgs Provenance.forgets)
  return result

private def walk (ctx : Context) (result : Endpoint) (body : Body) : M Unit := do
  match body with
  | .let b v next =>
    let closure? ← ctx.value b v
    let closures := match closure? with
      | some key => ctx.closures.insert b.fvarId key
      | none => ctx.closures
    walk { ctx with scope := ctx.scope.insert b.fvarId b, closures } result next
  | .fun id .. => throw s!"unlifted function {id.name}"
  | .jp id sig inner next =>
    let (branch, dest) ← ctx.enter sig (some id)
    let refined := refinedResult? dest.view result
    walk branch (refined.getD dest) inner
    walk { ctx with joins := ctx.joins.insert id (sig.scheme, refined) } result next
  | .jmp id app =>
    let some (s, refined) := ctx.joins.get? id | throw s!"unbound jump {id.name}"
    let (call, source) ← ctx.application id (.jump id s) app
    ctx.emit (.jumpResult id call) (refined.getD source) result
  | .cases n x v alts none =>
    let major := native (← ctx.lookup x).view
    ctx.emit (.discr n x) major major
    let branchResult := (refinedResult? v result).getD (native v)
    ctx.emit (.casesResult x) branchResult result
    for ⟨(arm?, inner), _h⟩ in alts.attach do
      let mut scope := ctx.scope
      if let some arm := arm? then
        unless arm.params.size == arm.cell.fields.size do throw s!"missing fields in arm {arm.cell.ctor}"
        for b in arm.params, f in arm.cell.fields do
          ctx.emit (.arm x b.fvarId f) (stored f) (native b.view) (fieldOwner? := some major.view)
          scope := scope.insert b.fvarId b
      walk { ctx with scope } branchResult inner
  | .cases _ x _ _ (some _) => throw s!"unlowered cases on {x.name}"
  | .ret x => ctx.emit (.ret x) (native (← ctx.lookup x).view) result
  | .unreach _ => pure ()
termination_by sizeOf body
decreasing_by
  all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem _h; simp at *; omega)

end Sites

structure SiteAnalysis where
  private mk ::
  program : LiftedProgram
  sitesOf : Name → Except String (Array Site)

def LiftedProgram.analyzeSites (p : LiftedProgram) (external : NameSet := {}) : Except String SiteAnalysis := do
  let mut owners : Std.HashMap Name Name := {}
  let mut externs := external
  let schemes := p.toProgram.schemes
  for entry in p.input.base.decls do
    owners := owners.insert entry.decl.name entry.owner
    if !entry.linked && entry.provider != .annotation &&
        ((entry.decl.value matches .extern _) || p.importedGlobal entry) then
      externs := externs.insert entry.decl.name
  for (n, root) in p.workerOrigins do
    let some owner := owners[root]? | throw s!"missing owner of {root}"
    owners := owners.insert n owner
  let summary := Provenance.summarize p
  let byName := p.bodies.map fun n body => do
    let some owner := owners[n]? | throw s!"missing owner of {n}"
    let some sig := p.signatures[n]? | throw s!"missing signature of {n}"
    let ctx : Sites.Context := {
      types := p.input.types, intrinsics := p.input.base.intrinsics, schemes, externs, decl := n, owner
      closures := p.captured.getD n {}, producers := summary.producers n
      uses := Thunk.mk fun _ => Sites.Uses.collect {} body }
    let run := do
      let (ctx, result) ← ctx.enter sig none
      Sites.walk ctx result body
    (run.run #[]).map Prod.snd |>.mapError fun e => s!"`{n}` in `{owner}`: {e}"
  return ⟨p, fun n => do
    let some sites := byName[n]? | throw s!"missing body of {n}"
    sites⟩

end Hpl.Typed
