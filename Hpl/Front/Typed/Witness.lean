module

public import Hpl.Front.Typed.Program
import Gear.Graph

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

structure ProjectionWitness where
  base : FVarId
  ctor : Name
  index : Nat

structure Witnesses where
  projections : Std.HashMap FVarId ProjectionWitness := {}
  joinParams : Std.HashMap FVarId Name := {}

namespace Witness

private def sameLocation : CtorFieldInfo → CtorFieldInfo → Bool
  | .erased, .erased | .void, .void => true
  | .object i t, .object j u => i == j && t == u
  | .usize i, .usize j => i == j
  | .scalar s i t, .scalar r j u | .spilled s i t, .spilled r j u => s == r && i == j && t == u
  | _, _ => false

private def sameField (a b : Field) : Bool :=
  a.ctor == b.ctor && a.index == b.index && a.view == b.view && a.formal == b.formal &&
  a.runtimeCtor == b.runtimeCtor && a.runtimeIndex == b.runtimeIndex && sameLocation a.location b.location

private def trivialKey (info : TrivialStructureInfo) := (info.ctorName, info.numParams, info.fieldIdx)

private def checkCell (actual expected : Cell) : Except String Unit := do
  unless actual.ctor == expected.ctor && actual.induct == expected.induct && actual.owner == expected.owner &&
      actual.trivial.map trivialKey == expected.trivial.map trivialKey &&
      actual.impureTrivial.map trivialKey == expected.impureTrivial.map trivialKey &&
      actual.runtime.ctorInfo == expected.runtime.ctorInfo &&
      actual.runtime.fieldInfo.isEqv expected.runtime.fieldInfo sameLocation &&
      actual.fields.isEqv expected.fields sameField do
    throw s!"invalid cell for `{expected.ctor}` on {expected.owner}"

private inductive Origin where
  | unknown
  | selected (ctor : Name)
  | param (id : Name)

private structure Summary where
  ctors : NameSet := {}
  unknown : Bool := false

private def Summary.unique? (s : Summary) : Option Name := do
  guard (!s.unknown)
  let [ctor] := s.ctors.toList | none
  return ctor

private abbrev Solutions := Std.HashMap Name Summary

private def Origin.resolve (solved : Solutions) : Origin → Summary
  | .unknown => { unknown := true }
  | .selected ctor => { ctors := {ctor} }
  | .param id => solved.getD id { unknown := true }

private abbrev Incoming := Std.HashMap Name (List Origin)

private def solve (edges : Incoming) : Solutions := Id.run do
  let deps : Gear.Graph Name := edges.fold (init := {}) fun g id inputs => g.insert id (inputs.filterMap fun
    | .param id => some id
    | _ => none)
  let mut solved : Solutions := {}
  for component in deps.sccs [] do
    let members := NameSet.ofList component
    let mut summary : Summary := {}
    for id in component do
      for input in edges.getD id [] do
        if let .param src := input then
          if members.contains src then continue
        let part := input.resolve solved
        summary := { ctors := summary.ctors.merge part.ctors, unknown := summary.unknown || part.unknown }
    if summary.ctors.isEmpty then summary := { summary with unknown := true }
    for id in component do solved := solved.insert id summary
  return solved

private structure Selection where
  base : FVarId
  induct : Name
  ctors : Array Name
  origin : Origin
  projection : Option (FVarId × Field) := none

private structure Flow where
  bound : Std.HashSet FVarId := {}
  incoming : Incoming := {}
  selections : Array Selection := #[]

private structure Context where
  types : TypeFacts
  scope : Scope := {}
  aliases : FVarIdMap FVarId := {}
  origins : FVarIdMap Origin := {}
  joins : FVarIdMap (Array Binder) := {}

private def Context.get (ctx : Context) (x : FVarId) : Except String Binder := do
  let some b := ctx.scope.get? x | throw s!"unbound constructor operand {x.name}"
  return b

private def Context.root (ctx : Context) (x : FVarId) : FVarId :=
  (ctx.aliases.get? x).getD x

private def Context.origin (ctx : Context) (x : FVarId) : Origin :=
  (ctx.origins.get? (ctx.root x)).getD .unknown

private def Context.branch (ctx : Context) (x : FVarId) (ctor : Name) : Context :=
  { ctx with origins := ctx.origins.insert (ctx.root x) (.selected ctor) }

private abbrev M := StateT Flow (Except String)

private def reserve (id : FVarId) : M Unit := do
  if (← get).bound.contains id then throw s!"duplicate binder {id.name}"
  modify fun s => { s with bound := s.bound.insert id }

private def Context.bind (ctx : Context) (bs : Array Binder) (join : Bool := false) : M Context :=
  bs.foldlM (init := ctx) fun c b => do
    let x := b.fvarId
    reserve x
    let origins := if join && b.role == .value then c.origins.insert x (.param x.name) else c.origins
    return { c with origins, scope := c.scope.insert x b }

private def Context.select (ctx : Context) (n : Name) (x : FVarId)
    (projection : Option (FVarId × Field) := none) : M (Expr × TypeHead) := do
  let owner := (← ctx.get x).view.logical.consumeMData
  let some head := ctx.types.heads[n]? | throw s!"missing type `{n}` for {x.name}"
  unless ctx.types.selects owner n do
    let fn := owner.getAppFn
    unless (fn.isFVar || fn.isAny || fn.isConstOf ``NonScalar || fn.isConstOf ``PNonScalar) &&
        (← ctx.types.storage owner).consumeMData.isAny do
      throw s!"cannot select `{n}` on {x.name} of type {owner}"
  let origin := ctx.origin x
  let some runtime := ctx.types.runtimeHead? head | throw s!"missing implementation of `{n}`"
  modify fun s => { s with selections := s.selections.push ⟨x, n, runtime.ctors, origin, projection⟩ }
  return (owner, runtime)

private def Context.define (ctx : Context) (b : Binder) (v : Value) : M Context := do
  let next ← ctx.bind #[b]
  match v with
  | .alias x =>
    unless Value.transfer (← ctx.get x) b matches .alias _ do
      throw s!"invalid alias {b.fvarId.name} of {x.name}"
    return { next with aliases := ctx.aliases.insert b.fvarId (ctx.root x) }
  | .const n app (some cell) _ =>
    let c ← ctx.types.constructor n
    unless app.args.size == c.info.numParams + c.info.numFields && app.extra == 0 && app.residual.arity == 0 do
      throw s!"invalid constructor application `{n}` at {b.fvarId.name}"
    let instances := (app.args.extract c.info.numParams).map Operand.substitution
    checkCell cell (← ctx.types.cell n app.result.logical instances)
    return next.branch b.fvarId cell.runtime.ctorInfo.name
  | .const n app none _ =>
    if let some c := ctx.types.ctors[n]? then
      if app.args.size >= c.info.numParams + c.info.numFields && (Primitive.contract? c.info.induct).isNone then
        throw s!"missing cell for constructor `{n}` at {b.fvarId.name}"
    return next
  | .proj n x field _ =>
    let (owner, _) ← ctx.select n x (some (b.fvarId, field))
    let cell ← ctx.types.cell field.ctor owner
    let some expected := cell.fields[field.index]? | throw s!"missing field {field.index} of `{field.ctor}`"
    unless cell.induct == n && sameField field expected do
      throw s!"invalid projection {field.index} of `{field.ctor}` on {x.name}"
    return next
  | _ => return next

private def Context.jump (ctx : Context) (id : FVarId) (app : Application) : M Unit := do
  let some params := ctx.joins.get? id | throw s!"unknown join {id.name}"
  unless params.size == app.args.size && app.extra == 0 && app.residual.arity == 0 do
    throw s!"invalid jump to {id.name}"
  for b in params, op in app.args do
    unless b.role == .value do continue
    let origin ← match op.arg with
      | .fvar x => do
        let source ← ctx.get x
        if source.role == .value && op.role == .value && op.castFrom?.isNone then pure (ctx.origin x)
        else pure Origin.unknown
      | _ => pure Origin.unknown
    let key := b.fvarId.name
    modify fun s => { s with incoming := s.incoming.insert key (origin :: s.incoming.getD key []) }

private def collect (ctx : Context) (body : Body) : M Unit := do
  match body with
  | .let b v k => collect (← ctx.define b v) k
  | .fun id .. => throw s!"unlifted function {id.name}"
  | .jp id sig inner k =>
    reserve id
    let ctx := { ctx with joins := ctx.joins.insert id sig.params }
    collect (← ctx.bind sig.params true) inner
    collect ctx k
  | .jmp id app => ctx.jump id app
  | .cases n x _ alts _ =>
    let (owner, runtime) ← ctx.select n x
    let names := alts.filterMap fun a => a.1.map (·.cell.runtime.ctorInfo.name)
    unless names.toList.eraseDups.length == names.size && alts.size <= names.size + 1 do
      throw s!"duplicate alternatives for `{n}` on {x.name}"
    let rest := runtime.ctors.filter (!names.contains ·)
    for a in alts.attach do
      let branch ← match a.val.1 with
        | some arm => do
          let ctor := arm.cell.ctor
          let actual := arm.cell.runtime.ctorInfo.name
          unless runtime.ctors.contains actual && arm.cell.induct == n && arm.params.size == arm.cell.fields.size do
            throw s!"invalid arm `{ctor}` of `{n}` on {x.name}"
          let instances := arm.params.map fun b => if b.role == .type then mkFVar b.fvarId else anyExpr
          checkCell arm.cell (← ctx.types.cell ctor owner instances)
          (ctx.branch x actual).bind arm.params
        | none => pure (if let [ctor] := rest.toList then ctx.branch x ctor else ctx)
      collect branch a.val.2
  | .ret .. | .unreach .. => pure ()
termination_by sizeOf body
decreasing_by
  all_goals first | decreasing_trivial | skip
  have h := Array.sizeOf_lt_of_mem a.property
  have hp : sizeOf a.val.2 < sizeOf a.val := by rcases a with ⟨⟨_, _⟩, _⟩; simp; omega
  simp; omega

private def check (flow : Flow) : Except String Witnesses := do
  let solved := solve flow.incoming
  let mut result : Witnesses := {}
  for (id, summary) in solved do
    if let some ctor := summary.unique? then
      result := { result with joinParams := result.joinParams.insert ⟨id⟩ ctor }
  for s in flow.selections do
    let summary := s.origin.resolve solved
    unless summary.ctors.toList.all s.ctors.contains do
      throw s!"constructor of {s.base.name} does not belong to `{s.induct}`"
    let some (id, field) := s.projection | continue
    let selected := if let #[ctor] := s.ctors then some ctor else summary.unique?
    unless selected == some field.runtimeCtor do
      throw s!"no witness for `{field.ctor}` field {field.index} on {s.base.name} at {id.name}"
    let witness := ⟨s.base, field.ctor, field.index⟩
    result := { result with projections := result.projections.insert id witness }
  return result

end Witness

def Body.witnesses (body : Body) (types : TypeFacts) (sig : Signature) : Except String Witnesses := do
  let ctx : Witness.Context := { types }
  let (_, flow) ← (do Witness.collect (← ctx.bind sig.params) body).run {}
  Witness.check flow

end Hpl.Typed
