module

public import Hpl.Front.Typed.Program
import Lean.Util.CollectFVars

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

namespace Primitive

structure Context where
  types : TypeFacts
  schemes : Std.HashMap Name Scheme
  scope : Scope := {}
  order : Array FVarId := #[]
  seed : Name

private def Context.bind (ctx : Context) (b : Binder) : Context :=
  { ctx with scope := ctx.scope.insert b.fvarId b, order := ctx.order.push b.fvarId }

private def Context.bindAll (ctx : Context) (bs : Array Binder) : Context :=
  bs.foldl Context.bind ctx

private def Context.get (ctx : Context) (id : FVarId) : Except String Binder := do
  let some b := ctx.scope.get? id | throw s!"unbound primitive input {id.name}"
  return b

private def Context.scheme (ctx : Context) (name : Name) : Except String Scheme := do
  let some s := ctx.schemes[name]? | throw s!"missing primitive signature for `{name}`"
  return s

private def Context.view (ctx : Context) (t : Expr) : Except String View :=
  Typed.view ctx.types.storage ctx.scope t

private def generated (n : Name) (v : View) : Binder :=
  ⟨⟨n⟩, n, v, v.role, false⟩

private def Context.fresh (ctx : Context) (v : View) : Binder :=
  generated (.num ctx.seed ctx.order.size) v

private structure Instance extends Inputs where
  levels? : Option (List Level)
  owner : Expr

private def Inputs.onMajor (inputs : Inputs) (ctx : Context) : Except String Instance := do
  let .fvar x ← inputs.resolve anyExpr .major | throw s!"missing major premise for `{inputs.typeName}`"
  let owner := (← ctx.get x).view.logical.consumeMData
  let some head := ctx.types.heads[inputs.typeName]? | throw s!"missing primitive owner `{inputs.typeName}`"
  if owner.isAppOf inputs.typeName then
    let levels := owner.getAppFn.constLevels!
    unless levels.length == head.levelParams.length do throw s!"invalid primitive universes in {owner}"
    return { inputs with owner, levels? := some levels }
  return { inputs with owner, levels? := if head.levelParams.isEmpty then some [] else none }

private def Instance.levels (inst : Instance) (fn : Name) : Except String (List Level) := do
  let some us := inst.levels? | throw s!"`{fn}` needs universes of `{inst.typeName}` at {inst.owner}"
  return us

private def Instance.arg (inst : Instance) (role : Role) : Except String (Arg .pure) :=
  inst.resolve inst.owner role

private def quotientRoles (kind : BaseIntrinsicKind) : Array Role :=
  #[.parameter 0, .parameter 1, quotientPayload kind]

private def Recipe.roles : Recipe → Array Role
  | .input r => #[r]
  | .quot kind => quotientRoles kind
  | .erased | .nat _ => #[]
  | .call _ args => args.attach.flatMap fun a => a.val.roles
  | .delay _ body => body.roles
  | .eta _ missing body => body.roles.filter (!missing.contains ·)
  | .apply body args => body.roles ++ args
decreasing_by
  all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem a.property; simp; omega)

private def captures (ctx : Context) (inst : Instance) (r : Recipe) (type : Expr) :
    Except String Captures := do
  let mut refs := collectFVars {} type
  for role in r.roles do
    refs := collectFVars refs (← inst.arg role).toExpr
  let mut types := #[]
  let mut values := #[]
  for id in ctx.order.reverse do
    unless refs.fvarSet.contains id do continue
    let b ← ctx.get id
    refs := collectFVars refs b.view.logical
    if b.role == .type then types := types.push id else values := values.push id
  unless types.size + values.size == refs.fvarSet.size do
    throw "primitive closure refers to an out-of-scope variable"
  return ⟨types.reverse, values.reverse⟩

private structure Builder where
  ctx : Context
  wrap : Body → Body := id

private abbrev M := StateT Builder (Except String)

private def emit (b : Binder) (wrap : Body → Body) : M Unit := do
  if (← get).ctx.scope.contains b.fvarId then throw s!"duplicate primitive binder {b.fvarId.name}"
  modify fun s => { ctx := s.ctx.bind b, wrap := s.wrap ∘ wrap }

private def assign (b : Binder) (x : FVarId) : M Unit := do
  let a ← (← get).ctx.get x
  emit b (.let b (.transfer a b))

private def produce (v : View) (value : Value) (target : Option Binder) : M (Arg .pure) := do
  let b := (target.filter (·.view == v)).getD ((← get).ctx.fresh v)
  emit b (.let b value)
  if let some out := target then
    if b.fvarId != out.fvarId then assign out b.fvarId
    return .fvar out.fvarId
  return .fvar b.fvarId

private def SlotResult.apply (slot : SlotResult) (levels : List Level) (arg : Expr) : Expr :=
  match slot with
  | .element => arg
  | .container n .. => mkApp (mkConst n levels) arg

def applyGetter (types : TypeFacts) (scope : Scope) (owner fn : Name) (scheme : Scheme)
    (args : Array (Arg .pure)) : Except String Application := do
  let some (getter, slot) := (contract? owner).bind (·.slotGetter?)
    | throw s!"no uniform slot contract for `{owner}`"
  unless getter == fn do throw s!"`{fn}` is not the uniform getter of `{owner}`"
  let #[.type arg, .fvar x] := args | throw s!"expected an opaque `{owner}` getter application"
  let some b := scope.get? x | throw s!"unbound `{owner}` major {x.name}"
  unless arg == anyExpr && b.role == .value && isOpaqueMajor b.view.logical.consumeMData &&
      b.view.storage.consumeMData.isAny do
    throw s!"expected a uniform slot at {x.name}, got {b.view.logical}"
  let [param] := scheme.levelParams | throw s!"expected one universe on `{fn}`"
  let u := mkLevelParam param
  let .forallE _ kind rest _ := scheme.type.consumeMData | throw s!"missing type parameter on `{fn}`"
  let .forallE _ domain result _ := rest.consumeMData | throw s!"missing major on `{fn}`"
  let expected := slot.apply [u] (mkBVar 1)
  unless types.heads[owner]?.any (·.levelParams.length == 1) do
    throw s!"expected one universe on `{owner}`"
  unless scheme.arity == 2 && scheme.numCtorParams == 0 && scheme.formal?.isNone &&
      kind.consumeMData == mkSort (mkLevelSucc u) &&
      domain.consumeMData == mkApp (mkConst owner [u]) (mkBVar 0) && result.consumeMData == expected do
    throw s!"incompatible uniform slot signature for `{fn}`: {scheme.type}"
  let major ← types.storage (domain.instantiate1 anyExpr)
  let output ← types.storage (result.instantiateRev #[anyExpr, anyExpr])
  unless major.consumeMData == mkApp (mkConst owner) anyExpr && output.consumeMData == slot.apply [] anyExpr do
    throw s!"incompatible uniform slot storage for `{fn}`: {major} → {output}"
  let unknown : View := ⟨anyExpr, anyExpr⟩
  let typeArg : Operand := ⟨.type anyExpr, .type, unknown, erasedExpr, none⟩
  let valueArg : Operand := ⟨.fvar x, .value, unknown, major, some b.view⟩
  return { levels := .ofMajor 1 owner scheme, args := #[typeArg, valueArg], result := unknown
           residual := { type := anyExpr, arity := 0 }, extra := 0, entryResult? := some ⟨unknown, output⟩ }

private def atom (inst : Instance) (r : Recipe) (target : Option Binder := none) : M (Arg .pure) := do
  match r with
  | .nat n => produce (← (← get).ctx.view (mkConst ``Nat)) (.lit (.nat n)) target
  | .call fn args =>
    let args ← args.attach.mapM fun a => atom inst a.val none
    let ctx := (← get).ctx
    let scheme ← ctx.scheme fn
    unless scheme.arity == args.size do
      throw s!"primitive helper `{fn}` expects {scheme.arity} arguments, got {args.size}"
    let app ← (match inst.levels? with
      | some us => scheme.apply ctx.types ctx.scope us args
      | none => applyGetter ctx.types ctx.scope inst.typeName fn scheme args).mapError fun e =>
        s!"primitive helper `{fn}` at {inst.owner}: {e}"
    if let some b := target then
      unless compatible app.result.logical b.view.logical do
        throw s!"primitive helper `{fn}` returns {app.result.logical}, expected {b.view.logical}"
    produce app.result (.const fn app none none) target
  | .quot kind =>
    let ctx := (← get).ctx
    let fn := match kind with
      | .quotMk => ``Quot.mk
      | .quotInv => ``Quot.lcInv
    let scheme ← ctx.scheme fn
    let args ← (quotientRoles kind).mapM fun role => do inst.arg role
    unless scheme.arity == args.size do throw s!"invalid quotient signature for `{fn}`"
    let app ← scheme.apply ctx.types ctx.scope (← inst.levels fn) args
    produce app.result (.quot kind app) target
  | .input role =>
    let arg ← inst.arg role
    if let some b := target then
      match arg with
      | .fvar x => assign b x
      | .erased | .type .. => emit b (.let b .erased)
    return arg
  | .erased =>
    if let some b := target then emit b (.let b .erased)
    return .erased
  | .eta .. | .delay .. | .apply .. => throw "expected an atomic primitive operand"
termination_by sizeOf r
decreasing_by have := Array.sizeOf_lt_of_mem a.property; simp; omega

private def closure (inst : Instance) (r : Recipe) (b : Binder) (scheme : Scheme)
    (body : Array Binder → Binder → M Unit) : M Unit := do
  let ctx := (← get).ctx
  let free ← captures ctx inst r b.view.logical
  let mut inner := { ctx with seed := b.fvarId.name ++ `body }
  let mut params := #[]
  let mut t := b.view.logical
  for _ in [:scheme.arity] do
    let .forallE name d rest _ := t.consumeMData | throw s!"expected function type, got {t}"
    let p := { inner.fresh (← inner.view d) with binderName := name }
    params := params.push p
    inner := inner.bind p
    t ← normalize (rest.instantiate1 (if p.role == .type then mkFVar p.fvarId else anyExpr))
  let result ← inner.view t
  let sig : Signature := {
    name := b.binderName, scheme, params, result
    safe := false, recursive := false, inlineAttr? := none }
  let out := generated (inner.seed ++ `result) result
  let (_, built) ← (body params out).run { ctx := inner }
  emit b (.fun b.fvarId sig free (built.wrap (.ret out.fvarId)))

private def bindRecipe (inst : Instance) (r : Recipe) (b : Binder) : M Unit := do
  match r with
  | .eta source missing body =>
    let ctx := (← get).ctx
    let sourceScheme ← ctx.scheme source
    let app ← sourceScheme.apply ctx.types ctx.scope (← inst.levels source) (inst.args.map Prod.snd)
    let arity := app.residual.arity
    closure inst r b app.residual fun ps out => do
      let args := inst.args ++ missing.zip (ps.map fun p => .fvar p.fvarId)
      let inst := { inst with args }
      if arity == missing.size then
        bindRecipe inst body out
      else if let .delay domain force := body then
        let #[unit] := ps.extract missing.size | throw s!"invalid delayed arity for `{source}`"
        unless compatible domain unit.view.logical do throw s!"invalid delayed domain for `{source}`"
        bindRecipe inst force out
      else
        throw s!"primitive `{source}` expects {missing.size} more operands, got residual arity {arity}"
  | .delay domain body =>
    let .forallE _ d _ _ := b.view.logical.consumeMData | throw s!"expected delayed function, got {b.view.logical}"
    unless compatible domain d do throw s!"expected delayed domain {domain}, got {d}"
    closure inst r b { b.scheme with arity := 1 } fun _ out => bindRecipe inst body out
  | .apply .. => throw "missing result type for overapplied primitive"
  | _ => discard (atom inst r b)

private def bindResult (inst : Instance) (r : Recipe) (v : View) (target : Binder) : M Unit := do
  let head := if target.view == v then target else generated (target.fvarId.name ++ `source) v
  bindRecipe inst r head
  if head.fvarId != target.fvarId then assign target head.fvarId

private def applyRecipe (inst : Instance) (fn : Name) (r : Recipe) (tail : Array Role)
    (target : Binder) : M Unit := do
  let ctx := (← get).ctx
  if tail.isEmpty then throw s!"missing arguments to primitive result of `{fn}`"
  let scheme ← ctx.scheme fn
  let args := (inst.args.extract 0 (inst.args.size - tail.size)).map Prod.snd
  let app ← scheme.apply ctx.types ctx.scope (← inst.levels fn) args
  let f := generated (ctx.seed ++ `callee) app.result
  bindRecipe inst r f
  let ctx := (← get).ctx
  let residual := if r matches .delay .. then { f.scheme with arity := 1 } else f.scheme
  let args ← tail.mapM fun role => do inst.arg role
  let call ← residual.apply ctx.types ctx.scope [] args
  discard (produce call.result (.fvar f.fvarId call) target)

private def build (ctx : Context) (m : M Unit) (next : Body) : Except String Body := do
  let (_, built) ← m.run { ctx }
  return built.wrap next

def lowerValue (ctx : Context) (target : Binder) (value : Value) (next : Body) : Except String Body := do
  match value with
  | .const name app _ (some p) =>
    let .known us := app.levels | throw s!"missing explicit universes on primitive `{name}`"
    let inst : Instance := { p.toInputs with owner := anyExpr, levels? := some us }
    match p.value with
    | .apply r tail => build ctx (applyRecipe inst name r tail target) next
    | r => build ctx (bindResult inst r app.result target) next
  | .proj _ _ field (some p) =>
    let inst ← p.toInputs.onMajor ctx
    build ctx (bindResult inst p.value field.view target) next
  | _ => return .let target value next

private def lowerArm (ctx : Context) (inst : Instance) (ctor : Constructor) (arm : Arm)
    (body : Body) : Except String Body := do
  unless arm.cell.ctor == ctor.name && arm.params.size == ctor.fields.size &&
      arm.cell.fields.size == ctor.fields.size do
    throw s!"invalid fields for primitive arm `{ctor.name}`"
  build ctx (do
    for h : i in [:ctor.fields.size] do
      let some p := arm.params[i]? | throw s!"missing primitive parameter {i}"
      let some field := arm.cell.fields[i]? | throw s!"missing primitive field {i}"
      bindResult inst ctor.fields[i].read field.view p) body

def CasesPlan.lower (plan : CasesPlan) (ctx : Context) (result : View)
    (alts : Array (Option Arm × Body)) : Except String Body := do
  let inst ← plan.toInputs.onMajor ctx
  unless alts.size == plan.arms.size do throw s!"mismatched alternatives for primitive `{plan.typeName}`"
  let mut arms := #[]
  for h : i in [:alts.size] do
    let (arm, body) := alts[i]
    let some ctor := plan.arms[i]? | throw s!"missing alternative {i}"
    match arm, ctor with
    | none, none => arms := arms.push (none, body)
    | some a, some c =>
      let body ← lowerArm { ctx with seed := .num ctx.seed i } inst c a body
      if let some tag := c.branch? then
        let name := if tag then ``Bool.true else ``Bool.false
        let cell ← ctx.types.cell name (mkConst ``Bool)
        arms := arms.push (some { cell, params := #[] : Arm }, body)
      else
        arms := arms.push (none, body)
    | _, _ => throw s!"mismatched alternative {i} for primitive `{plan.typeName}`"
  if let some test := plan.test? then
    let b := generated (ctx.seed ++ `test) (← ctx.view (mkConst ``Bool))
    let check : M Unit := do
      let .fvar x ← atom inst test | throw "expected primitive test result"
      let t := (← (← get).ctx.get x).view.logical.consumeMData
      if t.isConstOf ``Bool then return ← assign b x
      unless t.isAppOfArity ``Decidable 1 do
        throw s!"primitive test for `{plan.typeName}` returns {t}"
      let some info := ctx.types.heads[``Decidable]?.bind (·.trivial)
        | throw "missing trivial representation for Decidable"
      let cell ← ctx.types.cell info.ctorName t
      let some field := cell.fields[info.fieldIdx]? | throw "missing decision field"
      unless cell.owner == t && field.view == b.view do
        throw s!"invalid decision field in {t}"
      emit b (.let b (.proj ``Decidable x field none))
    build ctx check (.cases ``Bool b.fvarId result arms none)
  else
    let #[(none, body)] := arms | throw s!"invalid primitive elimination for `{plan.typeName}`"
    return body

private def lowerBody (ctx : Context) (body : Body) : StateT Nat (Except String) Body := do
  match body with
  | .let b v k =>
    let k ← lowerBody (ctx.bind b) k
    let seed := b.fvarId.name ++ `primitive
    lowerValue { ctx with seed } b v k
  | .jp id sig body k =>
    return .jp id sig (← lowerBody (ctx.bindAll sig.params) body) (← lowerBody ctx k)
  | .fun id sig free body k =>
    let inner ← lowerBody (ctx.bindAll sig.params) body
    let v ← ctx.view sig.scheme.type
    let next := ctx.bind ⟨id, sig.name, v, v.role, false⟩
    return .fun id sig free inner (← lowerBody next k)
  | .cases n x result alts plan =>
    let alts ← alts.attach.mapM fun a => do
      let inner := match a.val.1 with
        | none => ctx
        | some arm => ctx.bindAll arm.params
      return (a.val.1, ← lowerBody inner a.val.2)
    let some plan := plan | return .cases n x result alts none
    let i ← modifyGet fun i => (i, i + 1)
    plan.lower { ctx with seed := .num ctx.seed i } result alts
  | .jmp .. | .ret .. | .unreach .. => return body
termination_by sizeOf body
decreasing_by
  all_goals first | decreasing_trivial | skip
  have h := Array.sizeOf_lt_of_mem a.property
  have hp : sizeOf a.val.2 < sizeOf a.val := by rcases a with ⟨⟨_, _⟩, _⟩; simp; omega
  simp; omega

end Primitive

structure PrimitivesLowered where
  private mk ::
  program : Program

def Program.lowerPrimitives (program : Program) : Except String PrimitivesLowered := do
  let schemes := program.schemes
  let ctx : Primitive.Context := { types := program.input.types, schemes, seed := `_hplPrimitiveCases }
  let mut bodies := program.bodies
  for n in program.bodies.keys.mergeSort Name.quickLt do
    let some body := bodies[n]? | continue
    let some sig := program.signatures[n]? | throw s!"missing signature for `{n}`"
    let ctx := { ctx with scope := { levelParams := sig.scheme.levelParams } }
    let body ← ((Primitive.lowerBody (ctx.bindAll sig.params) body).run' 0).mapError fun e => s!"`{n}`: {e}"
    bodies := bodies.insert n body
  return ⟨{ program with bodies }⟩

end Hpl.Typed
