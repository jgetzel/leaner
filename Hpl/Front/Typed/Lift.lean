module

public import Hpl.Front.Typed.Closure
import Lean.Compiler.LCNF.InferType
import Gear.Graph

namespace Hpl.Typed

open Lean Compiler.LCNF

deriving instance BEq for TrivialStructureInfo, CtorFieldInfo, CtorLayout,
  Primitive.Recipe, Primitive.Field, Primitive.Constructor, Primitive.Inputs, Primitive.ValuePlan,
  Primitive.CasesPlan, Field, Cell, Value, Arm, Body

public section

structure LiftedProgram extends Program where
  liftedRoots : Std.HashMap Name Name
  captured : Std.HashMap Name (FVarIdMap ClosureKey)
  dependencies : Std.HashMap Name (List Name)
  sccs : Array (List Name)
  internalConstants : NameSet := {}

def LiftedProgram.importedGlobal (p : LiftedProgram) (d : BaseDecl) : Bool :=
  d.importedGlobal p.input.base.moduleName && !p.internalConstants.contains d.decl.name

def LiftedProgram.workerOrigins (p : LiftedProgram) : Std.HashMap Name Name :=
  p.liftedRoots.fold (fun m n root => m.insert n (p.specializations.getD root root)) p.specializations

def LiftedProgram.noinline (p : LiftedProgram) (n source : Name) : Bool :=
  p.signatures[n]?.any (·.inlineAttr? == some .noinline) || p.input.abi[source]?.any AbiEntry.noinline

def LiftedProgram.internalWorkers (p : LiftedProgram) : NameSet := Id.run do
  let workers := p.workerOrigins
  let mut internal : NameSet := {}
  for (n, sig) in p.signatures do
    let body := p.bodies.contains n
    let abi? := p.input.abi[n]?
    let worker := body && match abi? with
      | none => workers.contains n
      | some a => (!sig.params.isEmpty || p.internalConstants.contains n) && !a.exportsBody
    if worker then internal := internal.insert n
  return internal

def LiftedProgram.group (p : Program) (liftedRoots : Std.HashMap Name Name)
    (captured : Std.HashMap Name (FVarIdMap ClosureKey)) (dependencies : Std.HashMap Name (List Name)) (nodes : List Name) :
    LiftedProgram := Id.run do
  let sccs := (Gear.Graph.sccs dependencies nodes).map (·.mergeSort Name.quickLt)
  let mut signatures := p.signatures
  for component in sccs do
    let recursive := Gear.Graph.cyclic dependencies component
    for n in component do
      signatures := signatures.modify n fun sig => { sig with recursive }
  return { p with signatures, liftedRoots, captured, dependencies, sccs }

namespace Lift

private structure State where
  program : Program
  implementations : Std.HashMap Name Name
  liftedRoots : Std.HashMap Name Name := {}
  variants : Std.HashMap (Name × FVarId) (List Name) := {}
  captured : Std.HashMap Name (FVarIdMap ClosureKey) := {}
  schemes : Std.HashMap Name Scheme
  dependencies : Std.HashMap Name NameSet := {}
  seen : Std.HashSet FVarId := {}
  escapes : Std.HashSet FVarId := {}

private abbrev M := StateT State (Except String)

private structure Worker where
  name : Name
  scheme : Scheme
  captures : Captures

private structure Context where
  root : Signature
  parent : Name
  types : TypeFacts
  vars : Std.HashMap FVarId (Binder × FVarId) := {}
  scope : Scope := {}
  functions : Std.HashMap FVarId Worker := {}
  closures : FVarIdMap ClosureKey := {}
  joins : Std.HashMap FVarId Scheme := {}

private def reserve (x : FVarId) : M Unit := do
  if (← get).seen.contains x then throw s!"duplicate binder {x.name} during lifting"
  modify fun s => { s with seen := s.seen.insert x }

private def Context.refer (ctx : Context) (ns : Array Name) : M Unit := do
  modify fun s =>
    let refs := ns.foldl (·.insert ·) (s.dependencies.getD ctx.parent {})
    { s with dependencies := s.dependencies.insert ctx.parent refs }

private def Context.lookup (ctx : Context) (x : FVarId) : M (Binder × FVarId) := do
  let some binding := ctx.vars[x]? | throw s!"unbound variable {x.name} in `{ctx.parent}`"
  if ctx.functions.contains x then modify fun s => { s with escapes := s.escapes.insert x }
  return binding

private def Context.expr (ctx : Context) (e : Expr) : M Expr := do
  if !e.hasFVar then return e
  if e.hasAnyFVar (fun x => !ctx.vars[x]?.any (·.1.role == .type)) then
    throw s!"unbound type variable in {e} in `{ctx.parent}`"
  return e.replace fun
    | .fvar x => ctx.vars[x]?.map (mkFVar ·.2)
    | _ => none

private def Context.view (ctx : Context) (v : View) : M View := do
  return ⟨← ctx.expr v.logical, ← ctx.expr v.storage⟩

private def Context.bind (ctx : Context) (b : Binder) (id : FVarId) : M (Context × Binder) := do
  reserve id
  if ctx.vars.contains b.fvarId then throw s!"duplicate capture {b.fvarId.name}"
  let out := { b with fvarId := id, view := ← ctx.view b.view }
  return ({ ctx with vars := ctx.vars.insert b.fvarId (b, id), scope := ctx.scope.insert id out }, out)

private def Context.params (ctx : Context) (bs : Array Binder) : M (Context × Array Binder) :=
  bs.foldlM (init := (ctx, #[])) fun (ctx, ps) b => do
    let (ctx, b) ← ctx.bind b b.fvarId
    return (ctx, ps.push b)

private def Context.arg (ctx : Context) : Arg .pure → M (Arg .pure)
  | .type t => do return .type (← ctx.expr t)
  | .fvar x => do return .fvar (← ctx.lookup x).2
  | .erased => pure .erased

private def Context.scheme (ctx : Context) (s : Scheme) : M Scheme := do
  return { s with type := ← ctx.expr s.type, formal? := ← s.formal?.mapM ctx.expr }

private def Context.application (ctx : Context) (app : Application) : M Application := do
  let args ← app.args.mapM fun op => do
    return { op with
      arg := ← ctx.arg op.arg, expected := ← ctx.view op.expected
      formal := ← ctx.expr op.formal, castFrom? := ← op.castFrom?.mapM ctx.view }
  let dynamic? ← app.dynamic?.mapM fun d => do return { d with callee := ← ctx.view d.callee }
  let entryResult? ← app.entryResult?.mapM fun r => do
    return { instantiated := ← ctx.view r.instantiated, formal := ← ctx.expr r.formal : EntryResult }
  return { app with args, dynamic?, entryResult?, result := ← ctx.view app.result, residual := ← ctx.scheme app.residual }

private def Context.field (ctx : Context) (field : Field) : M Field := do
  return { field with view := ← ctx.view field.view, formal := ← ctx.expr field.formal }

private def Context.cell (ctx : Context) (cell : Cell) : M Cell := do
  return { cell with owner := ← ctx.expr cell.owner, fields := ← cell.fields.mapM ctx.field }

private def Context.inputs (ctx : Context) (inputs : Primitive.Inputs) : M Primitive.Inputs := do
  return { inputs with args := ← inputs.args.mapM fun (r, a) => do return (r, ← ctx.arg a) }

private def Context.primitive (ctx : Context) (p : Primitive.ValuePlan) : M Primitive.ValuePlan := do
  ctx.refer p.refs
  return { p with toInputs := ← ctx.inputs p.toInputs }

private def captured (c : Captures) := c.types ++ c.values

private def Context.apply (ctx : Context) (worker : Worker) (args : Array Operand) : M Application := do
  let env ← (captured worker.captures).mapM fun x => ctx.arg (.fvar x)
  let args ← args.mapM fun op => ctx.arg op.arg
  let scheme := worker.scheme
  scheme.apply ctx.types ctx.scope (scheme.levelParams.map mkLevelParam) (env ++ args)

private def Context.value (ctx : Context) : Value → M Value
  | .lit v => pure (.lit v)
  | .erased => pure .erased
  | .alias x => do return .alias (← ctx.lookup x).2
  | .requireCast x source target => do
    return .requireCast (← ctx.lookup x).2 (← ctx.view source) (← ctx.view target)
  | .quot kind app => do return .quot kind (← ctx.application app)
  | .proj n x f p => do return .proj n (← ctx.lookup x).2 (← ctx.field f) (← p.mapM ctx.primitive)
  | .const n app cell p => do
    let n := (← get).implementations.getD n n
    ctx.refer #[n]
    return .const n (← ctx.application app) (← cell.mapM ctx.cell) (← p.mapM ctx.primitive)
  | .fvar x app => do
    if let some worker := ctx.functions[x]? then
      ctx.refer #[worker.name]
      return .const worker.name (← ctx.apply worker app.args) none none
    let (_, id) ← ctx.lookup x
    if let some key := ctx.closures.get? id then
      let args ← app.args.mapM fun op => ctx.arg op.arg
      return .fvar id (← key.residual.apply ctx.types ctx.scope [] args)
    return .fvar id (← ctx.application app)

private def Context.bindClosure (ctx : Context) (b : Binder) (v : Value) : M Context := do
  let check (target : CallTarget) (app : Application) : M (Option ClosureKey) := do
    let types := (← get).program.input.types
    return (← target.check ctx.parent types ctx.scope app).partial?
  let closure? ← match v with
    | .alias x => pure (ctx.closures.get? x)
    | .const n app .. => do
      if app.residual.arity == 0 then return ctx
      let some scheme := (← get).schemes[n]? | throw s!"missing scheme for closure `{n}`"
      check (.named n scheme) app
    | .fvar x app => do
      if app.residual.arity == 0 then return ctx
      let some k := ctx.closures.get? x | throw s!"missing partial application for {x.name}"
      check (.known k) app
    | _ => return ctx
  let some k := closure? | return ctx
  unless eqvTypes b.view.logical k.residual.type do return ctx
  return { ctx with closures := ctx.closures.insert b.fvarId k }

private def abstractParams (ps : Array Binder) (type : Expr) : Expr := Id.run do
  let xs := ps.map fun b => mkFVar b.fvarId
  let mut t := type.abstract xs
  for i in [:ps.size] do
    let j := ps.size - 1 - i
    let b := ps[j]!
    t := mkForall b.binderName .default (b.view.logical.abstractRange j xs) t
  return t

private def validateLocal (id : FVarId) (sig : Signature) : M Unit := do
  unless sig.params.size == sig.scheme.arity && sig.scheme.levelParams.isEmpty && sig.scheme.numCtorParams == 0 do
    throw s!"invalid local signature for {id.name}"

private def Context.enter (ctx : Context) (sig : Signature) : M (Context × Signature) := do
  let scheme ← ctx.scheme sig.scheme
  let (bound, params) ← ctx.params sig.params
  return (bound, { sig with
    scheme, params, result := ← bound.view sig.result, safe := ctx.root.safe
    inlineAttr? := if ctx.root.inlineAttr? == some .noinline then some .noinline else sig.inlineAttr? })

private def Context.enterFunction (ctx : Context) (id : FVarId) (sig : Signature) (captures : Captures) :
    M (Context × Signature) := do
  validateLocal id sig
  if sig.params.isEmpty then
    throw s!"cannot lift nullary local function {id.name} as a constant"
  let name := ctx.root.name ++ `_hpl_lift ++ id.name
  let mut inner : Context := {
    root := ctx.root, parent := name, types := ctx.types, scope := { levelParams := ctx.scope.levelParams } }
  let mut env := #[]
  let mut ids : FVarIdMap FVarId := {}
  for x in captured captures do
    let (b, outer) ← ctx.lookup x
    unless (b.role == .type) == (env.size < captures.types.size) do
      throw s!"wrong capture role for {x.name} in {id.name}"
    let fresh := ⟨.num (id.name ++ `_hpl_capture) env.size⟩
    let (next, param) ← inner.bind b fresh
    ids := ids.insert outer fresh
    inner := next
    if let some k := ctx.closures.get? outer then
      let k ← k.rebind inner.parent ids
      inner := { inner with closures := inner.closures.insert fresh k }
      let parent := inner.parent
      modify fun s =>
        let keys := (s.captured.getD parent {}).insert fresh k
        { s with captured := s.captured.insert parent keys }
    env := env.push param
  let (bound, sig) ← inner.enter sig
  let s := sig.scheme
  let scheme := { s with
    levelParams := ctx.root.scheme.levelParams
    type := abstractParams env s.type
    formal? := s.formal?.map (abstractParams env)
    arity := env.size + s.arity }
  return (bound, { sig with name, scheme, params := env ++ sig.params })

private def addWorker (root : Name) (id : FVarId) (sig : Signature) (body : Body) : M Name := do
  let s ← get
  let p := s.program
  let n := sig.name
  if p.signatures.contains n || p.bodies.contains n || p.input.abi.contains n ||
      p.input.types.ctors.contains n || p.input.base.intrinsics.any (·.info.name == n) then
    throw s!"worker name collision at `{n}`"
  let key := (p.specializations.getD root root, id)
  let variants := s.variants.getD key []
  let share := !s.captured.contains n
  if share then
    for candidate in variants do
      if p.signatures[candidate]? == some { sig with name := candidate } && p.bodies[candidate]? == some body then
        set { s with dependencies := s.dependencies.erase n }
        return candidate
  set { s with
    variants := if share then s.variants.insert key (n :: variants) else s.variants
    liftedRoots := s.liftedRoots.insert n root
    schemes := s.schemes.insert n sig.scheme
    program := { p with signatures := p.signatures.insert n sig, bodies := p.bodies.insert n body } }
  return n

private def rewrite (ctx : Context) (body : Body) : M Body := do
  match body with
  | .let b v next =>
    let v ← ctx.value v
    let (ctx, b) ← ctx.bind b b.fvarId
    return .let b v (← rewrite (← ctx.bindClosure b v) next)
  | .jp id sig body next =>
    validateLocal id sig
    let (inner, sig) ← ctx.enter sig
    let body ← rewrite inner body
    reserve id
    let k ← rewrite { ctx with joins := ctx.joins.insert id sig.scheme } next
    return .jp id sig body k
  | .fun id sig captures body next =>
    let (inner, signature) ← ctx.enterFunction id sig captures
    let name ← addWorker ctx.root.name id signature (← rewrite inner body)
    let logical ← normalize sig.scheme.type
    let v : View := ⟨logical, ← ctx.types.storage logical⟩
    let (outer, b) ← ctx.bind ⟨id, sig.name, v, v.role, false⟩ id
    let worker := ⟨name, signature.scheme, captures⟩
    let closure := Value.const name (← ctx.apply worker #[]) none none
    let outer ← outer.bindClosure b closure
    let k ← rewrite { outer with functions := outer.functions.insert id worker } next
    unless b.role == .type || (← get).escapes.contains id do return k
    ctx.refer #[name]
    return .let b closure k
  | .jmp id app =>
    let some scheme := ctx.joins[id]? | throw s!"out of scope jump to {id.name}"
    unless app.args.size == scheme.arity do throw s!"jump to {id.name} expects {scheme.arity} arguments"
    let args ← app.args.mapM fun op => ctx.arg op.arg
    return .jmp id (← scheme.apply ctx.types ctx.scope [] args)
  | .cases n x result alts p =>
    let x := (← ctx.lookup x).2
    let p ← p.mapM fun p => do
      ctx.refer p.refs
      return { p with toInputs := ← ctx.inputs p.toInputs }
    let alts ← alts.attach.mapM fun ⟨(arm, k), _h⟩ => do
      match arm with
      | none => return (none, ← rewrite ctx k)
      | some arm =>
        let (branch, params) ← ctx.params arm.params
        return (some { arm with params, cell := ← branch.cell arm.cell }, ← rewrite branch k)
    return .cases n x (← ctx.view result) alts p
  | .ret x => return .ret (← ctx.lookup x).2
  | .unreach result => return .unreach (← ctx.view result)
termination_by sizeOf body
decreasing_by
  all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem _h; simp at *; omega)

private def run (program : Program) : M LiftedProgram := do
  for n in program.bodies.keys.mergeSort Name.quickLt do
    let some sig := program.signatures[n]? | throw s!"missing signature for `{n}`"
    let some body := program.bodies[n]? | throw s!"missing body for `{n}`"
    modify fun s => { s with seen := {}, escapes := {} }
    let ctx : Context := {
      root := sig, parent := n, types := program.input.types, scope := { levelParams := sig.scheme.levelParams } }
    let (ctx, _) ← ctx.params sig.params
    let body ← rewrite ctx body
    modify fun s => { s with program := { s.program with bodies := s.program.bodies.insert n body } }
  let s ← get
  let nodes := s.program.bodies.keys.mergeSort Name.quickLt
  let dependencies := Gear.Graph.ofNodes (fun n => (s.dependencies.getD n {}).toList.mergeSort Name.quickLt) nodes
  return LiftedProgram.group s.program s.liftedRoots s.captured dependencies nodes

end Lift

def PrimitivesLowered.lift (lowered : PrimitivesLowered) (implementations : Std.HashMap Name Name := {}) :
    Except String LiftedProgram := do
  let program := lowered.program
  for (n, impl) in implementations do
    let some a := program.input.abi[n]? | throw s!"missing extern `{n}`"
    let some b := program.input.abi[impl]? | throw s!"missing provider `{impl}` for `{n}`"
    let some (.standard _ sym) := a.attrs.extern.bind (getExternEntryFor · `c)
      | throw s!"missing standard extern contract of `{n}`"
    unless a.attrs.runtime && a.attrs.isExtern && a.attrs.cffi.isNone && !program.bodies.contains n &&
        b.attrs.runtime && !b.attrs.isExtern && b.attrs.cffi.isNone && program.bodies.contains impl &&
        b.attrs.exportName == some (.str .anonymous sym) && b.symbol == sym do
      throw s!"invalid provider `{impl}` of `{n}` at {sym}"
    let some src := program.signatures[n]? | throw s!"missing signature of `{n}`"
    let some dst := program.signatures[impl]? | throw s!"missing signature of `{impl}`"
    let levels := src.scheme.levelParams.map Level.param
    unless !src.params.isEmpty && src.params.size == dst.params.size && levels.length == dst.scheme.levelParams.length &&
        eqvTypes src.scheme.type (dst.scheme.type.instantiateLevelParams dst.scheme.levelParams levels) do
      throw s!"incompatible signature of `{impl}` for `{n}` at {sym}"
  (Lift.run program).run' { program, schemes := program.schemes, implementations }

end

end Hpl.Typed
