module

public import Hpl.Front.Typed.Lift
public import Hpl.Front.Typed.Nested
import Hpl.Front.Typed.CaseParams
import Gear.Fix
import Hpl.Front.PrimSym
import Lean.Compiler.LCNF.InferType

public section

namespace Hpl.Typed.Provenance

open Lean Compiler.LCNF

def forgets (weak actual : Lean.Expr) : Bool :=
  if eqvTypes weak actual then true else
  match weak, actual with
  | .mdata _ w, t => forgets w t
  | w, .mdata _ t => forgets w t
  | .const n _, _ => n == ``lcAny || n == ``NonScalar || n == ``PNonScalar
  | .app f a, .app g b =>
    f.getAppFn.isConst && eqvTypes f.getAppFn g.getAppFn && forgets f g && forgets a b
  | _, _ => false

private inductive Origin where
  | pending
  | value (producer : View) (param? : Option Nat := none) (stored? : Option Lean.Expr := none)
  | unknown

private def Origin.merge : Origin → Origin → Origin
  | .pending, o | o, .pending => o
  | .value a i x, .value b j y =>
    if a != b || (x.isSome && y.isSome && x != y) then .unknown
    else .value a (if i == j then i else none) (x <|> y)
  | .unknown, _ | _, .unknown => .unknown

private def Origin.weight : Origin → Nat
  | .pending => 4
  | .value _ param? stored? => 1 + param?.isSome.toNat + stored?.isNone.toNat
  | .unknown => 0

private abbrev Results := Std.HashMap Name Origin

abbrev Primitives := Std.HashMap Name Prim.Row

def runtimeSymbol? (abi? : Option AbiEntry) (symbol? : Option String) : Option String := do
  let abi ← abi?
  let symbol ← symbol?
  let .standard _ actual ← abi.attrs.extern.bind (getExternEntryFor · `c) | none
  guard (abi.attrs.runtime && abi.attrs.cffi.isNone && actual == symbol)
  return symbol

def primitive? (n : Name) (abi? : Option AbiEntry) (symbol? : Option String) : Option Prim.Row := do
  let row ← Prim.row? n
  guard (row.op.sym? == some (← runtimeSymbol? abi? symbol?))
  return row

def primitives (input : Input) : Primitives := Id.run do
  let mut ops := {}
  for d in input.base.decls do
    let .extern data := d.decl.value | continue
    let n := d.decl.name
    let some (.standard _ symbol) := getExternEntryFor data `c | continue
    let some row := primitive? n input.abi[n]? (some symbol) | continue
    ops := ops.insert n row
  return ops

private def slots := mkApp (mkConst ``Array) anyExpr

private def opaqueArray (t : Lean.Expr) : Bool :=
  t.isAppOfArity ``Array 1 && Primitive.isOpaqueMajor t.appArg!

def containsOpaqueArray (t : Lean.Expr) : Bool :=
  (t.find? opaqueArray).isSome

private structure Bound where
  index : FVarId
  limit : FVarId
  deriving BEq

private inductive Term where
  | projection (path : SlotPath)
  | key (source : SlotSource)
  | zero
  | one
  | length (array : FVarId)
  | preserves (array : FVarId)
  | next (index : FVarId)
  | comparison (bound : Bound)
  | test (bound : Bound)
  | store (array index writer : FVarId)
  | recur (app : Application)
  | pack (cell : Cell) (app : Application)
  | apply (app : Application)

structure Pack where
  result : Lean.Expr
  positions : Array Nat

structure ExitCall where
  typeIndex : Nat
  positions : Array Nat

structure Traversal where
  private mk ::
  index : Nat
  limit : Nat
  array : Nat
  result : View
  payload : View
  packs : FVarIdMap Pack
  stored : Lean.Expr
  tests : FVarIdHashSet
  calls : FVarIdMap ExitCall
  continuations : FVarIdHashSet

private structure Refinements where
  params : FVarIdMap Origin := {}
  suffix : FVarIdMap (FVarId × View) := {}

private def Refinements.size (r : Refinements) : Nat :=
  r.params.size + r.suffix.size

private structure Context where
  types : TypeFacts
  ops : Primitives
  globals : NameSet
  traversals : Std.HashMap Name Traversal := {}
  candidates : NameSet := {}
  refinements : Std.HashMap Name Refinements := {}
  casts : Array SlotCast := #[]
  cases : CaseScope := {}
  wrapped? : Option View := none

private def Context.cast? (ctx : Context) (source : SlotSource) : Option View := do
  let c ← ctx.casts.find? (·.source == source)
  guard (ctx.casts.all fun a => a.source != source || a.target == c.target)
  let v : View := ⟨c.target, ← (ctx.types.storage c.target).toOption⟩
  guard (v.role == .value)
  return v

private structure Trace where
  roots : FVarIdMap FVarId := {}
  lengths : FVarIdMap FVarId := {}
  calls : List (Name × Option (Bound × Bool) × Application) := []
  terms : FVarIdMap Term := {}
  exits : List (Option (Bound × Bool) × FVarId) := []
  continuations : FVarIdHashSet := {}

private def Trace.root (s : Trace) (x : FVarId) : FVarId :=
  (s.roots.get? x).getD x

private def Trace.lengthRoot (s : Trace) (x : FVarId) : FVarId :=
  (s.lengths.get? x).getD x

private def Trace.arg? (s : Trace) (app : Application) (i : Nat) : Option FVarId := do
  let op ← app.args[i]?
  guard (op.role == .value)
  let .fvar x := op.arg | none
  return s.root x

private def Trace.path (s : Trace) (x : FVarId) : SlotPath :=
  match s.terms.get? x with
  | some (.projection path) => path
  | _ => (x, [])

private def Trace.term? (s : Trace) (ctx : Context) (name : Name) (v : Value) : Option Term := do
  match v with
  | .lit (.usize n) =>
    if n == 0 then return .zero
    guard (n == 1)
    return .one
  | .proj ``Decidable x f none =>
    let info ← ctx.types.heads[``Decidable]?.bind (·.trivial)
    guard (info.ctorName == f.ctor && info.fieldIdx == f.index && f.view.logical.isConstOf ``Bool)
    let some (.comparison b) := s.terms.get? (s.root x) | none
    return .test b
  | .proj n x f none =>
    guard (!ctx.casts.isEmpty && f.runtimeCtor == f.ctor && f.runtimeIndex == f.index)
    let (base, path) := s.path x
    let path := (base, (n, f.index) :: path)
    unless f.view.logical.isConstOf ``Nat do return .projection path
    let [key] := ctx.casts.toList.filter (fun c => match c.source with
      | .element key .. => key == path
      | _ => false) | none
    return .key key.source
  | .fvar _ app =>
    guard (ctx.wrapped? == some app.result && app.dynamic?.isNone && app.extra == app.args.size)
    return .apply app
  | .const _ app (some cell) none =>
    guard (app.residual.arity == 0 && app.extra == 0 && containsOpaqueArray cell.owner)
    return .pack cell app
  | .const n app none none =>
    guard (app.residual.arity == 0 && app.extra == 0)
    if n == name then return .recur app
    if let some t := ctx.traversals[n]? then
      guard (t.stored == slots)
      return .preserves (← s.arg? app t.array)
    let row ← ctx.ops[n]?
    let roles := row.layout n
    guard (roles.length == app.args.size)
    let pos := fun r => roles.idxOf? r
    let arg := fun r => (pos r).bind (s.arg? app)
    match row.op with
    | .num .usize .decLt => return .comparison ⟨← arg .lhs, ← arg .rhs⟩
    | .num .usize .add =>
      let a ← arg .lhs
      let b ← arg .rhs
      if s.terms.get? a matches some .one then return .next b
      guard (s.terms.get? b matches some .one)
      return .next a
    | .arr .arr .usize => return .length (← arg .arr)
    | .arr .arr .uset =>
      let x ← arg .arr
      let i ← arg .idx
      let op ← app.args[← pos .val]?
      guard (op.role == .value && op.expected.storage.isAny && app.result.storage == slots)
      let .fvar writer := op.arg | none
      let base := match s.terms.get? x with
        | some (.store a j _) => if i == j then a else x
        | _ => x
      return .store base i writer
    | _ => none
  | _ => none

private def Trace.record (s : Trace) (ctx : Context) (name : Name) (id : FVarId) (v : Value) : Trace :=
  match v with
  | .alias x | .requireCast x .. => { s with roots := s.roots.insert id (s.root x) }
  | _ => match s.term? ctx name v with
    | some (.preserves a) => { s with lengths := s.lengths.insert id (s.lengthRoot a) }
    | some (.store a i x) =>
      { s with terms := s.terms.insert id (.store a i x), lengths := s.lengths.insert id (s.lengthRoot a) }
    | some t => { s with terms := s.terms.insert id t }
    | none => s

private def Trace.jump (s : Trace) (id : FVarId) (op : Operand) : Trace := Id.run do
  let root := match op.arg with
    | .fvar x => if op.role == .value then s.root x else id
    | .erased | .type .. => id
  let same := (s.roots.get? id).all (· == root)
  return { s with roots := s.roots.insert id (if same then root else id) }

private def wrappedArray (t : Lean.Expr) : Bool :=
  t.isApp && t.getAppFn.isFVar && opaqueArray t.appArg! && !containsOpaqueArray t.appFn!

def traversalResult (before after : Lean.Expr) : Bool :=
  forgets before after || (wrappedArray before && after.isApp && before.appFn! == after.appFn! &&
    forgets before.appArg! after.appArg!)

private def refineResult? (types : TypeFacts) (result elem : View) : Option (View × View) := do
  let mut t := result.logical.consumeMData
  if wrappedArray t then t := t.appArg!
  while !opaqueArray t do
    let .const n _ := t.getAppFn | none
    let head ← types.heads[n]?
    guard (head.implementation.isNone && head.trivial.isNone && head.impureTrivial.isNone)
    let #[arg] := t.getAppArgs.filter containsOpaqueArray | none
    t := arg
  let make := fun (logical : Lean.Expr) => do
    return (⟨logical, ← (types.storage logical).toOption⟩ : View)
  let payload ← make (mkApp t.appFn! elem.logical)
  let refined ← make (result.logical.replace fun a => if a == t then some payload.logical else none)
  return (refined, payload)

private def Trace.checkExit (s : Trace) (types : TypeFacts) (original result payload : View)
    (id buffer : FVarId) (step : Bool) (packs : FVarIdMap Pack) : Option (FVarIdMap Pack × Bool) := do
  let mut pending := [(id, original, result)]
  let mut packs := packs
  let mut found := false
  while let (x, before, after) :: rest := pending do
    pending := rest
    let some (.pack cell app) := s.terms.get? x | none
    guard (app.result == before && after.logical.consumeMData.isAppOf cell.induct &&
      cell.trivial.isNone && cell.impureTrivial.isNone)
    if let some prior := packs.get? x then
      guard (prior.result == after.logical)
      unless step do continue
    let ctor ← types.ctors[cell.ctor]?
    guard (ctor.info.numParams == cell.owner.getAppNumArgs &&
      app.args.size == ctor.info.numParams + cell.fields.size)
    let actual ← (types.cell cell.ctor after.logical).toOption
    guard (cell.fields.size == actual.fields.size)
    let mut positions := #[]
    for f in cell.fields, g in actual.fields do
      if f.view == g.view then continue
      guard (f.formal.isAny && f.runtimeCtor == f.ctor && f.runtimeIndex == f.index &&
        (f.location matches .object ..))
      let i := ctor.info.numParams + f.index
      let y ← s.arg? app i
      if opaqueArray f.view.logical then
        guard (!step && f.view.storage == slots && g.view == payload && y == buffer)
        found := true
        positions := positions.push i
      else
        pending := (y, f.view, g.view) :: pending
    packs := packs.insert x ⟨after.logical, positions⟩
  return (packs, found)

def withResult (result : Lean.Expr) : Lean.Expr → Lean.Expr
  | .forallE n d body bi => .forallE n d (withResult result body) bi
  | _ => result

private def Trace.exitCall? (s : Trace) (app : Application) (result payload : View)
    (buffer : FVarId) (step : Bool) : Option ExitCall := do
  let original := app.result.logical
  guard (wrappedArray original)
  let #[typeIndex] := app.args.zipIdx.filterMap (fun (op, i) =>
    if op.arg == .type original.appArg! then some i else none) | none
  let mut type := (← app.entryResult?).instantiated.logical
  let mut positions := #[]
  for op in app.args, i in [:app.args.size] do
    let .forallE _ d body _ := type.consumeMData | none
    type ← (normalize (body.instantiate1 (if i == typeIndex then payload.logical else op.substitution))).toOption
    if eqvTypes d op.expected.logical then continue
    let .fvar x := op.arg | none
    guard (op.role == .value)
    if step then
      guard (s.continuations.contains x && op.castFrom?.isNone && op.expected.logical.getForallBody == original &&
        eqvTypes d (withResult result.logical op.expected.logical))
    else
      guard (x == buffer && op.expected.logical == original.appArg! && d == payload.logical)
    positions := positions.push i
  guard (eqvTypes type result.logical && !positions.isEmpty)
  return ⟨typeIndex, positions⟩

private def Trace.traversalAt? (s : Trace) (types : TypeFacts) (sig : Signature)
    (origin : FVarId → Origin) (array : Nat) : Option Traversal := do
  let input ← sig.params[array]?
  guard (input.view.storage == slots && input.view.logical.consumeMData.isAppOfArity ``Array 1)
  let buffer := input.fvarId
  let some (some (range, false), _) := s.exits.find? (·.1.any (!·.2)) | none
  let param := fun x => sig.params.findIdx? (·.fvarId == x)
  let index ← param range.index
  let limit ← param range.limit
  guard ((← sig.params[index]?).view.storage.isConstOf ``USize && (← sig.params[limit]?).view.storage.isConstOf ``USize)
  let mut stored := none
  let mut exits := []
  for (branch, id) in s.exits do
    let some (bound, step) := branch | none
    guard (range == bound)
    let some (.recur app) := s.terms.get? id | do
      exits := (id, step) :: exits
      continue
    guard (step && app.args.size == sig.params.size && s.arg? app limit == some range.limit)
    let some (.next i) := s.terms.get? (← s.arg? app index) | none
    let some (.store a j writer) := s.terms.get? (← s.arg? app array) | none
    let .value elem _ none := origin writer | none
    guard (i == range.index && j == i && a == buffer && stored.all (· == elem))
    stored := some elem
  let some elem := stored | none
  guard (elem.role == .value && !elem.logical.hasAnyFVar (fun x =>
      !sig.params.any (fun b => b.fvarId == x && b.role == .type)) &&
    !Primitive.isOpaqueMajor elem.logical.consumeMData && (← types.storage elem.logical |>.toOption) == elem.storage)
  let (result, payload) ← refineResult? types sig.result elem
  let direct := opaqueArray sig.result.logical.consumeMData
  let mut exhausted := false
  let mut packs : FVarIdMap Pack := {}
  let mut calls : FVarIdMap ExitCall := {}
  for (id, step) in exits do
    if wrappedArray sig.result.logical then
      let some (.apply app) := s.terms.get? id | none
      let call ← s.exitCall? app result payload buffer step
      calls := calls.insert id call
      exhausted := exhausted || !step
    else if direct then
      guard (!step && id == buffer)
      exhausted := true
    else
      let (updated, found) ← s.checkExit types sig.result result payload id buffer step packs
      exhausted := exhausted || found
      packs := updated
  guard exhausted
  let tests := s.terms.foldl (fun (ids : FVarIdHashSet) x term => match term with
    | .test b => if b == range then ids.insert x else ids
    | _ => ids) {}
  return ⟨index, limit, array, result, payload, packs, sig.result.storage, tests, calls, s.continuations⟩

private def Trace.traversal? (s : Trace) (types : TypeFacts) (sig : Signature)
    (origin : FVarId → Origin) : Option Traversal := do
  let #[t] := (Array.range sig.params.size).filterMap (s.traversalAt? types sig origin) | none
  return t

private def Trace.fullResult? (s : Trace) (t : Traversal) (app : Application) : Option Origin := do
  let some .zero := s.terms.get? (← s.arg? app t.index) | none
  let some (.length a) := s.terms.get? (← s.arg? app t.limit) | none
  guard (s.lengthRoot (← s.arg? app t.array) == s.lengthRoot a)
  return .value t.result none (some t.stored)

private def Trace.advances (s : Trace) (buffer index : FVarId) (a i : Nat)
    (branch : Option (Bound × Bool)) (app : Application) : Bool := Id.run do
  let some buf := s.arg? app a | return false
  let some idx := s.arg? app i | return false
  if buf == buffer && idx == index then return true
  let some (range, true) := branch | return false
  let some (.next prev) := s.terms.get? idx | return false
  unless range.index == index && prev == index do return false
  if buf == buffer then return true
  let some (.store base atIndex _) := s.terms.get? buf | return false
  return base == buffer && atIndex == index

private def Trace.refine (s : Trace) (types : TypeFacts) (sig : Signature) (args : Array Origin)
    (prior : Refinements) : Refinements := Id.run do
  let recursive := s.calls.filter (·.1 == sig.name)
  if recursive.any (fun (_, _, app) => app.args.size != sig.params.size || app.extra != 0 ||
      app.residual.arity != 0) then return prior
  let mut out := prior
  for param in sig.params, arg in args, a in [:sig.params.size] do
    let .value v _ stored? := arg | continue
    let buffer := param.fvarId
    if prior.params.contains buffer || prior.suffix.contains buffer then continue
    let t := v.logical.consumeMData
    unless param.role == .value && v.role == .value && !t.hasFVar && !t.hasLevelParam &&
        !eqvTypes param.view.logical t && forgets param.view.logical t && (types.storage t).toOption == some v.storage do
      continue
    if recursive.all (fun (_, _, app) => s.arg? app a == some buffer) then
      out := { out with params := out.params.insert buffer (.value v none stored?) }
      continue
    unless param.view.storage == slots && t.isAppOfArity ``Array 1 && !Primitive.isOpaqueMajor t.appArg! do
      continue
    let .ok storage := types.storage t.appArg! | continue
    for idx in sig.params, i in [:sig.params.size] do
      unless idx.view.storage.isConstOf ``USize do continue
      if recursive.all (fun (_, branch, app) => s.advances buffer idx.fvarId a i branch app) then
        out := { out with suffix := out.suffix.insert buffer (idx.fvarId, ⟨t.appArg!, storage⟩) }
  return out

private structure Flow where
  suffix : FVarIdMap (FVarId × View) := {}
  trace : Trace := {}
  casts : FVarIdMap (SlotSource × View) := {}
  vars : FVarIdMap Origin := {}
  result : Origin := .pending

private def Flow.get (s : Flow) (x : FVarId) : Origin :=
  (s.vars.get? x).getD .unknown

private def Flow.operand (s : Flow) (op : Operand) : Origin :=
  match op.arg with
  | .fvar x => if op.role == .value then s.get x else .unknown
  | .erased | .type .. => .unknown

private def Flow.array? (s : Flow) (ctx : Context) (n : Name) (app : Application) (result : View) :
    Option Origin := do
  let row ← ctx.ops[n]?
  let .arr .arr op := row.op | none
  let roles := row.layout n
  guard (roles.length == app.args.size - app.extra)
  let arg := fun r => (roles.idxOf? r).bind (app.args[·]?)
  let array ← arg .arr
  guard (array.expected.storage == slots)
  if op matches .uget | .ugetBor then
    let buf ← s.trace.arg? app (← roles.idxOf? .arr)
    if let some (idx, elem) := s.suffix.get? buf then
      guard (result.storage.isAny && s.trace.arg? app (← roles.idxOf? .idx) == some idx)
      return .value elem
  let .value v _ _ := s.operand array | none
  let t := v.logical.consumeMData
  guard (t.isAppOfArity ``Array 1 && !Primitive.isOpaqueMajor t.appArg!)
  let elem : View := ⟨t.appArg!, ← (ctx.types.storage t.appArg!).toOption⟩
  for role in [Prim.Role.val, .dflt] do
    if let some port := arg role then
      let .value writer _ none := s.operand port | none
      guard (eqvTypes writer.logical elem.logical && writer.storage == elem.storage)
  match op with
  | .get! | .get | .uget | .getBor! | .getBor | .ugetBor =>
    guard result.storage.isAny
    return .value elem
  | .set! | .set | .uset | .push | .pop | .swap | .swapIfInBounds =>
    guard (result.storage == slots)
    return .value v none (some slots)
  | .size | .usize | .small _ | .replicate | .mkEmpty | .append | .reverse | .shrink | .extract => none

private def Flow.entry (s : Flow) (ctx : Context) (results : Results) (n : Name) (app : Application)
    (result : View) : Origin := Id.run do
  if let some v := ctx.traversals[n]?.bind (s.trace.fullResult? · app) then return v
  if let some origin := s.array? ctx n app result then return origin
  match results[n]? with
  | some .pending => return .pending
  | some (.value _ (some i) none) => return (app.args[i]?.map s.operand).getD .unknown
  | some (.value v _ stored?) =>
    if !v.logical.hasFVar && !v.logical.hasLevelParam then return .value v none stored?
  | none | some .unknown => pure ()
  return .value result

private def Context.tailResult? (ctx : Context) (callee : View) (app : Application) : Option View := do
  let dynamic ← app.dynamic?
  guard (dynamic.start == app.args.size - app.extra && app.result.logical.isAny &&
    callee.logical.isForall && callee.storage.isForall && forgets dynamic.callee.logical callee.logical)
  let args := app.args.extract dynamic.start
  let mut scope := ctx.cases.scope
  for op in args do
    if let .fvar x := op.arg then
      scope := scope.insert x ⟨x, .anonymous, op.expected, op.role, false⟩
  let scheme : Scheme := { type := callee.logical, arity := 0 }
  let replay ← (scheme.apply ctx.types scope [] (args.map (·.arg))).toOption
  guard (replay.dynamic?.isNone && replay.result.role == .value)
  for operand in replay.args, supplied in args do
    guard (operand.role == supplied.role && operand.castFrom?.isNone)
    if operand.role == .value then guard (operand.expected == supplied.expected)
  return replay.result

private def Origin.applyTail (o : Origin) (ctx : Context) (app : Application) : Origin :=
  match o with
  | .pending => .pending
  | .value callee _ none => .value ((ctx.tailResult? callee app).getD app.result)
  | .value _ _ (some _) | .unknown => .value app.result

private def Flow.call (s : Flow) (ctx : Context) (results : Results) (n : Name) (app : Application) : Origin := Id.run do
  let some result := app.entryResult? | return .value app.result
  if app.extra != 0 && app.dynamic?.isNone then return .value app.result
  let entry := s.entry ctx results n app result.instantiated
  return if app.extra == 0 then entry else entry.applyTail ctx app

private def projected? (types : TypeFacts) (owner : View) (field : Field)
    (ev? : Option Nested.Evidence) : Option View := do
  guard (field.view.storage.isAny && field.formal.isAny && field.location matches .object ..)
  let ctor ← types.ctors[field.ctor]?
  let head ← types.heads[ctor.info.induct]?
  guard (ev?.isSome || head.trivial.isSome)
  guard (owner.logical.consumeMData.isAppOf ctor.info.induct && field.runtimeCtor == field.ctor &&
    field.runtimeIndex == field.index && (types.storage owner.logical).toOption == some owner.storage)
  let cell ← (types.cell field.ctor owner.logical).toOption
  let f ← cell.fields[field.index]?
  guard (f.formal == field.formal && f.view.role == .value && !f.view.logical.hasFVar && !f.view.logical.hasLevelParam)
  let slot := HeadSlot.of ctor.layout.ctorInfo field.location
  guard (forgets field.view.logical f.view.logical && f.runtimeCtor == field.ctor && f.runtimeIndex == field.index &&
    HeadSlot.of cell.runtime.ctorInfo f.location == slot)
  if let some info := cell.trivial then
    let impure ← cell.impureTrivial
    for live in [info, impure] do
      guard (live.ctorName == field.ctor && live.fieldIdx == field.index && live.numParams == ctor.info.numParams)
    guard (owner.storage == f.view.storage)
  else
    guard cell.impureTrivial.isNone
    let ev ← ev?
    guard ((← ev.field? types owner f.view ctor field.index slot true) == .obj)
  return f.view

private def Flow.project (s : Flow) (types : TypeFacts) (x : FVarId) (field : Field) : Origin := Id.run do
  if let .value owner _ none := s.get x then
    if let some v := projected? types owner field none then return .value v
  return .value field.view

private def Flow.source (s : Flow) (results : Results) (ctx : Context) : Value → Origin
  | .alias x | .requireCast x .. => s.get x
  | .const n app none none => s.call ctx results n app
  | .const _ app .. | .quot _ app => .value app.result
  | .fvar x app => Id.run do
    if app.dynamic?.any (·.start == 0) then return (s.get x).applyTail ctx app
    return .value app.result
  | .proj _ x f _ => match ctx.cases.projection? ctx.types x f with
    | some v => .value v
    | none => s.project ctx.types x f
  | .lit l =>
    let t := InferType.Pure.inferLitValueType l
    match ctx.types.storage t with
    | .ok storage => .value ⟨t, storage⟩
    | .error _ => .unknown
  | .erased => .unknown

private def Origin.atBinder (o : Origin) (b : Binder) : Origin :=
  match o with
  | .value v _ none =>
    if !forgets b.view.logical v.logical && forgets v.logical b.view.logical then .value b.view else o
  | .value _ _ (some _) => o
  | .pending | .unknown => o

private def Flow.bind (s : Flow) (b : Binder) (origin : Origin) : Flow :=
  if b.role != .value then s else { s with vars := s.vars.insert b.fvarId origin }

private def Flow.bindCast (s : Flow) (ctx : Context) (b : Binder) (source : SlotSource) : Flow := Id.run do
  unless b.role == .value && b.view.storage.isAny do return s
  let some v := ctx.cast? source | return s
  return { s with casts := s.casts.insert b.fvarId (source, v) }

private def Flow.slot? (s : Flow) (ctx : Context) : Value → Option SlotSource
  | .proj n x f none => do
    guard (f.runtimeCtor == f.ctor && f.runtimeIndex == f.index && f.view.logical.isAny && f.formal.isAny)
    return .field x n f.index
  | .const n app none none => do
    let row ← ctx.ops[n]?
    let .arr .arr op := row.op | none
    guard ((op matches .get | .getBor) && app.extra == 0 && app.residual.arity == 0 &&
      app.result.logical.isAny && app.result.storage.isAny)
    let roles := row.layout n
    let array ← app.args[← roles.idxOf? .arr]?
    let t := array.expected.logical.consumeMData
    guard (roles.length == app.args.size && array.expected.storage == slots && array.castFrom?.isNone &&
      t.isAppOfArity ``Array 1 && t.appArg!.isAny)
    let .fvar idx := (← app.args[← roles.idxOf? .idx]?).arg | none
    let some (.key source@(.element _ arrays _)) := s.trace.terms.get? idx | none
    let .fvar x := array.arg | none
    guard (arrays.all (·.contains (s.trace.path x)))
    return source
  | _ => none

private def walk (ctx : Context) (name : Name) (results : Results) (branch : Option (Bound × Bool))
    (joins : FVarIdMap (Array Binder)) (s : Flow) (body : Body) : Flow := Id.run do
  match body with
  | .let b v next =>
    let origin := s.source results ctx v
    let nextFlow := s.bind b (if v matches .proj .. then origin.atBinder b else origin)
    let nextFlow := if ctx.casts.isEmpty then nextFlow else
      ((s.slot? ctx v).map (nextFlow.bindCast ctx b)).getD nextFlow
    let trace := s.trace.record ctx name b.fvarId v
    let trace := match v with
      | .const n app .. => if ctx.candidates.contains n then
          { trace with calls := (n, branch, app) :: trace.calls } else trace
      | _ => trace
    let ctx := { ctx with cases := ctx.cases.bind b }
    return walk ctx name results branch joins { nextFlow with trace } next
  | .fun id sig _ inner next =>
    let s := if ctx.wrapped? == some sig.result then Id.run do
      let trace := { s.trace with continuations := s.trace.continuations.insert id }
      let innerFlow := sig.params.foldl (fun flow b => flow.bind b (.value b.view)) { s with trace }
      let out := walk ctx name results branch {} innerFlow inner
      return { out with result := s.result }
    else s
    let origin := match view ctx.types.storage ctx.cases.scope sig.scheme.type with
      | .ok v => Origin.value v
      | .error _ => .unknown
    return walk ctx name results branch joins { s with vars := s.vars.insert id origin } next
  | .jp id sig inner next =>
    let s := walk ctx name results branch (joins.insert id sig.params) s next
    let cases := sig.params.foldl CaseScope.bind ctx.cases
    return walk { ctx with cases } name results branch joins s inner
  | .jmp id app =>
    let some params := joins.get? id | return { s with result := .unknown }
    let mut next := s
    for b in params, op in app.args do
      let prior := (s.vars.get? b.fvarId).getD .pending
      next := next.bind b (prior.merge ((s.operand op).atBinder b))
      next := { next with trace := next.trace.jump b.fvarId op }
    return next
  | .cases n x _ alts _ =>
    let mut s := s
    for ⟨(arm?, inner), _h⟩ in alts.attach do
      if let some arm := arm? then
        for b in arm.params, f in arm.cell.fields do
          s := s.bind b ((s.project ctx.types x f).atBinder b)
          unless ctx.casts.isEmpty do
            let [cast] := ctx.casts.toList.filter (fun c => match c.source with
              | .payload base ctor index .. => x == base && f.ctor == ctor && f.index == index
              | _ => false) | continue
            if f.formal.isAny && f.runtimeCtor == f.ctor && f.runtimeIndex == f.index &&
                Primitive.isOpaqueMajor b.view.logical then
              s := s.bindCast ctx b cast.source
      let range := do
        guard (n == ``Bool)
        let some (.test range) := s.trace.terms.get? (s.trace.root x) | none
        let arm ← arm?
        guard (arm.cell.ctor == ``Bool.true || arm.cell.ctor == ``Bool.false)
        return (range, arm.cell.ctor == ``Bool.true)
      let ctx := { ctx with cases := ctx.cases.branch ctx.types n x alts arm? }
      s := walk ctx name results (branch <|> range) joins s inner
    return s
  | .ret x =>
    let trace := { s.trace with exits := (branch, s.trace.root x) :: s.trace.exits }
    return { s with trace, result := s.result.merge (s.get x) }
  | .unreach _ => return s
termination_by sizeOf body
decreasing_by
  all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem _h; simp at *; omega)

private def analyzeBody (p : Program) (ctx : Context) (results : Results) (sig : Signature) (body : Body) : Flow := Id.run do
  let name := sig.name
  let r := ctx.refinements.getD name {}
  let mut s : Flow := { suffix := r.suffix }
  for b in sig.params, i in [:sig.params.size] do
    s := s.bind b ((r.params.get? b.fvarId).getD (.value b.view (some i)))
    if !ctx.casts.isEmpty && b.view.logical.isAny then s := s.bindCast ctx b (.param b.fvarId)
  let cases := sig.params.foldl CaseScope.bind {
    params := p.input.caseParams.getD name #[], scope := { levelParams := sig.scheme.levelParams } }
  return walk { ctx with cases } name results none {} s body

private def analyzeProgram (p : Program) (ctx : Context) (results : Results) (name : Name) : Flow := Id.run do
  let some sig := p.signatures[name]? | return { result := .unknown }
  let some body := p.bodies[name]? | return { result := .unknown }
  if ctx.globals.contains name then return { result := .unknown }
  return analyzeBody p ctx results sig body

private def analyze (p : LiftedProgram) := analyzeProgram p.toProgram

private def solve (p : LiftedProgram) (ctx : Context) (results : Results) (component : List Name) : Results :=
  let start := component.foldl (fun m n => m.insert n .pending) results
  let measure (m : Results) := component.foldl (fun w n => w + (m.getD n .unknown).weight) 0
  let step (m : Results) := component.foldl (fun out n =>
    out.insert n ((m.getD n .unknown).merge (analyze p ctx m n).result)) m
  Gear.Fix.shrink measure step start

private def Flow.arguments (s : Flow) (sig : Signature) (app : Application) : Array Origin :=
  sig.params.mapIdx fun i _ => Id.run do
    let some op := app.args[i]? | return .unknown
    let .value v _ stored? := s.operand op | return .unknown
    let logical := (annotation? `borrowed v.logical).getD v.logical
    return .value { v with logical } none stored?

private abbrev Inputs := Std.HashMap Name (Array Origin)

private structure Callers where
  dirty : NameSet
  remaining : Nat
  inputs : Std.HashMap Name Inputs := {}
  loops : Std.HashMap Name Trace := {}
  refinements : Std.HashMap Name Refinements := {}

private def Callers.step (p : LiftedProgram) (ctx : Context) (results : Results) (state : Callers) :
    Callers := Id.run do
  let mut inputs := state.inputs
  let mut loops := state.loops
  let mut affected : NameSet := {}
  for caller in state.dirty do
    unless (p.dependencies.getD caller []).any ctx.candidates.contains do continue
    let flow := analyze p { ctx with refinements := state.refinements } results caller
    let mut calls : Inputs := {}
    for (n, _, app) in flow.trace.calls do
      if caller == n then
        loops := loops.insert n flow.trace
        continue
      let some sig := p.signatures[n]? | continue
      let args := flow.arguments sig app
      let merged := match calls[n]? with
        | none => args
        | some prior => prior.zipWith Origin.merge args
      calls := calls.insert n merged
    for (n, args) in calls do
      inputs := inputs.insert n ((inputs.getD n {}).insert caller args)
      affected := affected.insert n
  let mut refinements := state.refinements
  let mut remaining := state.remaining
  let mut dirty : NameSet := {}
  for n in affected do
    let some sig := p.signatures[n]? | continue
    let some callers := inputs[n]? | continue
    let initial := Array.replicate sig.params.size Origin.pending
    let args := callers.fold (fun acc _ xs => acc.zipWith Origin.merge xs) initial
    let prior := refinements.getD n {}
    let refined := (loops.getD n {}).refine ctx.types sig args prior
    if refined.size > prior.size then
      remaining := remaining - (refined.size - prior.size)
      refinements := refinements.insert n refined
      dirty := dirty.insert n
  return { dirty, remaining, inputs, loops, refinements }

private def callers (p : LiftedProgram) (ctx : Context) (results : Results) : Context := Id.run do
  let mut candidates : NameSet := {}
  let mut remaining := 0
  for n in p.internalWorkers do
    let some sig := p.signatures[n]? | continue
    if sig.params.any (fun b => b.role == .value && (b.view.logical.find? Primitive.isOpaqueMajor).isSome) then
      candidates := candidates.insert n
      remaining := remaining + sig.params.size
  let dirty := NameSet.ofList p.dependencies.keys
  let state := Gear.Fix.shrink Callers.remaining (Callers.step p { ctx with candidates } results) { dirty, remaining }
  return { ctx with refinements := state.refinements }

structure Summary where
  private mk ::
  private program : LiftedProgram
  private results : Results
  private ctx : Context

def traversalCandidate (sig : Signature) : Bool :=
  containsOpaqueArray sig.result.logical

def traversal? (p : Program) (ops : Primitives) (sig : Signature) (body : Body) : Option Traversal :=
  let wrapped? := if wrappedArray sig.result.logical then some sig.result else none
  let flow := analyzeBody p { types := p.input.types, ops, globals := {}, wrapped? } {} sig body
  flow.trace.traversal? p.input.types sig flow.get

private def context (p : Program) (importedGlobal : BaseDecl → Bool) : Context := Id.run do
  let globals := p.input.base.decls.foldl (init := ({} : NameSet)) fun ns d =>
    if importedGlobal d then ns.insert d.decl.name else ns
  let ops := primitives p.input
  let mut traversals := {}
  for (n, sig) in p.signatures do
    unless traversalCandidate sig && sig.scheme.levelParams.isEmpty && !globals.contains n do continue
    let some body := p.bodies[n]? | continue
    let some t := traversal? p ops sig body | continue
    unless t.result.logical.hasFVar || t.result.logical.hasLevelParam do
      traversals := traversals.insert n t
  return { types := p.input.types, ops, globals, traversals }

abbrev StoredValues := FVarIdMap (View × Lean.Expr)

def storedValues (p : Program) : Std.HashMap Name StoredValues := Id.run do
  let ctx := context p (·.importedGlobal p.input.base.moduleName)
  let mut values : Std.HashMap Name StoredValues := {}
  for (name, _) in p.bodies do
    let flow := analyzeProgram p ctx {} name
    let stored := flow.vars.foldl (fun out x o => match o with
      | .value v _ (some t) => out.insert x (v, t)
      | _ => out) ({} : StoredValues)
    unless stored.isEmpty do values := values.insert name stored
  return values

def summarize (p : LiftedProgram) : Summary := Id.run do
  let ctx := context p.toProgram p.importedGlobal
  let mut results := {}
  for component in p.sccs do
    if let [n] := component then
      unless (p.dependencies.getD n []).contains n do
        results := results.insert n (analyze p ctx results n).result
        continue
    results := solve p ctx results component
  return ⟨p, results, callers p ctx results⟩

structure Producers where
  private mk ::
  private name : Name
  private flow : Flow

structure Producer where
  private mk ::
  name : Name
  id : FVarId
  view : View
  stored? : Option Lean.Expr

def Summary.producers (summary : Summary) (name : Name) : Producers :=
  let casts := summary.program.slotCasts.getD name #[]
  ⟨name, analyze summary.program { summary.ctx with casts } summary.results name⟩

def Producers.find? (ps : Producers) (x : FVarId) (accept : SlotSource → View → Bool) : Option Producer := do
  if let some (source, v) := ps.flow.casts.get? x then
    if accept source v then return ⟨ps.name, x, v, none⟩
  match ps.flow.get x with
  | .value v _ stored? => some ⟨ps.name, x, v, stored?⟩
  | .pending | .unknown => none

def Producer.project? (p : Producer) (types : TypeFacts) (ev : Nested.Evidence) (base : View)
    (field : Field) : Option Producer := do
  guard (forgets base.logical p.view.logical)
  if let some stored := p.stored? then
    guard (stored == base.storage && containsOpaqueArray field.view.logical && field.formal.isAny &&
      field.runtimeCtor == field.ctor && field.runtimeIndex == field.index && (field.location matches .object ..))
    let ctor ← types.ctors[field.ctor]?
    let slot := HeadSlot.of ctor.layout.ctorInfo field.location
    let _ ← ev.field? types base field.view ctor field.index slot
    let cell ← (types.cell field.ctor p.view.logical).toOption
    let f ← cell.fields[field.index]?
    guard (f.formal == field.formal && f.view.role == .value && forgets field.view.logical f.view.logical &&
      f.runtimeCtor == field.ctor && f.runtimeIndex == field.index)
    return ⟨p.name, p.id, f.view, some field.view.storage⟩
  guard base.storage.isAny
  return ⟨p.name, p.id, ← projected? types p.view field (some ev), none⟩

end Hpl.Typed.Provenance
