module

public import Lean.Compiler.LCNF.Basic
public import Hpl.Front.Typed.Storage
import Lean.Compiler.LCNF.InferType
import Lean.Util.CollectLevelParams

public section

open Lean Compiler.LCNF

namespace Hpl.Typed

abbrev Storage := Expr → Except String Expr

structure View where
  logical : Expr
  storage : Expr
  deriving Inhabited, BEq, Hashable

inductive Role where
  | type | erased | void | value
  deriving Inhabited, BEq

structure Binder where
  fvarId : FVarId
  binderName : Name
  view : View
  role : Role
  borrow : Bool
  deriving Inhabited, BEq

structure Scope where
  levelParams : List Name := []
  binders : FVarIdMap Binder := {}

def Scope.insert (s : Scope) (x : FVarId) (b : Binder) : Scope :=
  { s with binders := s.binders.insert x b }

def Scope.get? (s : Scope) (x : FVarId) : Option Binder := s.binders.get? x

def Scope.contains (s : Scope) (x : FVarId) : Bool := s.binders.contains x

structure Scheme where
  levelParams : List Name := []
  type : Expr
  arity : Nat
  numCtorParams : Nat := 0
  formal? : Option Expr := none
  deriving Inhabited, BEq

structure Signature where
  name : Name
  scheme : Scheme
  params : Array Binder
  result : View
  safe : Bool
  recursive : Bool
  inlineAttr? : Option Compiler.InlineAttributeKind
  deriving Inhabited, BEq

structure Operand where
  arg : Arg .pure
  role : Role
  expected : View
  formal : Expr
  castFrom? : Option View := none
  deriving Inhabited, BEq

structure DynamicCall where
  start : Nat
  callee : View
  deriving Inhabited, BEq

structure EntryResult where
  instantiated : View
  formal : Expr
  deriving Inhabited, BEq

inductive UniverseArgs where
  | known (levels : List Level)
  | ofMajor (index : Nat) (owner : Name) (scheme : Scheme)
  deriving Inhabited, BEq

structure Application where
  levels : UniverseArgs
  args : Array Operand
  result : View
  residual : Scheme
  extra : Nat
  entryResult? : Option EntryResult
  dynamic? : Option DynamicCall := none
  deriving Inhabited, BEq

private def kindRank : Expr → Nat
  | .forallE _ d b _ => 1 + max (kindRank d) (kindRank b)
  | .mdata _ t => kindRank t
  | _ => 0

private def reduceWith (contract : Expr → Expr → Except String Expr) (e : Expr) : Except String Expr := do
  match e with
  | .app f a =>
    let f ← reduceWith contract f
    let a ← reduceWith contract a
    if let .lam _ d b _ := f.consumeMData then
      contract d (b.instantiate1 a)
    else
      return e.updateApp! f a
  | .forallE _ d b _ => return e.updateForallE! (← reduceWith contract d) (← reduceWith contract b)
  | .lam _ d b _ => return e.updateLambdaE! (← reduceWith contract d) (← reduceWith contract b)
  | .mdata _ t => return e.updateMData! (← reduceWith contract t)
  | .const .. | .sort .. | .fvar .. | .bvar .. => return e
  | _ => throw s!"invalid base type expression {e}"

private def reduceSubst : Nat → Expr → Except String Expr
  | 0 => reduceWith fun _ _ => throw "ill-kinded type lambda application"
  | n + 1 => reduceWith fun _ => reduceSubst n

def normalize : Expr → Except String Expr :=
  reduceWith fun d => reduceSubst (kindRank d)

private def checkScope (scope : Scope) (type : Expr) : Except String Unit := do
  if type.hasLevelParam && !(collectLevelParams {} type).params.all scope.levelParams.contains then
    throw s!"unbound universe in {type}"
  if type.hasLooseBVars || type.hasMVar then throw s!"unbound variable in {type}"
  if type.hasAnyFVar (fun x => !(scope.get? x).any (·.role == .type)) then
    throw s!"free variable outside type scope in {type}"

def view (storage : Storage) (scope : Scope) (type : Expr) : Except String View := do
  checkScope scope type
  let logical ← normalize type
  return { logical, storage := ← storage logical }

def kindLevel? : Expr → Option Level
  | .forallE _ _ b _ | .mdata _ b => kindLevel? b
  | .sort u => some u
  | _ => none

def View.role (v : View) : Role :=
  if (kindLevel? v.logical).isSome then .type
  else if v.storage.consumeMData.isVoid then .void
  else if v.storage.consumeMData.isErased then .erased
  else .value

def View.isUnitLike (v : View) (types : TypeFacts) : Bool := Id.run do
  let .const name _ := v.logical.consumeMData.getAppFn | return false
  let some head := types.heads[name]? | return false
  let #[ctor] := head.ctors | return false
  let some c := types.ctors[ctor]? | return false
  return v.role == .value && head.implementation.isNone && c.info.numFields == 0

def binder (storage : Storage) (scope : Scope) (param : Param .pure) : Except String Binder := do
  if scope.contains param.fvarId then throw s!"duplicate binder {param.fvarId.name}"
  let v ← view storage scope param.type
  return ⟨param.fvarId, param.binderName, v, v.role, param.borrow⟩

def letBinder (storage : Storage) (scope : Scope) (decl : LetDecl .pure) : Except String Binder :=
  binder storage scope ⟨decl.fvarId, decl.binderName, decl.type, false⟩

def funBinder (storage : Storage) (scope : Scope) (decl : FunDecl .pure) : Except String Binder :=
  binder storage scope ⟨decl.fvarId, decl.binderName, decl.type, false⟩

def Binder.scheme (b : Binder) : Scheme :=
  { type := b.view.logical, arity := 0 }

private def matching (a b : Expr) : Bool :=
  if a == b || a.isAny || b.isAny then true else
  match a, b with
  | .app f x, .app g y => matching f g && matching x y
  | .lam _ d t _, .lam _ e u _
  | .forallE _ d t _, .forallE _ e u _ => matching d e && matching t u
  | .mdata _ t, b => matching t b
  | a, .mdata _ t => matching a t
  | _, _ => eqvTypes a b

def compatible (a b : Expr) : Bool :=
  if a == b then true else
  match normalize a, normalize b with
  | .ok a, .ok b => matching a.eta b.eta
  | _, _ => false

private def telescope (storage : Storage) (scope : Scope) (scheme : Scheme)
    (params : Array (Param .pure)) : Except String (Array Binder × View) := do
  checkScope scope scheme.type
  let mut scope := scope
  let mut type ← normalize scheme.type
  let mut subst := Array.emptyWithCapacity params.size
  let mut bs := Array.emptyWithCapacity params.size
  for p in params do
    let .forallE _ d body _ := type.consumeMData | throw s!"missing domain for {p.binderName}"
    let d := d.instantiateRev subst
    let b ← binder storage scope { p with type := p.type.instantiateRev subst }
    unless compatible d b.view.logical do
      throw s!"parameter {p.binderName} has type {p.type}, expected {d}"
    scope := scope.insert p.fvarId b
    bs := bs.push b
    subst := subst.push (if b.role == .type then p.toExpr else anyExpr)
    type := body
  return (bs, ← view storage scope (type.instantiateRev subst))

def Scheme.ofDecl (decl : Decl .pure) : Scheme :=
  { levelParams := decl.levelParams, type := decl.type, arity := decl.params.size }

def signature (storage : Storage) (decl : Decl .pure) : Except String Signature := do
  let scheme := Scheme.ofDecl decl
  unless decl.levelParams.eraseDups == decl.levelParams do throw s!"duplicate universe in {decl.name}"
  let (params, result) ← telescope storage { levelParams := decl.levelParams } scheme decl.params
  return ⟨decl.name, scheme, params, result, decl.safe, decl.recursive, decl.inlineAttr?⟩

def localSignature (storage : Storage) (scope : Scope) (decl : FunDecl .pure) : Except String Signature := do
  let scheme : Scheme := { type := decl.type, arity := decl.params.size }
  let (params, result) ← telescope storage scope scheme decl.params
  return ⟨decl.binderName, scheme, params, result, false, false, none⟩

inductive CallForm where
  | direct
  | boxed
  | jump
  deriving BEq

structure Position where
  index : Nat
  operand : Operand
  convention : CallForm
  deriving BEq

def Position.passed (p : Position) : Bool :=
  !(p.convention == .direct && p.operand.formal.consumeMData.isVoid)

def Application.allPositions (app : Application) (form : CallForm) : Array Position := Id.run do
  let mut result := #[]
  for op in app.args, i in [:app.args.size] do
    let convention := if i >= app.args.size - app.extra || app.residual.arity > 0 then .boxed else form
    result := result.push ⟨i, op, convention⟩
  return result

def Application.positions (app : Application) (form : CallForm) : Array Position :=
  (app.allPositions form).filter Position.passed

def Operand.substitution (op : Operand) : Expr :=
  match op.role with
  | .type =>
    match op.arg with
    | .erased => if (kindLevel? op.expected.logical).any (·.isEquiv .zero) then erasedExpr else anyExpr
    | _ => op.arg.toExpr
  | .erased | .void | .value => anyExpr

private structure Kind where
  type : Expr
  unknownSort : Bool := false

private def Kind.ofType (type : Expr) : Except String Kind := do
  unless (kindLevel? type).isSome do throw s!"expected a type former, got a value of type {type}"
  return { type }

private def Kind.level? (k : Kind) (term : Expr) : Except String (Option Level) := do
  match k.type.consumeMData with
  | .sort u => return some u
  | .const ``lcErased [] => return some .zero
  | .const ``lcAny [] => return none
  | _ => throw s!"expected a type, got {term} of kind {k.type}"

private def fitsKind (unknownSort : Bool) : Expr → Expr → Bool
  | .mdata _ t, expected => fitsKind unknownSort t expected
  | actual, .mdata _ t => fitsKind unknownSort actual t
  | .const ``lcAny [], expected => !unknownSort || expected.isSort
  | .const ``lcErased [], expected =>
    expected.isErased || (kindLevel? expected).any (·.isEquiv .zero)
  | .forallE _ d b _, .forallE _ d' b' _ => compatible d d' && fitsKind unknownSort b b'
  | .sort u, .sort v => u.isEquiv v
  | _, _ => false

private def Kind.check (k : Kind) (term expected : Expr) : Except String Unit := do
  unless expected.consumeMData.isAny || fitsKind k.unknownSort k.type expected do
    throw s!"type {term} has kind {k.type}, expected {expected}"

private def inferKind (types : TypeFacts) (scope : Scope) (domains : List Expr) :
    Expr → Except String Kind
  | .mdata _ t => inferKind types scope domains t
  | .sort u => return { type := .sort (mkLevelSucc u) }
  | .const ``lcAny [] => return { type := anyExpr }
  | .const ``lcErased [] => return { type := erasedExpr }
  | .const ``lcVoid [] => return { type := .sort .one }
  | .const n us => do
    let some head := types.heads[n]? | throw s!"missing kind for `{n}`"
    unless head.levelParams.length == us.length && head.levelParams.eraseDups == head.levelParams do
      throw s!"invalid universe arguments {us} for `{n}`"
    checkScope { levelParams := head.levelParams } head.type
    let kind ← normalize (head.type.instantiateLevelParamsNoCache head.levelParams us)
    Kind.ofType kind
  | .fvar x => do
    let some b := scope.get? x | throw s!"unbound type variable {x.name}"
    Kind.ofType b.view.logical
  | .bvar i => do
    let some d := domains[i]? | throw s!"unbound type index {i}"
    Kind.ofType (d.liftLooseBVars 0 (i+1))
  | .app f a => do
    let fn ← inferKind types scope domains f
    let arg ← inferKind types scope domains a
    match fn.type.consumeMData with
    | .forallE _ d body _ =>
      arg.check a d
      return { fn with type := ← normalize (body.instantiate1 a) }
    | t =>
      unless !fn.unknownSort && (t == anyExpr || t == erasedExpr) do
        throw s!"unexpected type argument {a} at {f}"
      return fn
  | .lam n d body bi => do
    let _ ← (← inferKind types scope domains d).level? d
    let d ← normalize d
    let result ← inferKind types scope (d :: domains) body
    return { result with type := .forallE n d result.type bi }
  | .forallE _ d body _ => do
    let u ← (← inferKind types scope domains d).level? d
    let v ← (← inferKind types scope ((← normalize d) :: domains) body).level? body
    match u, v with
    | some u, some v => return { type := .sort (mkLevelIMax' u v) }
    | _, some .zero => return { type := .sort .zero }
    | _, _ => return { type := anyExpr, unknownSort := true }
  | t => throw s!"invalid type argument {t}"

private def checkTypeArg (types : TypeFacts) (scope : Scope) (arg expected : Expr) : Except String Unit := do
  checkScope scope arg
  unless expected.isAny || (kindLevel? expected).isSome do
    throw s!"type argument {arg} at value domain {expected}"
  let kind ← inferKind types scope [] arg
  kind.check arg expected

private def operand (types : TypeFacts) (scope : Scope) (arg : Arg .pure) (expected : View) (formal : Expr)
    (ctorParam : Bool) : Except String Operand := do
  let d := expected.logical.consumeMData
  let role ← match arg with
    | .type e => do
      checkTypeArg types scope e d
      pure Role.type
    | .erased => do
      if expected.role == .value && !ctorParam && !d.isAny && !formal.consumeMData.isErased then
        throw s!"missing value of type {d}"
      pure (if expected.role == .value then .erased else expected.role)
    | .fvar x => do
      let some b := scope.get? x | throw s!"unbound argument {x.name}"
      if expected.role == .void && b.view.isUnitLike types then
        return ⟨arg, .void, expected, formal, none⟩
      unless b.role == .value && expected.role == .value || compatible b.view.logical d do
        throw s!"argument {x.name} has type {b.view.logical}, expected {d}"
      if b.role == .type then
        pure Role.type
      else if expected.role == .type then
        throw s!"value argument {x.name} at type domain {d}"
      else if ctorParam || expected.role == .erased || formal.consumeMData.isErased then
        pure Role.erased
      else if expected.role == .void && b.role != .void then
        throw s!"expected a void token at {x.name}"
      else
        pure b.role
  let castFrom? := match arg with
    | .fvar x => (scope.get? x).bind fun b =>
      if role == .value && !eqvTypes b.view.logical d then some b.view else none
    | _ => none
  return ⟨arg, role, expected, formal, castFrom?⟩

private def dynamicOperand (types : TypeFacts) (scope : Scope) (arg : Arg .pure) : Except String Operand := do
  match arg with
  | .fvar x =>
    let some b := scope.get? x | throw s!"unbound argument {x.name}"
    return ⟨arg, b.role, b.view, anyExpr, none⟩
  | .type .. | .erased => operand types scope arg ⟨anyExpr, anyExpr⟩ anyExpr false

def Scheme.apply (scheme : Scheme) (types : TypeFacts) (scope : Scope)
    (levels : List Level) (args : Array (Arg .pure)) : Except String Application := do
  let storage := types.storage
  unless scheme.levelParams.length == levels.length && scheme.levelParams.eraseDups == scheme.levelParams &&
      !levels.any (·.hasMVar) && (CollectLevelParams.visitLevels levels {}).params.all scope.levelParams.contains do
    throw s!"invalid universe arguments {levels} for {scheme.levelParams} in {scope.levelParams}"
  let declScope := if scheme.levelParams.isEmpty then scope else { levelParams := scheme.levelParams }
  checkScope declScope scheme.type
  if let some t := scheme.formal? then checkScope declScope t
  let mut type ← normalize (scheme.type.instantiateLevelParamsNoCache scheme.levelParams levels)
  if scheme.numCtorParams > scheme.arity || scheme.arity > type.getForallArity then
    throw s!"invalid arity {scheme.arity} for {type}"
  let mut formal := (scheme.formal?.map fun t =>
    t.instantiateLevelParamsNoCache scheme.levelParams levels).getD type
  let mut subst := #[]
  let mut unknowns := #[]
  let mut operands := Array.emptyWithCapacity args.size
  let mut dynamic? := none
  let mut entryResult? : Option EntryResult := none
  if scheme.arity == 0 then
    entryResult? := some ⟨← view storage scope type, ← storage formal⟩
  for arg in args do
    let i := operands.size
    if dynamic?.isNone && !type.consumeMData.isForall then
      type ← normalize (type.instantiateRev subst)
      subst := #[]
      if !type.consumeMData.isForall then
        let callee ← view storage scope type
        unless i >= scheme.arity && callee.storage.consumeMData.isAny do
          throw s!"unexpected argument {i} at {type}"
        dynamic? := some { start := i, callee }
        type := anyExpr
        formal := anyExpr
        unknowns := #[]
    if dynamic?.isSome then
      let op ← (dynamicOperand types scope arg).mapError fun e => s!"boxed argument {i}, {e}"
      operands := operands.push op
      continue
    let .forallE _ d body _ := type.consumeMData | throw s!"unexpected argument {i} at {type}"
    let expected ← view storage scope (d.instantiateRev subst)
    if !formal.consumeMData.isForall && i >= scheme.arity then
      formal := type
      unknowns := subst
    let .forallE _ domain rest _ := formal.consumeMData | throw s!"missing formal domain {i}"
    let domain := domain.instantiateRev unknowns
    let slot ← if domain == expected.logical then pure expected.storage else storage domain
    let op ← (operand types scope arg expected slot (i < scheme.numCtorParams)).mapError fun e => s!"argument {i}, {e}"
    operands := operands.push op
    subst := subst.push op.substitution
    unknowns := unknowns.push anyExpr
    type := body
    formal := rest
    if operands.size == scheme.arity then
      let instantiated ← view storage scope (type.instantiateRev subst)
      entryResult? := some ⟨instantiated, ← storage (formal.instantiateRev unknowns)⟩
  let result ← view storage scope (type.instantiateRev subst)
  let residual : Scheme := {
    type := result.logical, arity := scheme.arity - args.size, numCtorParams := scheme.numCtorParams - args.size
    formal? := if formal.consumeMData.isForall then some (formal.instantiateRev unknowns) else none }
  return ⟨.known levels, operands, result, residual, args.size - scheme.arity, entryResult?, dynamic?⟩

end Hpl.Typed
