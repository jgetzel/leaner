module

public import Lean.Compiler.LCNF.ToImpureType
public import Lean.Compiler.LCNF.MonoTypes

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

structure TypeHead where
  levelParams : List Name
  type : Lean.Expr
  ctors : Array Name := #[]
  trivial : Option TrivialStructureInfo := none
  impureTrivial : Option TrivialStructureInfo := none
  implementation : Option Name := none
  impure : Lean.Expr
  placeKinds : Option (List (Option Nat)) := none

structure OpaqueSlot where
  index : Option Nat
  formal : Expr
  path : List Nat

structure Constructor where
  info : ConstructorVal
  type : Lean.Expr
  layout : CtorLayout
  opaqueSlots : Array OpaqueSlot := #[]

structure TypeFacts where
  heads : Std.HashMap Name TypeHead := {}
  ctors : Std.HashMap Name Constructor := {}

def Constructor.fieldTypes (c : Constructor) (us : List Level) (args : Array Lean.Expr)
    (instances : Array Lean.Expr := #[]) :
    Except String (Array Lean.Expr) := do
  let cv := c.info
  if args.size < cv.numParams then
    throw s!"`{cv.name}` requires {cv.numParams} type parameters, received {args.size}"
  let mut t := c.type.instantiateLevelParamsNoCache cv.levelParams us
  for i in [:cv.numParams] do
    let .forallE _ _ b _ := t.headBeta | throw s!"missing parameter {i} of `{cv.name}`"
    t := b.instantiate1 args[i]!
  let mut fields := #[]
  for i in [:cv.numFields] do
    let .forallE _ d b _ := t.headBeta | throw s!"missing field {i} of `{cv.name}`"
    fields := fields.push d
    t := b.instantiate1 (instances[i]?.getD anyExpr)
  return fields

def TypeFacts.constructor (facts : TypeFacts) (name : Name) : Except String Constructor :=
  match facts.ctors[name]? with
  | some c => .ok c
  | none => .error s!"missing constructor facts for `{name}`"

def TypeFacts.liveField (facts : TypeFacts) (t : Lean.Expr) (info : TrivialStructureInfo) :
    Except String Lean.Expr := do
  let c ← facts.constructor info.ctorName
  unless t.isAppOf c.info.induct && c.info.name == info.ctorName &&
      c.info.numParams == info.numParams do
    throw s!"inconsistent trivial constructor {info.ctorName} for {t}"
  let fields ← c.fieldTypes t.getAppFn.constLevels! t.getAppArgs
  let some field := fields[info.fieldIdx]? | throw s!"missing live field of {t}"
  return field

def TypeFacts.storageHead (facts : TypeFacts) (n : Name) : Name :=
  if facts.heads[n.getPrefix]?.any (·.implementation == some n) then n.getPrefix else n

private inductive Work where
  | visit (e : Lean.Expr)
  | arrow (name : Name) (bi : BinderInfo)
  | metadata (data : MData)
  | apply (name : Name) (count : Nat)

private def familyBody : Lean.Expr → Lean.Expr → Lean.Expr
  | .sort _, a => a
  | .forallE _ _ d _, .lam _ _ b _ =>
    let body := familyBody d b
    if body.hasLooseBVar 0 then anyExpr else body.lowerLooseBVars 1 1
  | _, _ => anyExpr

private def argumentsOf (head : TypeHead) (n : Name) (us : List Level) (args : Array Lean.Expr) :
    Except String (List Work) := do
  let mut t := head.type.instantiateLevelParamsNoCache head.levelParams us
  let mut fields := #[]
  for a in args do
    let .forallE _ d b _ := t.headBeta | throw s!"excess argument in type `{n}`"
    let a := a.headBeta
    fields := fields.push (Work.visit (if d.isErased then a else familyBody d a))
    t := b.instantiate1 a
  return (fields.push (.apply n args.size)).toList

private def TypeFacts.normalizeStorage (facts : TypeFacts) (type : Lean.Expr) (impure : Bool) : Except String Lean.Expr := do
  let mut todo := [Work.visit type]
  let mut vals : Array Lean.Expr := #[]
  while let item :: rest := todo do
    todo := rest
    match item with
    | .visit e =>
      let e := e.headBeta
      match e with
      | .sort _ => vals := vals.push erasedExpr
      | .mdata m b =>
        if (annotation? `borrowed e).isSome then todo := .visit b :: todo
        else todo := .visit b :: .metadata m :: todo
      | .forallE n d b bi => todo := .visit d :: .visit (b.instantiate1 anyExpr) :: .arrow n bi :: todo
      | .app .. | .const .. =>
        let .const n us := e.getAppFn | vals := vals.push anyExpr; continue
        if n == ``lcErased then vals := vals.push erasedExpr; continue
        if n == ``lcAny || n == ``NonScalar || n == ``PNonScalar then vals := vals.push anyExpr; continue
        if n == ``lcVoid then vals := vals.push (mkConst n); continue
        let some head := facts.heads[n]? | throw s!"missing type facts for `{n}`"
        let args := e.getAppArgs
        let trivial := if impure then head.impureTrivial <|> head.trivial else head.trivial
        if let some info := trivial then
          todo := .visit (← facts.liveField e info) :: todo
        else if head.type.isErased then vals := vals.push erasedExpr
        else if args.isEmpty then vals := vals.push (mkConst (facts.storageHead n))
        else todo := (← argumentsOf head (facts.storageHead n) us args) ++ todo
      | .fvar _ | .bvar _ | .lam .. | .lit _ => vals := vals.push anyExpr
      | .mvar _ | .letE .. | .proj .. => throw s!"invalid LCNF type `{e}`"
    | .metadata m => vals := vals.pop.push (.mdata m vals.back!)
    | .arrow n bi =>
      let b := vals.back!
      let d := vals.pop.back!
      vals := vals.pop.pop.push (if b.isErased then erasedExpr else .forallE n d b bi)
    | .apply n count =>
      let start := vals.size - count
      let v := mkAppN (mkConst n) (vals.extract start vals.size)
      vals := vals.shrink start |>.push v
  let #[v] := vals | throw "malformed storage type"
  return v

def TypeFacts.storage (facts : TypeFacts) (type : Lean.Expr) : Except String Lean.Expr :=
  facts.normalizeStorage type false

private def constantFamily (body : Lean.Expr) : Lean.Expr → Lean.Expr
  | .forallE n d b bi => .lam n d (constantFamily body b) bi
  | _ => body

def TypeFacts.restoreFamilies (facts : TypeFacts) : Lean.Expr → Lean.Expr
  | e@(.app f a) =>
    let f := facts.restoreFamilies f
    let arg := facts.restoreFamilies a
    let domain? := f.getAppFn.constName?.bind fun n =>
      facts.heads[n]?.bind fun head => (getParamTypes head.type)[f.getAppNumArgs]?
    let arg := match domain? with
      | some d =>
        if d.isForall && d.getForallBody.isSort && !arg.consumeMData.isAny then
          constantFamily arg (d.instantiateRev f.getAppArgs)
        else arg
      | none => arg
    e.updateApp! f arg
  | e@(.forallE _ d b _) => e.updateForallE! (facts.restoreFamilies d) (facts.restoreFamilies b)
  | e@(.mdata _ b) => e.updateMData! (facts.restoreFamilies b)
  | e => e

def TypeFacts.runtimeType (facts : TypeFacts) (storage : Lean.Expr) : Except String Lean.Expr :=
  if (storage.find? fun t => t.constName?.any fun n => facts.heads[n]?.any (·.impureTrivial.isSome)).isSome then
    facts.normalizeStorage (facts.restoreFamilies storage) true
  else pure storage

end Hpl.Typed
