module

public import Hpl.Front.Typed.Types
import Hpl.Front.LcnfWalk
import Lean.Compiler.LCNF.InferType

namespace Hpl.Typed.Refine

open Lean Compiler.LCNF

private structure Context where
  types : TypeFacts
  schemes : Std.HashMap Name Scheme
  safe : NameSet
  vars : FVarIdMap Expr := {}
  joins : FVarIdMap (Array (Param .pure)) := {}
  result? : Option (FVarId × Expr) := none
  forwarded? : Option (LetDecl .pure) := none

private def Context.params (ctx : Context) (ps : Array (Param .pure)) : Context :=
  { ctx with vars := ps.foldl (fun m p => m.insert p.fvarId p.type) ctx.vars }

private def refines (weak strong : Expr) : Bool :=
  if eqvTypes weak strong then true else
  match weak, strong with
  | .mdata _ t, u => refines t u
  | t, .mdata _ u => refines t u
  | .const ``lcAny [], u => !u.isErased && !u.isVoid && (kindLevel? u).isNone
  | .app f a, .app g b => f.getAppFn.isConst && eqvTypes f.getAppFn g.getAppFn && refines f g && refines a b
  | _, _ => false

private def Context.stronger (ctx : Context) (weak : Expr) (actual? : Option Expr) : Expr := Id.run do
  let some t := actual? | return weak
  if eqvTypes weak t || t.hasLooseBVars || t.hasAnyFVar (!ctx.vars.contains ·) || !refines weak t then return weak
  return t

private def witness? (index : Nat) (formal actual : Expr) : Option Expr :=
  match formal, actual with
  | .mdata _ t, u => witness? index t u
  | t, .mdata _ u => witness? index t u
  | .bvar i, t => if i == index && !t.hasLooseBVars then some t else none
  | .app f a, .app g b => witness? index f g <|> witness? index a b
  | .forallE _ _ b _, .forallE _ _ c _ => witness? (index + 1) b c
  | _, _ => none

private def hasErasedType : Arg .pure → Bool
  | .type t => (t.find? Expr.isAny).isSome
  | .fvar _ | .erased => false

private def Context.infer? (ctx : Context) (d : LetDecl .pure) (output? : Option Expr := none) :
    Option (LetDecl .pure) := do
  let .const n us args := d.value | none
  guard (args.any hasErasedType)
  let s ← ctx.schemes[n]?
  guard (args.size == s.arity)
  let type ← (normalize (s.type.instantiateLevelParamsNoCache s.levelParams us)).toOption
  let domains := getParamTypes type
  let mut refined := args
  for arg in args, i in [:args.size] do
    let .type weak := arg | continue
    unless hasErasedType arg && (← domains[i]?).consumeMData.isSort do continue
    if let some output := output? then
      guard (ctx.safe.contains n || ctx.types.ctors.contains n)
      guard (type.getForallArity == args.size)
      let some a := witness? (args.size - 1 - i) type.getForallBody output | continue
      if !eqvTypes weak a then
        guard (refines weak a)
        guard (!(Array.range args.size).any fun j => j > i && domains[j]?.any (·.hasLooseBVar (j - 1 - i)))
        refined := refined.set! i (.type a)
      continue
    for j in [i+1:args.size] do
      let .fvar x ← args[j]? | continue
      let t ← ctx.vars.get? x
      let some a := witness? (j-1-i) (← domains[j]?) t | continue
      if eqvTypes weak a || !refines weak a then continue
      let .type prior ← refined[i]? | none
      guard (prior == weak || eqvTypes prior a)
      refined := refined.set! i (.type a)
  guard (refined != args)
  let mut subst := #[]
  let mut original := #[]
  let mut body := type
  for arg in refined, old in args do
    let .forallE _ dom rest _ := body.consumeMData | none
    if dom.hasLooseBVars && !eqvTypes (dom.instantiateRev original) (dom.instantiateRev subst) then
      let .fvar x := arg | none
      guard (eqvTypes (dom.instantiateRev subst) (← ctx.vars.get? x))
    let isType := (kindLevel? dom).isSome
    original := original.push (if isType then old.toExpr else anyExpr)
    subst := subst.push (if isType then arg.toExpr else anyExpr)
    body := rest
  let result ← (normalize (body.instantiateRev subst)).toOption
  guard (!eqvTypes (body.instantiateRev original) result && refines d.type result)
  if let some output := output? then
    guard (eqvTypes output result && eqvTypes d.type (body.instantiateRev original))
  return { d with type := result, value := .const n us refined }

private structure Inputs where
  fixed : FVarIdMap (Option Expr) := {}
  deferred : FVarIdMap (List (LetDecl .pure)) := {}
  updates : FVarIdMap (LetDecl .pure) := {}

private def Context.record (ctx : Context) (x : FVarId) (weak : Expr) (arg : Arg .pure) : StateM Inputs Unit := do
  if let some d := ctx.forwarded? then
    if arg == .fvar d.fvarId && eqvTypes d.type weak then
      let pending := ((← get).deferred.get? x).getD []
      modify fun s => { s with deferred := s.deferred.insert x (d :: pending) }
      return
  let t := match arg with | .fvar y => ctx.vars.get? y | _ => none
  let prior := (← get).fixed.get? x
  let agreed := prior.all fun before => before == t
  modify fun s => { s with fixed := s.fixed.insert x (if agreed then t else none) }

private def Context.resolve (ctx : Context) (x : FVarId) (weak : Expr) : StateM Inputs Expr := do
  let inputs ← get
  let t := ctx.stronger weak (inputs.fixed.get? x).join
  if t == weak then return weak
  let mut updates := inputs.updates
  for d in (inputs.deferred.get? x).getD [] do
    let some refined := ctx.infer? d (some t) | return weak
    updates := updates.insert d.fvarId refined
  modify fun s => { s with updates }
  return t

private def Context.fields (ctx : Context) (discr : FVarId) (n : Name)
    (ps : Array (Param .pure)) : Array (Param .pure) := Id.run do
  unless ps.any (fun p => (p.type.find? Expr.isAny).isSome) do return ps
  let some owner := ctx.vars.get? discr | return ps
  let some c := ctx.types.ctors[n]? | return ps
  unless owner.isAppOf c.info.induct do return ps
  let .ok ts := c.fieldTypes owner.getAppFn.constLevels! owner.getAppArgs | return ps
  return ps.mapIdx fun i p => { p with type := ctx.stronger p.type ts[i]? }

private def Context.localType (ctx : Context) (d : FunDecl .pure) (join : Bool) :
    StateM Inputs (Array (Param .pure) × Expr) := do
  if (d.type.find? Expr.isAny).isNone then return (d.params, d.type)
  let mut type := d.type
  let mut params := #[]
  let mut domains := #[]
  for p in d.params do
    let .forallE n dom body bi := type.consumeMData | return (d.params, d.type)
    let t ← if join && eqvTypes dom p.type then ctx.resolve p.fvarId dom else pure dom
    domains := domains.push (n, t, bi)
    params := params.push (if t == dom then p else { p with type := t })
    type := body
  if !join then type ← ctx.resolve d.fvarId type
  let refined := domains.foldr (fun (n, dom, bi) t => Expr.forallE n dom t bi) type
  return if eqvTypes refined d.type then (d.params, d.type) else (params, refined)

private abbrev M := StateM Inputs (Code .pure)

private def step (ctx : Context) (node : Code .pure) (fc : Lcnf.F (Context → M)) : M := do
  match fc with
  | .let d k =>
    let d := (ctx.infer? d).getD d
    let forwarded? := do
      let .const _ _ args := d.value | none
      guard (args.any hasErasedType)
      let .let _ next := node | none
      match next with
      | .jmp _ as => guard (as.count (.fvar d.fvarId) == 1)
      | .return x => guard (x == d.fvarId)
      | _ => none
      return d
    return .let d (← k { ctx with vars := ctx.vars.insert d.fvarId d.type, forwarded? })
  | .jp d inner k =>
    let next ← k { ctx with joins := ctx.joins.insert d.fvarId d.params }
    let (ps, type) ← ctx.localType d true
    return .jp ⟨d.fvarId, d.binderName, ps, type, ← inner (ctx.params ps)⟩ next
  | .fun d inner k =>
    let body ← inner { ctx.params d.params with joins := {}, result? := some (d.fvarId, d.type.getForallBody) }
    let (ps, type) ← ctx.localType d false
    return .fun ⟨d.fvarId, d.binderName, ps, type, body⟩ (← k { ctx with vars := ctx.vars.insert d.fvarId type })
  | .jmp x args =>
    for p in (ctx.joins.get? x).getD #[], arg in args do
      if (p.type.find? Expr.isAny).isSome then
        ctx.record p.fvarId p.type arg
    return .jmp x args
  | .cases c alts =>
    let alts ← alts.mapM fun (alt, k) => do
      match alt with
      | .default _ => return Alt.default (← k ctx)
      | .alt n ps _ =>
        let ps := ctx.fields c.discr n ps
        return Alt.alt n ps (← k (ctx.params ps))
    return .cases ⟨c.typeName, c.resultType, c.discr, alts⟩
  | .ret x =>
    if let some (f, t) := ctx.result? then ctx.record f t (.fvar x)
    return .return x
  | .unreach t => return .unreach t

public def locals (types : TypeFacts) (schemes : Std.HashMap Name Scheme) (safe : NameSet)
    (d : Decl .pure) : Decl .pure :=
  match d.value with
  | .extern _ => d
  | .code c =>
    let ctx : Context := { types, schemes, safe }
    let (code, inputs) := (Lcnf.walk step (ctx.params d.params) c).run {}
    let code := if inputs.updates.isEmpty then code else
      Lcnf.mapLets (fun l next => .let ((inputs.updates.get? l.fvarId).getD l) next) code
    { d with value := .code code }

end Hpl.Typed.Refine
