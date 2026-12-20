module

public import Lean.Compiler.LCNF.Basic
import Hpl.Front.Typed.Types
import Lean.Util.CollectFVars
import Hpl.Front.LcnfWalk

namespace Hpl.Typed

open Lean Lean.Compiler.LCNF

public structure Captures where
  types : Array FVarId
  values : Array FVarId
  deriving BEq, Inhabited

public abbrev CapturePlan := Std.HashMap FVarId Captures

namespace CapturePlan

private abbrev Vars := Std.TreeMap Nat FVarId

private structure Binding where
  index : Nat
  isType : Bool
  deps : Vars

private structure Free where
  types : Vars := {}
  values : Vars := {}

private structure Scope where
  vars : Std.HashMap FVarId Binding := {}
  joins : Std.HashMap FVarId Nat := {}
  outer : Nat := 0

private structure State where
  seen : Std.HashSet FVarId := {}
  plan : CapturePlan := {}
  free : Free := {}

private abbrev M := StateT State (Except String)

private def fresh (x : FVarId) : M Unit := do
  if (← get).seen.contains x then throw s!"duplicate LCNF binder {x.name}"
  modify fun s => { s with seen := s.seen.insert x }

private def Scope.lookup (r : Scope) (x : FVarId) : M Binding := do
  let some b := r.vars[x]? | throw s!"out of scope LCNF variable {x.name}"
  return b

private def Scope.use (r : Scope) (f : Free) : M Unit := do
  if r.outer == 0 then return
  let add (acc xs : Vars) := xs.foldl (fun a i x => if i < r.outer then a.insert i x else a) acc
  modify fun s => { s with free := {
    types := add s.free.types f.types
    values := add s.free.values f.values
  } }

private def Scope.useType (r : Scope) (t : Expr) : M Vars := do
  if t.hasLooseBVars || t.hasMVar then throw s!"unbound variable in LCNF type {t}"
  if !t.hasFVar then return {}
  let mut deps : Vars := {}
  for x in (collectFVars {} t).fvarIds do
    let b ← r.lookup x
    unless b.isType do throw s!"value {x.name} in LCNF type {t}"
    deps := (deps.insert b.index x).union b.deps
  r.use { types := deps }
  return deps

private def Scope.useVar (r : Scope) (x : FVarId) : M Unit := do
  let b ← r.lookup x
  if b.index >= r.outer then return
  modify fun s =>
    let types := s.free.types.union b.deps
    let values := s.free.values
    let free := if b.isType then ⟨types.insert b.index x, values⟩ else ⟨types, values.insert b.index x⟩
    { s with free }

private def Scope.useArgs (r : Scope) (args : Array (Arg .pure)) : M Unit :=
  args.forM fun
    | .fvar x => r.useVar x
    | .type t => discard (r.useType t)
    | .erased => pure ()

private def Scope.useValue (r : Scope) : LetValue .pure → M Unit
  | .lit .. | .erased => pure ()
  | .proj _ _ x => r.useVar x
  | .const _ _ args => r.useArgs args
  | .fvar x args => do r.useVar x; r.useArgs args

private def Scope.bind (r : Scope) (x : FVarId) (t : Expr) (deps : Vars) : M Scope := do
  fresh x
  let b := ⟨r.vars.size, (kindLevel? (← ofExcept (normalize t))).isSome, deps⟩
  return { r with vars := r.vars.insert x b }

private def Scope.params (r : Scope) (ps : Array (Param .pure)) : M Scope :=
  ps.foldlM (init := r) fun r p => do r.bind p.fvarId p.type (← r.useType p.type)

private def Scope.function (r : Scope) (d : FunDecl .pure)
    (body k : Scope → M Unit) : M Unit := do
  let saved ← modifyGet fun s => (s.free, { s with free := {} })
  let inner := { r with outer := r.vars.size, joins := {} }
  let deps ← inner.useType d.type
  body (← inner.params d.params)
  let free ← modifyGet fun s => (s.free, { s with free := saved })
  r.use free
  let captures := ⟨free.types.valuesArray, free.values.valuesArray⟩
  modify fun s => { s with plan := s.plan.insert d.fvarId captures }
  k (← r.bind d.fvarId d.type deps)

private def step (r : Scope) (_ : Code .pure) : Lcnf.F (Scope → M Unit) → M Unit
  | .let d k => do
    r.useValue d.value
    k (← r.bind d.fvarId d.type (← r.useType d.type))
  | .fun d b k => r.function d b k
  | .jp d b k => do
    fresh d.fvarId
    discard (r.useType d.type)
    b (← r.params d.params)
    k { r with joins := r.joins.insert d.fvarId d.params.size }
  | .jmp x args => do
    let some arity := r.joins[x]? | throw s!"out of scope LCNF join {x.name}"
    if args.size != arity then
      throw s!"LCNF jump to {x.name} expects {arity} arguments, got {args.size}"
    r.useArgs args
  | .cases c alts => do
    r.useVar c.discr
    discard (r.useType c.resultType)
    for (alt, k) in alts do k (← r.params alt.getParams)
  | .ret x => r.useVar x
  | .unreach t => discard (r.useType t)

private def analyze (d : Decl .pure) : M CapturePlan := do
  let r : Scope := {}
  discard (r.useType d.type)
  let r ← r.params d.params
  d.value.forCodeM (Lcnf.walk step r)
  return (← get).plan

end CapturePlan

public def capturePlan (d : Decl .pure) : Except String CapturePlan :=
  ((CapturePlan.analyze d).run' {}).mapError fun e => s!"{d.name}: {e}"

end Hpl.Typed
