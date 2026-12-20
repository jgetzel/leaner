module

public import Hpl.Front.Typed.LowerPrimitive

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

structure CaptureSlot where
  caller : Name
  role : Role
  substitution : Expr
  expected : View
  formal : Expr
  deriving BEq

structure ClosureKey where
  private mk ::
  caller : Name
  name : Name
  levels : List Level
  fixed : Array CaptureSlot
  residual : Scheme
  deriving BEq

def ClosureKey.rebind (k : ClosureKey) (caller : Name) (ids : FVarIdMap FVarId) :
    Except String ClosureKey := do
  let rename (t : Expr) : Except String Expr := do
    if t.hasAnyFVar (fun x => !ids.contains x) then
      throw s!"missing type capture for closure `{k.name}` at {t}"
    return t.replace fun
      | .fvar x => (ids.get? x).map mkFVar
      | _ => none
  let residual := { k.residual with
    type := ← rename k.residual.type
    formal? := ← k.residual.formal?.mapM rename }
  return { k with caller, residual }

inductive CallTarget where
  | named (name : Name) (scheme : Scheme)
  | known (closure : ClosureKey)
  | boxed (callee : Binder)
  | jump (id : FVarId) (scheme : Scheme)
  deriving BEq

structure BoxedTail where
  start : Nat
  callee : View
  dynamic? : Option DynamicCall
  result : View
  deriving BEq

structure CallPlan where
  target : CallTarget
  form : CallForm
  positions : Array Position
  entryResult? : Option EntryResult
  tail? : Option BoxedTail
  partial? : Option ClosureKey
  deriving BEq

def CallPlan.passed (plan : CallPlan) : Array Position :=
  plan.positions.filter Position.passed

def CallPlan.entryIndex? (plan : CallPlan) (index : Nat) : Option Nat := do
  guard (index < plan.positions.size && plan.tail?.all (index < ·.start))
  match plan.target with
  | .known k => return k.fixed.size + index
  | .named .. | .jump .. => return index
  | .boxed _ => none

private def captureSlot (caller : Name) (op : Operand) : CaptureSlot :=
  ⟨caller, op.role, op.substitution, op.expected, op.formal⟩

private def CallTarget.scheme : CallTarget → Scheme
  | .named _ s | .jump _ s => s
  | .known k => k.residual
  | .boxed b => b.scheme

private def CallTarget.replay (target : CallTarget) (types : TypeFacts) (scope : Scope)
    (app : Application) : Except String Application := do
  let args := app.args.map (·.arg)
  match app.levels with
  | .known levels => target.scheme.apply types scope levels args
  | .ofMajor _ owner _ =>
    let .named name scheme := target | throw "scoped universes require a named primitive"
    Primitive.applyGetter types scope owner name scheme args

def CallTarget.check (target : CallTarget) (caller : Name) (types : TypeFacts) (scope : Scope)
    (app : Application) : Except String CallPlan := do
  let expected ← target.replay types scope app
  unless expected == app do throw "application disagrees with its target scheme"
  let form ← match target with
    | .named .. => pure (if app.residual.arity == 0 then CallForm.direct else .boxed)
    | .jump id s => do
      unless app.args.size == s.arity do throw s!"jump {id.name} expects {s.arity} arguments"
      pure .jump
    | .known k => do
      unless k.caller == caller do throw s!"out-of-scope closure for {k.name}"
      pure .boxed
    | .boxed b => do
      unless scope.get? b.fvarId == some b do throw s!"out-of-scope boxed callee {b.fvarId.name}"
      pure .boxed
  let partial? : Option ClosureKey ← if app.residual.arity == 0 then pure none else do
    let .known levels := app.levels | throw "partial application with unknown universes"
    let slots := app.args.map (captureSlot caller)
    match target with
    | .named n _ => pure (some ⟨caller, n, levels, slots, app.residual⟩)
    | .known k => pure (some { k with fixed := k.fixed ++ slots, residual := app.residual })
    | _ => throw "partial application without a known closure entry"
  let tail? : Option BoxedTail ← if app.extra == 0 then pure none else do
    let some entry := app.entryResult? | throw "boxed tail without an entry result"
    pure (some ⟨app.args.size - app.extra, entry.instantiated, app.dynamic?, app.result⟩)
  return { target, form, positions := app.allPositions form, entryResult? := app.entryResult?, tail?, partial? }

end Hpl.Typed
