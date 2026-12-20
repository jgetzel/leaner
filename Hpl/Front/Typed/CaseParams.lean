module

public import Hpl.Front.Typed.Program

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

structure CaseScope where
  params : Array CaseParameter := #[]
  scope : Scope := {}
  possible : FVarIdMap (Array Name) := {}

def CaseScope.bind (s : CaseScope) (b : Binder) : CaseScope :=
  if s.params.isEmpty then s else { s with scope := s.scope.insert b.fvarId b }

def CaseScope.branch (s : CaseScope) (types : TypeFacts) (n : Name) (x : FVarId)
    (alts : Array (Option Arm × Body)) (a : Option Arm) : CaseScope := Id.run do
  if s.params.isEmpty then return s
  if let some arm := a then
    return arm.params.foldl CaseScope.bind { s with possible := s.possible.insert x #[arm.cell.ctor] }
  let some head := types.heads[n]? | return s
  let ctors := (s.possible.get? x).getD head.ctors
  let rest := ctors.filter fun ctor => !alts.any (·.1.any (·.cell.ctor == ctor))
  return { s with possible := s.possible.insert x rest }

private def CaseParameter.owner? (p : CaseParameter) (s : CaseScope) (types : TypeFacts) : Option Expr := do
  let major ← s.scope.get? p.major
  guard (major.view.logical.consumeMData.isAppOf p.induct)
  let head ← types.heads[p.induct]?
  let mut owner := none
  for ctor in (s.possible.get? p.major).getD head.ctors do
    let (_, t) ← p.types.find? (·.1 == ctor)
    guard (owner.all (· == t))
    owner := some t
  owner

def CaseScope.projection? (s : CaseScope) (types : TypeFacts) (x : FVarId) (f : Field) : Option View := do
  guard (!s.params.isEmpty && f.view.logical.isAny && f.formal.isAny)
  guard (← s.scope.get? x).view.logical.isAny
  let mut refined := none
  for p in s.params do
    if p.param != x then continue
    let some t := p.owner? s types | continue
    guard (refined.all (· == t))
    refined := some t
  let owner ← refined
  let c ← types.ctors[f.ctor]?
  guard (owner.isAppOf c.info.induct)
  let cell ← (types.cell f.ctor owner).toOption
  for trivial in [cell.trivial, cell.impureTrivial] do
    let some t := trivial | none
    guard (t.ctorName == f.ctor && t.fieldIdx == f.index)
  let field ← cell.fields[f.index]?
  let v ← (view types.storage s.scope field.view.logical).toOption
  guard (field.formal == f.formal && v.role == .value && (v.storage.isAny || v.storage.isForall))
  return v

end Hpl.Typed
