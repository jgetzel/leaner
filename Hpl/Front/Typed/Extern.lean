module

public import Hpl.Front.Typed.Closure
public import Hpl.Front.Typed.Transport
import Hpl.Front.IR.Array
import Hpl.Front.PrimSym
import Hpl.Front.Import.Ty

public section

namespace Hpl.Typed

open Lean Compiler.LCNF Transport

namespace Extern

def runtimeParameter? (facts : Facts) (decl : Name) (scheme : Scheme) (index : Option Nat) : Option Nat := do
  discard (Provenance.runtimeSymbol? facts.abi[decl]? facts.standard[decl]?)
  let domains := getParamTypes scheme.type
  let depth := index.getD scheme.arity
  guard (domains.size == scheme.arity && depth ≤ scheme.arity)
  let mut t := (domains[depth]?.getD scheme.type.getForallBody).consumeMData
  while !t.isBVar do
    let head ← facts.types.heads[← t.getAppFn.constName?]?
    let info ← head.impureTrivial
    guard (head.implementation.isNone && t.getAppNumArgs == info.numParams)
    t := (← (facts.types.liveField t info).toOption).consumeMData
  guard (t.bvarIdx! < depth)
  let i := depth - t.bvarIdx! - 1
  guard (← domains[i]?).consumeMData.isSort
  return i

private structure Port where
  index : Option Nat
  view : View
  formal : Lean.Expr
  layout : Ty
  abi : Ty
  borrow : Bool

private def port? (facts : Facts) (decl : Name) (index : Option Nat) (v : View) (formal : Lean.Expr) :
    Option Port := do
  guard (specializes formal v.storage)
  let b ← (checkBoundary facts decl index formal).toOption
  let abi ← Import.ofImpure? b.impure
  let layout ← facts.layouts[v.storage]?
  guard (v.role == .value && b.impure != ImpureType.erased)
  return ⟨index, v, formal, layout, abi, b.borrow⟩

private structure Direct where
  arguments : Array (Prim.Role × Port)
  result : Port

private def direct? (facts : Facts) (decl : Name) (call : CallPlan) (roles : List Prim.Role) : Option Direct := do
  let .named n scheme := call.target | none
  guard (n == decl && call.form == .direct && call.partial?.isNone)
  let entry ← facts.abi[n]?
  let sig ← entry.impureSig? <|> entry.publicSig?
  guard (entry.attrs.runtime && entry.attrs.cffi.isNone && sig.params.size == scheme.arity)
  guard (roles.length == scheme.arity && call.positions.size >= scheme.arity)
  let mut arguments := #[]
  for role in roles, p in call.positions, i in [:scheme.arity] do
    guard (p.index == i && p.convention == .direct)
    let operand := p.operand
    match role with
    | .ty | .prf =>
      guard (operand.role == (if role == .ty then .type else .erased))
      guard ((← sig.params[i]?).type == ImpureType.erased)
    | _ =>
      guard (operand.role == .value)
      let v ← port? facts n (some i) operand.expected operand.formal
      arguments := arguments.push (role, v)
  let res ← call.entryResult?
  let result ← port? facts n none res.instantiated res.formal
  return { arguments, result }

private def wordPort (v : Port) (word : Bool) : Bool :=
  if word then v.view.storage.isConstOf ``Int && v.layout == .int && v.abi == .obj
  else v.layout.sameRep v.abi

private def Direct.integer? (d : Direct) (op : IntOp) : Option Native := do
  let (_, inputs, output) := op.word
  guard (inputs.length == d.arguments.size && wordPort d.result output)
  for (_, arg) in d.arguments, input in inputs do guard (wordPort arg input)
  return .int op

section

local instance : BEq Ty := ⟨Ty.sameStorage⟩

private def Direct.array? (d : Direct) (ev : Nested.Evidence) (op : AOp) (index : Option Nat) :
    Option (Native × Bool) := do
  let array ← match op.arrayArg with
    | some i => d.arguments[i]?.map (·.2)
    | none => some d.result
  let key := array.view.storage
  guard (key.isAppOfArity ``Array 1 && (← Nested.knownLayout? ev.cx ev.memo key) == array.layout)
  let elem := key.appArg!
  let layout ← Nested.knownLayout? ev.cx ev.memo elem
  let (native, stored) ← match array.layout with
    | .arr e => do
      guard (e == layout && e.elemPlace.supports op)
      pure (Native.arr op e, e)
    | .obj => pure (Native.slots op, Ty.obj)
    | _ => catchall% none
  let inputs := op.argTys stored
  guard (inputs.length == d.arguments.size)
  let mut slot := false
  for (role, arg) in d.arguments, ty in inputs do
    match role with
    | .arr | .arr2 =>
      guard (arg.view.storage == key && arg.abi == .obj && ty == .arr stored)
    | .val | .dflt =>
      guard (arg.view.storage == elem && arg.layout == layout && arg.abi == .obj)
      guard (ty == layout || ty == .obj)
      if index == arg.index then slot := ty == .obj
    | _ => guard (ty.sameRep arg.abi && ty.sameRep arg.layout)
  let r := d.result
  let out := op.resAt stored array.layout
  if r.formal.consumeMData.isAny then
    guard (r.view.storage == elem && r.layout == layout && r.abi == .obj && out == stored)
    if index.isNone then slot := out == .obj
  else if r.formal.isAppOfArity ``Array 1 then
    guard (r.view.storage == key && r.abi == .obj && out == array.layout)
  else guard (out.sameRep r.abi && out.sameRep r.layout)
  return (native, slot)

private def Port.pointerArray (p : Port) (ev : Nested.Evidence) : Bool :=
  let t := p.view.storage
  p.abi == .obj && p.formal.isAppOfArity ``Array 1 && t.isAppOfArity ``Array 1 &&
    Nested.knownLayout? ev.cx ev.memo t == some p.layout &&
    (p.layout == .obj || p.layout.place == .array true)

private def Direct.arrayMark? (d : Direct) (ev : Nested.Evidence) (op : PrimOp) : Option Native := do
  let dst ← match op, d.arguments with
    | .markLinear .arr, #[(.arr, dst)] => some dst
    | .propagateMark .arr, #[(.arr, src), (.arr2, dst)] => do
      guard (src.borrow && src.pointerArray ev)
      pure dst
    | _, _ => none
  guard (!dst.borrow && dst.pointerArray ev && d.result.pointerArray ev)
  guard (dst.view == d.result.view && dst.formal == d.result.formal)
  return .arrayMark op

end

private structure Wrapper where
  owner : Name
  read : Bool := false
  delayed : Bool := false
  borrow : Bool := false

private def wrapper? : String → Option Wrapper
  | "lean_mk_thunk" => some { owner := ``Thunk, delayed := true }
  | "lean_thunk_pure" => some { owner := ``Thunk }
  | "lean_task_pure" => some { owner := ``Task }
  | "lean_thunk_get_own" => some { owner := ``Thunk, read := true, borrow := true }
  | "lean_task_get_own" => some { owner := ``Task, read := true }
  | _ => none

private def Direct.wrapper? (d : Direct) (ev : Nested.Evidence) (w : Wrapper) (index : Option Nat) :
    Option Bool := do
  let #[(.val, arg)] := d.arguments | none
  guard (arg.borrow == w.borrow && arg.abi == .obj && d.result.abi == .obj)
  let (cell, value) := if w.read then (arg, d.result) else (d.result, arg)
  guard (cell.layout == .obj && cell.formal == mkApp (mkConst w.owner) anyExpr)
  let t := cell.view.storage
  guard (t.isAppOfArity w.owner 1 && !t.appArg!.isAny)
  let elem := t.appArg!
  let layout ← Nested.knownLayout? ev.cx ev.memo elem
  guard (Ty.leg {} true layout != .image)
  if w.delayed then
    let thunk (t : Lean.Expr) (result : Lean.Expr) :=
      t.isForall && t.bindingDomain!.isConstOf ``PUnit && t.bindingBody! == result
    guard (value.layout == .obj && thunk value.formal anyExpr && thunk value.view.storage elem)
    return false
  guard (value.formal.isAny && value.view.storage == elem && value.layout == layout)
  return index == value.index

end Extern

def CallPlan.nativeAt? (call : CallPlan) (facts : Facts) (e : Endpoint) : Option (Native × Endpoint) := do
  let .boundary decl index := e.convention | none
  let symbol ← facts.standard[decl]?
  let wrapper := Extern.wrapper? symbol
  let row := Prim.row? decl
  let roles ← if wrapper.isSome then some [Prim.Role.ty, .val] else do
    let r ← row
    guard (r.op.sym? == some symbol && (r.op matches .arr .arr _ | .int _ | .markLinear .arr | .propagateMark .arr))
    pure (r.layout decl)
  let direct ← Extern.direct? facts decl call roles
  let port ← match index with
    | some i => (direct.arguments.find? (·.2.index == some i)).map (·.2)
    | none => some direct.result
  guard (port.view == e.view && port.formal == e.formal)
  let ev ← facts.nested?
  let (native, slot) ← match wrapper, row.map Prim.Row.op with
    | some w, _ => do pure (Native.wrapper symbol, ← direct.wrapper? ev w index)
    | _, some (.arr .arr op) => direct.array? ev op index
    | _, some op@(.markLinear .arr) | _, some op@(.propagateMark .arr) => do
      pure (← direct.arrayMark? ev op, false)
    | _, some (.int op) => do
      guard ev.cx.pol.flags.int
      pure (← direct.integer? op, false)
    | _, _ => none
  return (native, ⟨e.view, e.view.storage, if slot then .slot else .native⟩)

end Hpl.Typed
