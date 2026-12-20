module

public import Hpl.Front.Typed.Base

public section

namespace Hpl.Typed.Primitive

open Lean Lean.Compiler.LCNF

inductive Role where
  | parameter (index : Nat)
  | field (index : Nat)
  | proof (index : Nat)
  | major
  | trailing (index : Nat)
  deriving BEq, Repr

def quotientPayload : BaseIntrinsicKind → Role
  | .quotMk => .field 0
  | .quotInv => .major

inductive Recipe where
  | input (role : Role)
  | quot (kind : BaseIntrinsicKind)
  | erased
  | nat (n : Nat)
  | call (fn : Name) (args : Array Recipe)
  | delay (domain : Lean.Expr) (body : Recipe)
  | apply (fn : Recipe) (args : Array Role)
  | eta (source : Name) (remaining : Array Role) (body : Recipe)

def Recipe.refs : Recipe → Array Name
  | .input _ | .quot _ | .erased | .nat _ => #[]
  | .call fn args => (args.attach.flatMap fun a => a.val.refs).push fn
  | .delay _ body | .apply body _ | .eta _ _ body => body.refs
decreasing_by
  all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem a.property; simp; omega)

structure Field where
  projection? : Option Name
  read : Recipe

structure Constructor where
  name : Name
  pack : Recipe
  fields : Array Field
  branch? : Option Bool := none

inductive SlotResult where
  | element
  | container (name : Name) (packSymbol readSymbol : String)

structure Contract where
  numParams : Nat
  ctors : Array Constructor
  test? : Option Recipe := none
  slotGetter? : Option (Name × SlotResult) := none

private def inputs (n : Nat) : Array Recipe :=
  (Array.range n).map fun i => .input (.parameter i)

private def wrapper (ctor getter : Name) (slot? : Option SlotResult := none) (delayAs? : Option Name := none)
    (proofs : Array Name := #[]) : Contract :=
  let numParams := if slot?.isSome then 1 else 0
  let params := inputs numParams
  let call := Recipe.call getter (params.push (.input .major))
  let read := if delayAs?.isSome then Recipe.delay (mkConst ``PUnit [.one]) call else call
  let fields := #[Field.mk (some (delayAs?.getD getter)) read] ++ proofs.map fun n => ⟨some n, .erased⟩
  let args := params.push (.input (.field 0)) ++ Array.replicate proofs.size .erased
  { numParams, ctors := #[{ name := ctor, pack := .call ctor args, fields }]
    slotGetter? := slot?.map (getter, ·) }

private def predOf (x : Recipe) : Recipe := .call ``Nat.sub #[x, .nat 1]

private def naturals : Contract :=
  { numParams := 0
    test? := some (.call ``Nat.decEq #[.input .major, .nat 0])
    ctors := #[
      { name := ``Nat.zero, pack := .nat 0, fields := #[], branch? := some true },
      { name := ``Nat.succ, pack := .call ``Nat.add #[.input (.field 0), .nat 1],
        fields := #[⟨none, predOf (.input .major)⟩], branch? := some false }] }

private def integers : Contract :=
  let magnitude := Recipe.call ``Int.natAbs #[.input .major]
  let ctor (name : Name) (negative : Bool) : Constructor :=
    { name, pack := .call name #[.input (.field 0)], branch? := some negative,
      fields := #[⟨none, if negative then predOf magnitude else magnitude⟩] }
  { numParams := 0
    test? := some (.call ``Int.decLt #[.input .major, .call ``Int.ofNat #[.nat 0]])
    ctors := #[ctor ``Int.ofNat false, ctor ``Int.negSucc true] }

def contract? : Name → Option Contract
  | ``Nat => some naturals
  | ``Int => some integers
  | ``Quot => some { numParams := 2, ctors := #[
      { name := ``Quot.mk, pack := .quot .quotMk, fields := #[⟨some ``Quot.lcInv, .quot .quotInv⟩] }] }
  | ``UInt8 => some (wrapper ``UInt8.ofBitVec ``UInt8.toBitVec)
  | ``UInt16 => some (wrapper ``UInt16.ofBitVec ``UInt16.toBitVec)
  | ``UInt32 => some (wrapper ``UInt32.ofBitVec ``UInt32.toBitVec)
  | ``UInt64 => some (wrapper ``UInt64.ofBitVec ``UInt64.toBitVec)
  | ``USize => some (wrapper ``USize.ofBitVec ``USize.toBitVec)
  | ``Array => some (wrapper ``Array.mk ``Array.toList (some (.container ``List "lean_array_mk" "lean_array_to_list")))
  | ``ByteArray => some (wrapper ``ByteArray.mk ``ByteArray.data)
  | ``FloatArray => some (wrapper ``FloatArray.mk ``FloatArray.data)
  | ``String => some (wrapper ``String.ofByteArray ``String.toByteArray (proofs := #[``String.isValidUTF8]))
  | ``Float => some (wrapper ``Float.ofModel ``Float.toModel)
  | ``Float32 => some (wrapper ``Float32.ofModel ``Float32.toModel)
  | ``Thunk => some (wrapper ``Thunk.mk ``Thunk.get (some .element) (some ``Thunk.fn))
  | ``Task => some (wrapper ``Task.pure ``Task.get (some .element))
  | _ => none

structure Inputs where
  typeName : Name
  args : Array (Role × Arg .pure)

def isOpaqueMajor (type : Lean.Expr) : Bool :=
  type.isAny || type.isConstOf ``NonScalar || type.isConstOf ``PNonScalar

def Inputs.resolve (inputs : Inputs) (ownerType : Lean.Expr) (role : Role) : Except String (Arg .pure) := do
  if let some (_, arg) := inputs.args.find? (·.1 == role) then return arg
  if let .parameter i := role then
    let type := ownerType.consumeMData
    if type.isAppOf inputs.typeName then
      if let some arg := type.getAppArgs[i]? then return .type arg
    if isOpaqueMajor type then return .type anyExpr
  throw s!"missing {repr role} for primitive '{inputs.typeName}'"

structure ValuePlan extends Inputs where
  ctor : Name
  field? : Option Nat
  value : Recipe

def ValuePlan.refs (plan : ValuePlan) : Array Name := plan.value.refs

private def fieldRole (i : Nat) (field : Field) : Role :=
  match field.read with
  | .erased => .proof i
  | _ => .field i

private def Field.application? (field : Field) (fn : Name) : Option Recipe := do
  if field.projection? == some fn then return field.read
  let .delay _ (.call getter args) := field.read | none
  guard (getter == fn)
  return .call getter args

private def application? (fn : Name) (args : Array (Arg .pure)) :
    Except String (Option ValuePlan) := do
  let typeName := fn.getPrefix
  let some contract := contract? typeName | return none
  let params := (Array.range contract.numParams).map Role.parameter
  let plan (ctor : Name) (field? : Option Nat) (roles : Array Role) (body : Recipe) : ValuePlan :=
    let tail := (Array.range (args.size - roles.size)).map Role.trailing
    let supplied := (roles ++ tail).zip args
    let value := Id.run do
      if args.size < roles.size then return Recipe.eta fn (roles.extract args.size) body
      if body matches .erased then return Recipe.erased
      if let .quot kind := body then
        if let some (_, arg) := supplied.find? (·.1 == quotientPayload kind) then
          if arg.toLetValue matches .erased then return Recipe.erased
      return if tail.isEmpty then body else Recipe.apply body tail
    { typeName, args := supplied, ctor, field?, value }
  for ctor in contract.ctors do
    if fn == ctor.name then
      let roles := params ++ ctor.fields.mapIdx fieldRole
      if args.size > roles.size then
        throw s!"primitive constructor '{fn}' expects at most {roles.size} arguments, got {args.size}"
      return some (plan ctor.name none roles ctor.pack)
    for h : i in *...ctor.fields.size do
      let some read := ctor.fields[i].application? fn | continue
      return some (plan ctor.name (some i) (params.push .major) read)
  return none

def value? : LetValue .pure → Except String (Option ValuePlan)
  | .const fn _ args => application? fn args
  | .proj typeName i x => do
    let some contract := contract? typeName | return none
    let #[ctor] := contract.ctors | throw s!"projection on multi-constructor primitive '{typeName}'"
    let some field := ctor.fields[i]? | throw s!"no field {i} on primitive '{typeName}'"
    return some {
      typeName, args := #[(.major, .fvar x)], ctor := ctor.name, field? := some i,
      value := field.read }
  | _ => pure none

structure CasesPlan extends Inputs where
  test? : Option Recipe
  arms : Array (Option Constructor)

def CasesPlan.refs (plan : CasesPlan) : Array Name :=
  let test := (plan.test?.map Recipe.refs).getD #[]
  test ++ plan.arms.flatMap fun
    | some ctor => ctor.fields.flatMap (·.read.refs)
    | none => #[]

def cases? (c : Cases .pure) : Except String (Option CasesPlan) := do
  let some contract := contract? c.typeName | return none
  let mut arms := #[]
  let mut seen := #[]
  for alt in c.alts do
    match alt with
    | .default _ =>
      if arms.any Option.isNone then throw s!"duplicate default arm on primitive '{c.typeName}'"
      arms := arms.push none
    | .alt name ps _ =>
      let some ctor := contract.ctors.find? (·.name == name)
        | throw s!"unknown arm '{name}' on primitive '{c.typeName}'"
      if seen.contains name then throw s!"duplicate primitive arm '{name}'"
      unless ctor.fields.size == ps.size do
        throw s!"primitive arm '{name}' expects {ctor.fields.size} fields, got {ps.size}"
      seen := seen.push name
      arms := arms.push (some ctor)
  if arms.isEmpty || (contract.test?.isNone && arms.size != 1) then
    throw s!"invalid alternatives on primitive '{c.typeName}'"
  return some { typeName := c.typeName, args := #[(.major, .fvar c.discr)], test? := contract.test?, arms }

end Hpl.Typed.Primitive
