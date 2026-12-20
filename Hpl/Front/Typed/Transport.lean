module

public import Hpl.Front.Typed.Types
public import Hpl.Front.Typed.Input
public import Hpl.Front.Typed.Nested
public import Hpl.Front.Typed.Provenance
public import Hpl.Front.IR.Ext
import Hpl.Front.CodeKit
import Hpl.Front.Import.Lty
import Lean.Compiler.LCNF.InferType

public section

open Lean Compiler.LCNF

namespace Hpl.Typed.Transport

inductive Convention where
  | native
  | slot
  | boundary (decl : Name) (index : Option Nat)
  deriving BEq, Hashable

structure Endpoint where
  view : View
  formal : Lean.Expr
  convention : Convention := .native
  deriving BEq, Hashable

inductive Direction where
  | pack
  | unpack
  deriving BEq, Hashable

inductive Access where
  | value
  | constRead
  | tag
  deriving BEq, Hashable

structure Boundary where
  formal : Lean.Expr
  decl : Name
  symbol : String
  index : Option Nat
  borrow : Bool
  impure : Lean.Expr
  access : Access
  deriving BEq, Hashable

section
local instance : BEq Ty := ⟨Ty.sameStorage⟩

structure ImageKey where
  boundary : Boundary
  internal : Endpoint
  layout : Ty
  direction : Direction
  deriving BEq, Hashable

end

inductive Image where
  | slot
  | array
  | recursive
  deriving BEq

abbrev ImageRule := Option CallPlan → Option Image

structure Facts where
  types : TypeFacts
  abi : Std.HashMap Name AbiEntry := {}
  standard : Std.HashMap Name String := {}
  cffi : Std.HashMap Name ExtKind := {}
  layouts : Std.HashMap Lean.Expr Ty := {}
  data : Ty.Datas := {}
  nested? : Option Nested.Evidence := none
  images : Std.HashMap ImageKey ImageRule := {}

def Facts.image? (facts : Facts) (key : ImageKey) (call? : Option CallPlan) : Option Image := do
  (← facts.images[key]?) call?

def Facts.ofInput (input : Input) : Facts :=
  let standard : Std.HashMap Name String := input.base.decls.foldl (init := {}) fun symbols d =>
    match d.decl.value with
    | .extern data =>
      match getExternEntryFor data `c with
      | some (.standard _ symbol) => symbols.insert d.decl.name symbol
      | _ => symbols
    | .code _ => symbols
  { types := input.types, abi := input.abi, standard }

inductive Operation where
  | identity
  | retag
  | cffi
  | rebuild (src dst : Ty)
  | scalar (direction : Direction)
  | outer (direction : Direction)
  | image (direction : Direction)
  deriving BEq

inductive Native where
  | arr (op : AOp) (elem : Ty)
  | slots (op : AOp)
  | arrayMark (op : PrimOp)
  | int (op : IntOp)
  | wrapper (symbol : String)
  deriving BEq

structure Port where
  endpoint : Endpoint
  physical : Ty
  rawSlot : Bool
  inline? : Option Ty := none
  arrayImage : Bool := false
  deriving BEq

structure Plan where
  source : Port
  target : Port
  castFrom? : Option View
  layout : Ty
  operation : Operation
  boundary? : Option Boundary := none
  native? : Option Native := none
  deriving BEq

def Endpoint.inSlot (e : Endpoint) : Bool :=
  e.convention == .slot || e.formal.consumeMData.isAny

def Facts.physical (facts : Facts) (storage : Lean.Expr) : Except String Ty := do
  let t := storage.consumeMData
  if t.isAny || t.isForall || t.isErased || t.isVoid then return .obj
  let some ty := facts.nested?.bind (fun ev => (ev.cx.decls.ty storage).join)
    | throw s!"missing physical type for {storage}"
  return ty

def Endpoint.port (e : Endpoint) (facts : Facts) : Except String Port := do
  let physical ← if e.inSlot then pure Ty.obj else facts.physical e.formal
  let rawSlot ← match e.convention with
    | .boundary .. => pure (← facts.types.runtimeType e.formal).consumeMData.isAny
    | .native | .slot => pure e.inSlot
  return { endpoint := e, physical, rawSlot }

inductive FieldAccess where
  | alias
  | slot (s : Slot)
  | erased

def Facts.fieldAccess (facts : Facts) (f : Field) : Except String FieldAccess := do
  if f.location matches .spilled .. then throw s!"unsupported spill for `{f.ctor}` field {f.index}"
  let c ← facts.types.constructor f.ctor
  let some h := facts.types.heads[c.info.induct]? | throw s!"missing owner for `{f.ctor}`"
  if let some info := h.impureTrivial then
    unless info.ctorName == f.ctor do throw s!"invalid trivial constructor `{f.ctor}`"
    return if info.fieldIdx == f.index then .alias else .erased
  let runtime ← facts.types.constructor f.runtimeCtor
  let some s := Import.ctorSlot runtime.layout.ctorInfo f.location | return .erased
  if s matches .scalar _ _ none then throw s!"unknown scalar for `{f.ctor}` field {f.index}"
  return .slot (s.fill .obj)

def Facts.impureField (facts : Facts) (t : Lean.Expr) (info : TrivialStructureInfo) :
    Except String Lean.Expr := do
  unless t.getAppNumArgs == info.numParams do
    throw s!"inconsistent impure constructor {info.ctorName} for {t}"
  facts.types.storage (← facts.types.liveField (facts.types.restoreFamilies t) info)

def Facts.runtimeKey (facts : Facts) (storage : Lean.Expr) : Except String Ty.Lean := do
  let t ← facts.types.runtimeType storage.consumeMData
  let some key := Import.leanTypeOf? t | throw s!"missing representation key for {t}"
  return key

def Facts.slotPath (facts : Facts) (t : Lean.Expr) (r : Rec) (slot : Slot) (child : Lean.Expr) :
    Bool := Id.run do
  let .ok key := facts.runtimeKey t | return false
  let .ok fk := facts.runtimeKey child | return false
  let some fields := (facts.data.ctors? key).bind (·[r.cidx]?) | return false
  let sameSlots := (fields.map Prod.fst).isEqv (r.fields.map Prod.fst) fun a b =>
    a.sameAt b && a.ty.sameRep b.ty
  return sameSlots && fields.lookup slot == some fk &&
    facts.data.paramAt key (some r.cidx) slot == r.paramAt slot

def Facts.placedArray (facts : Facts) (ev : Nested.Evidence) (owner : Lean.Expr) (c : Constructor)
    (pos : Slot) (t : Lean.Expr) : Bool := Id.run do
  unless t.isAppOfArity ``Array 1 && Nested.knownLayout? ev.cx ev.memo owner == some .obj do return false
  let some (.arr elem) := Nested.knownLayout? ev.cx ev.memo t | return false
  unless ev.arrayOfSlots t elem do return false
  let some (.ok raw) := ev.cx.decls.ctor c.info.name | return false
  let some r := ev.record? .obj raw false | return false
  return !r.paramAt pos && facts.slotPath owner r pos t

private def producesAny : Lean.Expr → Bool
  | .forallE _ _ body _ => producesAny body
  | t => t.isAny

private def Facts.impure (facts : Facts) (storage : Lean.Expr) : Except String Lean.Expr := do
  let mut t := storage
  let mut seen : Std.HashSet Lean.Expr := {}
  repeat
    t := t.consumeMData
    if t.isAny then return ImpureType.tobject
    if t.isForall then return if producesAny t then ImpureType.tobject else ImpureType.object
    let .const n _ := t.getAppFn | throw s!"missing ABI type for {storage}"
    let some h := facts.types.heads[n]? | throw s!"missing type facts for {n}"
    let some info := h.impureTrivial | return h.impure
    if seen.contains t then throw s!"cyclic impure structure {t}"
    seen := seen.insert t
    t ← facts.impureField t info

private def Facts.layout (facts : Facts) (storage : Lean.Expr) : Except String Ty := do
  let some ty := facts.layouts[storage]? | throw s!"missing native layout for {storage}"
  let t := storage.consumeMData
  if (t.isAny || t.isForall) && ty != .obj then throw s!"inconsistent object layout for {storage}"
  return ty

def specializes (formal actual : Lean.Expr) : Bool :=
  if formal == actual || formal.isAny then true else
  match formal, actual with
  | .app f a, .app g b => specializes f g && specializes a b
  | .forallE _ d b _, .forallE _ e c _ => specializes d e && specializes b c
  | .mdata m a, .mdata n b => m == n && specializes a b
  | _, _ => false

private def nativeLayout (facts : Facts) (e : Endpoint) (layout : Ty) (allowRebuild := false) :
    Except String Ty := do
  if e.formal == e.view.storage then return layout
  let formal ← facts.layout e.formal
  if e.formal.consumeMData.isAny then return layout
  unless specializes e.formal e.view.storage do
    throw s!"formal storage {e.formal} does not match {e.view.storage}"
  if e.convention matches .boundary .. then return layout
  unless facts.nested?.any (·.shared e.formal e.view.storage formal layout e.inSlot allowRebuild) do
    throw s!"unverified nested layout for {e.view.storage} at {e.formal}"
  return formal

def Endpoint.sharesLayout (e : Endpoint) (facts : Facts) (layout : Ty) : Bool :=
  e.formal == e.view.storage ||
    (e.convention == .native && !e.inSlot && (nativeLayout facts e layout).toOption.any (layout.sameStorage))

private def Endpoint.placed (e : Endpoint) (facts : Facts) (owner : View) (f : Field) :
    Except String (Endpoint × Option Ty) := do
  if e.formal == e.view.storage then return (e, none)
  let ctor := f.runtimeCtor
  let index := f.runtimeIndex
  unless specializes e.formal e.view.storage do
    throw s!"formal storage {e.formal} does not match {e.view.storage}"
  let c ← facts.types.constructor ctor
  let s := HeadSlot.of c.layout.ctorInfo f.location
  let actual ← facts.layout e.view.storage
  let some placed := facts.nested?.bind (·.field? facts.types owner e.view c index s)
    | throw s!"missing field layout for {ctor} at {index}"
  if placed.sameRep actual then return ({ e with formal := e.view.storage }, none)
  if placed == .obj then return (e, none)
  unless actual == .obj && e.inSlot && (s matches .obj _) do
    throw s!"unverified field layout for {ctor} at {index}"
  return (e, some placed)

def Endpoint.atField (e : Endpoint) (facts : Facts) (owner : View) (f : Field) : Except String Port := do
  let access ← facts.fieldAccess f
  let (resolved, inline?) ← e.placed facts owner f
  match access with
  | .erased => throw s!"missing runtime field {f.index} for `{f.ctor}`"
  | .alias =>
    if inline?.isSome then throw s!"unexpected inline alias at {f.ctor}"
    let slot := owner.storage.consumeMData.isAny
    let endpoint := if slot then { resolved with convention := .slot } else resolved
    return { endpoint, physical := ← facts.physical owner.storage, rawSlot := slot }
  | .slot s =>
    if resolved.formal != resolved.view.storage && !e.inSlot && (s matches .obj _) &&
        e.view.storage.isAppOfArity ``Array 1 then
      let c ← facts.types.constructor f.runtimeCtor
      if facts.nested?.any (fun ev => facts.placedArray ev owner.storage c s e.view.storage) then
        return { endpoint := { resolved with formal := e.view.storage }, physical := s.ty, rawSlot := false, arrayImage := true }
    return { endpoint := resolved, physical := s.ty, rawSlot := e.inSlot, inline? }

def abiPosition (sig : Compiler.LCNF.Signature .impure) (index : Option Nat) :
    Except String (Lean.Expr × Bool) := do
  let some i := index | return (sig.type, false)
  let some p := sig.params[i]? | throw s!"missing ABI parameter {i} for {sig.name}"
  return (p.type, p.borrow)

private def inputAccess (entry : AbiEntry) (standard : Option String)
    (sig : Compiler.LCNF.Signature .impure) (index : Option Nat) (formal : Lean.Expr) : Access := Id.run do
  if index.isNone && sig.params.isEmpty && standard.isNone && !entry.attrs.isExtern && !entry.attrs.closedTerm then
    let global := if entry.attrs.isLocal then entry.attrs.init else entry.publicSig? == some sig
    if global then return .constRead
  unless entry.attrs.runtime && standard == some "lean_obj_tag_nat" && index == some 1 &&
      formal.consumeMData == anyExpr && entry.taggedReturn && sig.type == ImpureType.tagged &&
      entry.publicSig?.all (· == sig) do return .value
  let #[type, arg] := sig.params | return .value
  unless type.type == ImpureType.erased && arg.type == ImpureType.tobject && arg.borrow do return .value
  return .tag

def Facts.cffiKind (facts : Facts) (decl : Name) (sym : Name) : Except String ExtKind := do
  let some kind@(.cffi c glue ..) := facts.cffi[decl]? | throw s!"missing C FFI contract for `{decl}`"
  unless c == sym.toString && !glue.isEmpty && facts.standard[decl]? == some glue do
    throw s!"inconsistent C FFI symbols for `{decl}`"
  return kind

private def Facts.cffiLayout? (facts : Facts) (b : Boundary) : Except String (Option Ty) := do
  let some entry := facts.abi[b.decl]? | throw s!"missing ABI for {b.decl}"
  let some sym := entry.attrs.cffi | return none
  let .cffi _ _ args ret _ ← facts.cffiKind b.decl sym | throw s!"invalid C FFI contract for {b.decl}"
  let some i := b.index | return some (ret.layout args .obj)
  let some sig := entry.impureSig? <|> entry.publicSig? | throw s!"missing signature for {b.decl}"
  let j := (sig.params.take i).countP fun p => p.type != ImpureType.void && p.type != ImpureType.erased
  let some arg := args[j]? | throw s!"missing C FFI argument {i} of {b.decl}"
  return some (CArg.want .obj (some arg))

open ImpureType in
def checkBoundary (facts : Facts) (decl : Name) (index : Option Nat) (formal : Lean.Expr) :
    Except String Boundary := do
  let some entry := facts.abi[decl]? | throw s!"missing ABI for {decl}"
  if entry.attrs.cffi.isSome && !facts.standard.contains decl then throw s!"missing C FFI glue for {decl}"
  if let some c := facts.standard[decl]? then
    let some (.standard _ fn) := entry.attrs.extern.bind (getExternEntryFor · `c)
      | throw s!"missing C extern for {decl}"
    unless fn == c && !c.isEmpty do throw s!"inconsistent C extern for {decl}"
  let some sig := entry.impureSig? <|> entry.publicSig? | throw s!"missing impure signature for {decl}"
  unless sig.name == decl && !entry.symbol.isEmpty do throw s!"inconsistent ABI for {decl}"
  let (impure, borrow) ← abiPosition sig index
  if let some pub := entry.publicSig? then
    unless pub.name == decl && pub.params.size == sig.params.size && (← abiPosition pub index) == (impure, borrow) do
      throw s!"conflicting public ABI for {decl}"
  let mut expected ← facts.impure formal
  if index.isNone && entry.taggedReturn then
    if expected.isScalar then throw s!"@[tagged_return] on scalar result {expected} of {decl}"
    expected := ImpureType.tagged
  unless impure == expected do
    throw s!"ABI of {decl} has {impure} for {formal}"
  let standard := facts.standard[decl]?
  return { formal, decl, symbol := standard.getD entry.symbol, index, borrow, impure,
           access := inputAccess entry standard sig index formal }

private def slotOperation (layout : Ty) (direction : Direction) : Except String Operation := do
  match Ty.leg {} true layout with
  | .keep => return if layout == .obj then .identity else .retag
  | .scalar => return .scalar direction
  | .slotBox => return .outer direction
  | .image => throw s!"slot would require an image conversion for {layout.show}"

private def boundaryOperation (facts : Facts) (layout : Ty) (internal : Endpoint) (b : Boundary)
    (direction : Direction) (call? : Option CallPlan) : Except String Operation := do
  let some abi := Import.ofImpure? b.impure | throw s!"unsupported ABI type {b.impure}"
  if let some want ← facts.cffiLayout? b then
    if want != .obj then
      unless !internal.inSlot && want.sameRep layout && abi.sameRep (if want.isScalar then want else .obj) &&
          facts.nested?.any (fun ev => (Nested.knownLayout? ev.cx ev.memo internal.view.storage).any (layout.sameStorage)) do
        throw s!"C FFI layout {want.show} of {b.decl} does not match {layout.show}"
      return .cffi
    unless abi == .obj do throw s!"C FFI object of {b.decl} has scalar ABI {abi.show}"
  if abi.isScalar then
    unless abi.sameRep layout do throw s!"ABI scalar {abi.show} does not match {layout.show}"
    if !internal.inSlot then return .identity
    return ← slotOperation layout (if direction == .pack then .unpack else .pack)
  if layout.isScalar then
    let scalar := Import.ofImpure? (← facts.impure internal.view.storage)
    if scalar.any (·.sameRep layout) then
      return if internal.inSlot then .identity else .scalar direction
  let t := internal.view.logical
  let some image := facts.image? ⟨b, internal, layout, direction⟩ call?
    | throw s!"unverified Lean image of {t} at {b.decl}"
  match image with
  | .slot =>
    if internal.inSlot then return .identity
    slotOperation layout direction
  | .array =>
    unless b.access == .value && !internal.inSlot && (layout matches .arr _) &&
        Ty.leg {} false layout == .image do
      throw s!"invalid array image of {t}"
    return .outer direction
  | .recursive =>
    unless (b.access == .value || (b.access == .constRead && direction == .unpack)) &&
        !internal.inSlot && internal.formal == internal.view.storage && b.formal == internal.view.storage &&
        (Ty.leg {} false layout == .image || (layout matches .arr _ | .obj)) do
      throw s!"invalid recursive image of {t}"
    return .image direction

def aliasField? (facts : Facts) (t : Lean.Expr) : Option Lean.Expr := do
  guard (!Primitive.isOpaqueMajor t)
  let n ← t.getAppFn.constName?
  let head ← facts.types.heads[n]?
  let info ← head.trivial
  let cell ← (facts.types.cell info.ctorName t).toOption
  guard (cell.induct == n && cell.owner == t && head.implementation.isNone)
  let field ← cell.fields[info.fieldIdx]?
  let .alias ← (facts.fieldAccess field).toOption | none
  return field.view.logical.consumeMData

private def internalAlias (facts : Facts) (source target : Endpoint) : Bool := Id.run do
  if source.view.storage != target.view.storage ||
      (source.convention matches .boundary ..) || (target.convention matches .boundary ..) then return false
  let mut pending := [(source.view.logical, target.view.logical)]
  while let (a, b) :: rest := pending do
    pending := rest
    let a := a.consumeMData
    let b := b.consumeMData
    if a.isConst && b.isConst && Primitive.isOpaqueMajor a && Primitive.isOpaqueMajor b then continue
    if let some field := aliasField? facts a then
      unless eqvTypes field b do pending := (field, b) :: pending
      continue
    if let some field := aliasField? facts b then
      unless eqvTypes a field do pending := (a, field) :: pending
      continue
    let .const n us := a.getAppFn | return false
    let .const m vs := b.getAppFn | return false
    let xs := a.getAppArgs
    let ys := b.getAppArgs
    if n != m then
      unless source.convention == .native && target.convention == .native &&
          facts.types.storageHead n == facts.types.storageHead m &&
          us.isEqv vs Level.isEquiv && xs.isEqv ys eqvTypes do return false
      continue
    if xs.size != ys.size then return false
    let mut changed := false
    for x in xs, y in ys do
      if eqvTypes x y then continue
      changed := true
      pending := (x, y) :: pending
    unless changed do return false
  return true

def transportView? (facts : Facts) (source target : Endpoint) (origin? : Option Provenance.Producer) :
    Option (View × Option Lean.Expr × Option View) := do
  if eqvTypes source.view.logical target.view.logical && source.view.storage == target.view.storage then
    return (source.view, none, none)
  if internalAlias facts source target then
    guard ((facts.types.storage source.view.logical).toOption == some source.view.storage &&
      (facts.types.storage target.view.logical).toOption == some target.view.storage)
    return (target.view, none, some source.view)
  guard (!(source.convention matches .boundary ..))
  let (v, stored?) ← if Provenance.forgets target.view.logical source.view.logical then some (source.view, none)
    else origin?.map fun origin => (origin.view, origin.stored?)
  guard (v.role == .value && Provenance.forgets source.view.logical v.logical &&
    Provenance.forgets target.view.logical v.logical)
  if target.convention matches .boundary .. then
    guard (eqvTypes target.view.logical v.logical && target.view.storage == v.storage)
  for t in [source.view, target.view, v] do
    guard ((facts.types.storage t.logical).toOption == some t.storage)
  return (v, stored?, some source.view)

private def endpointLayout (facts : Facts) (e : Endpoint) (v : View) (layout : Ty) (allowRebuild : Bool) :
    Except String Ty := do
  if e.view.storage == v.storage then return ← nativeLayout facts e layout allowRebuild
  let _ ← nativeLayout facts e (← facts.layout e.view.storage)
  if e.formal != e.view.storage then
    let convention := if allowRebuild && e.inSlot then Convention.slot else .native
    let _ ← nativeLayout facts ⟨v, e.view.storage, convention⟩ layout
  nativeLayout facts { e with view := v } layout (allowRebuild && e.formal == e.view.storage)

def plan (facts : Facts) (input output : Port) (call? : Option CallPlan) (castFrom? : Option View := none)
    (origin? : Option Provenance.Producer := none) :
    Except String Plan := do
  let source := input.endpoint
  let target := output.endpoint
  if castFrom?.any (· != source.view) then throw "cast obligation has a different producer"
  unless source.view.role == .value && target.view.role == .value do throw "expected a value transport"
  let some (v, stored?, cast?) := transportView? facts source target origin?
    | throw s!"unverified cast from {source.view.logical} to {target.view.logical}"
  let castFrom? := cast? <|> castFrom?
  let layout ← facts.layout v.storage
  if let some stored := stored? then
    unless stored == source.view.storage do
      discard (nativeLayout facts ⟨v, stored, .native⟩ layout)
  let native := source.convention == .native && target.convention == .native && !source.inSlot
  let rebuild := native && !target.inSlot && castFrom?.isNone && (source.formal == v.storage || target.formal == v.storage)
  let weaken := native && target.view.storage != v.storage && source.view == v && source.formal == v.storage &&
    Provenance.forgets target.view.logical v.logical
  let src ← endpointLayout facts source v layout rebuild
  let dst ← endpointLayout facts target v layout (rebuild || weaken)
  for port in [input, output] do
    let expected := if port.rawSlot || !layout.isScalar then Ty.obj else layout
    unless port.physical.sameRep expected do
      throw s!"physical layout {port.physical.show} disagrees with {expected.show}"
  let result : Plan := { source := input, target := output, castFrom?, layout, operation := .identity }
  if input.arrayImage || output.arrayImage then
    unless input.arrayImage != output.arrayImage && source.view == target.view && source.convention == .native &&
        target.convention == .native && src.sameStorage layout && dst.sameStorage layout &&
        (layout matches .arr _) && Ty.leg {} false layout == .image do
      throw "invalid array field transport"
    return { result with operation := .outer (if input.arrayImage then .unpack else .pack) }
  if let some inlineTy := input.inline? <|> output.inline? then
    unless source.view.storage == target.view.storage && src == .obj && dst == .obj &&
        source.convention == .native && target.convention == .native && source.inSlot != target.inSlot &&
        source.inSlot == input.inline?.isSome && target.inSlot == output.inline?.isSome &&
        facts.nested?.any (·.slotRecord v.storage inlineTy) do
      throw "invalid inline field transport"
    let direction := if input.inline?.isSome then Direction.pack else .unpack
    return { result with layout := inlineTy, operation := ← slotOperation inlineTy direction }
  match source.convention, target.convention with
  | .boundary .., .boundary .. => throw "transport requires an internal endpoint"
  | .boundary decl i, _ =>
    unless dst.sameStorage layout || target.inSlot do throw "boundary requires a native destination"
    let b ← checkBoundary facts decl i source.formal
    return { result with boundary? := some b, operation := ← boundaryOperation facts layout target b .unpack call? }
  | _, .boundary decl i =>
    unless src.sameStorage layout || source.inSlot do throw "boundary requires a native source"
    let b ← checkBoundary facts decl i target.formal
    return { result with boundary? := some b, operation := ← boundaryOperation facts layout { source with view := v } b .pack call? }
  | _, _ =>
    if source.inSlot && target.inSlot then return result
    if target.inSlot then return { result with layout := src, operation := ← slotOperation src .pack }
    if source.inSlot then return { result with layout := dst, operation := ← slotOperation dst .unpack }
    if src.sameStorage dst then return result
    if src == dst then throw "inconsistent parameter slots in native transport"
    if src.isObj && dst.isObj then return { result with operation := .retag }
    match src, dst with
    | .struct .., .struct .. | .sum _, .sum _ => return { result with operation := .rebuild src dst }
    | _, _ => catchall% throw s!"unsupported native transport from {src.show} to {dst.show}"

end Hpl.Typed.Transport
