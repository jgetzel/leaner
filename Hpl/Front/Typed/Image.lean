module

public import Hpl.Front.Typed.Layout
import Hpl.Front.Rep
import Hpl.Front.CodeKit

public section

namespace Hpl.Typed

open Lean Compiler.LCNF Transport

namespace Image

private structure Shapes where
  cx : Hpl.Layout.Ctx
  table : LayoutTable
  shaped : Std.HashSet Ty.Key

private def Shapes.layout? (s : Shapes) : Lean.Expr → Option Ty :=
  Nested.knownLayout? s.cx s.table.memo

private def Shapes.hasLayout (s : Shapes) (t : Lean.Expr) (layout : Ty) : Bool :=
  (s.layout? t).any (layout.sameStorage)

private def payloads (t : Lean.Expr) : List Lean.Expr :=
  if t.isForall then [t.bindingDomain!, t.bindingBody!].filter fun v => !v.isVoid && !v.isErased
  else if t.getAppFn.constName?.any Hpl.Boundary.leanOnly.contains then t.getAppArgs.toList
  else []

private structure ObjectField where
  ctor : Nat
  index : Nat
  type : Lean.Expr
  parameter : Option Nat
  field : Nat

private def fieldParameter? (domains : Array Lean.Expr) (params index : Nat) : Option Nat := do
  let .bvar i := (← domains[params + index]?).consumeMData | none
  guard (index ≤ i && i < params + index)
  return params + index - i - 1

private def fields? (types : TypeFacts) (decls : Hpl.Layout.Decls) (t : Lean.Expr) (n : Name)
    (layout : Ty) (tagOnly := false) : Option (List ObjectField) := do
  let logical ← types.heads[n]?
  let head ← types.runtimeHead? logical
  let n := logical.implementation.getD n
  let iv ← (decls.ind n).join
  let args := t.getAppArgs
  let owner ← if logical.implementation.isSome then do
    guard (iv.impl && args.size == iv.numParams + iv.numIndices && layout == .obj)
    pure (mkAppN (mkConst n) (args.take iv.numParams))
  else iv.fieldOwner? t
  if !tagOnly && iv.numIndices != 0 then
    match layout with
    | .obj => guard ((args.extract iv.numParams args.size).all (·.isAny))
    | .adt _ => pure ()
    | _ => catchall% none
  guard (head.implementation.isNone && head.impureTrivial.isNone && head.trivial.isNone)
  guard (!iv.ctors.isEmpty && iv.ctors == head.ctors.toList)
  let mut children : List ObjectField := []
  for ctor in iv.ctors, i in [:iv.ctors.length] do
    let c ← types.ctors[ctor]?
    let shape ← (← decls.ctor ctor).toOption
    guard (c.info.induct == n && c.info.name == ctor && c.info.cidx == i)
    guard (shape.induct == n && shape.name == ctor && shape.cidx == i)
    guard (c.layout.ctorInfo.name == ctor && c.layout.ctorInfo.cidx == i)
    guard (c.info.numParams == iv.numParams && c.info.numFields == shape.slots.length)
    if tagOnly then continue
    guard (!c.layout.fieldInfo.any (· matches .spilled ..))
    let slots := c.layout.fieldInfo.toList.map (HeadSlot.of c.layout.ctorInfo)
    guard (slots == shape.slots && !slots.any (· matches .scalar _ _ none))
    let fields ← (← decls.fields owner ctor).toOption.join
    guard (fields.size == slots.length)
    if iv.numIndices != 0 || logical.implementation.isSome then
      let instantiated ← (c.fieldTypes [] (types.restoreFamilies t).getAppArgs).toOption
      guard (instantiated.size == fields.size)
      for a in instantiated, field in fields, slot in slots do
        if slot matches .obj _ then
          guard (!field.isAny && (types.storage a).toOption == some field)
    let domains := getParamTypes c.type
    for slot in slots, field in fields, k in [:fields.size] do
      if let .obj j := slot then
        children := ⟨i, j, field, fieldParameter? domains iv.numParams k, k⟩ :: children
  return children

private def Shapes.ofTable (cx : Hpl.Layout.Ctx) (table : LayoutTable) (data : Ty.Datas) :
    Except String Shapes := do
  let mut memo := table.memo
  let mut seen : Std.HashSet Lean.Expr := {}
  let types := table.facts.types
  let mut pending := memo.entries.keys
  for (decl, _) in table.facts.standard do
    let some abi := table.facts.abi[decl]? | continue
    for slot in abi.opaqueSlots do
      let t := slot.formal
      unless t.isApp && (types.storage t).toOption.any (·.isAny) do continue
      for arg in t.getAppArgs do
        if let .ok stored := types.storage arg then
          unless stored.isAny || stored.isErased do pending := stored :: pending
  let mut depth := 0
  while !pending.isEmpty do
    let mut todo := pending
    pending := []
    while let t :: rest := todo do
      todo := rest
      if seen.contains t then continue
      if depth > cx.pol.maxNodes then throw s!"more than {cx.pol.maxNodes} nested image dependencies at {t}"
      seen := seen.insert t
      todo := payloads t ++ todo
      if !memo.entries.contains t then
        let (.ok (_, added), next) := (Hpl.Layout.Of.queryWithNew t).runIn cx { toMemo := memo } | continue
        memo := next.toMemo
        for u in added do
          unless seen.contains u do pending := u :: pending
      let some n := t.getAppFn.constName? | continue
      unless types.heads[n]?.any (·.implementation.isSome) do continue
      let some layout := Nested.knownLayout? cx memo t | continue
      if let some fields := fields? types cx.decls t n layout then pending := fields.map (·.type) ++ pending
    depth := depth + 1
  return ⟨cx, { table with memo, facts := { table.facts with data } }, Ty.leanShaped memo.adts⟩

private abbrev Paths := List (List Nat)

private def pathsAt (paths : Paths) (index : Nat) : Paths :=
  paths.filterMap fun path => if path.head? == some index then some path.tail else none

private def formalField? (c : Constructor) (field : Nat) : Option (Lean.Expr × Paths) := do
  let i := c.info.numParams + field
  let formal := (← (getParamTypes c.type)[i]?).consumeMData
  let paths := c.opaqueSlots.toList.filterMap fun slot =>
    if slot.index == some i && slot.formal == formal then some slot.path else none
  return (formal, paths)

private def opaquePaths (types : TypeFacts) (c : Constructor) (field : Nat) (stored : Lean.Expr) :
    Paths := Id.run do
  unless (stored.find? (·.isAny)).isSome do return []
  let some (formal, paths) := formalField? c field | return []
  let mut pending := [(formal, stored, paths, ([] : List Nat), ({} : NameSet))]
  let mut found := []
  while let (f, t, claims, path, seen) :: rest := pending do
    pending := rest
    let f := f.consumeMData
    if f.isAny then
      if t.isAny && claims.contains [] then found := path.reverse :: found
      continue
    if f.isForall && t.isForall then
      pending := (f.bindingDomain!, t.bindingDomain!, pathsAt claims 0, 0 :: path, seen) ::
        (f.bindingBody!, t.bindingBody!, pathsAt claims 1, 1 :: path, seen) :: pending
      continue
    if t.isAny && Primitive.isOpaqueMajor f then
      found := path.reverse :: found
      continue
    let some n := f.getAppFn.constName? | continue
    if let some info := types.heads[n]?.bind (·.trivial) then
      if seen.contains n || f.getAppNumArgs != info.numParams then continue
      let some next := types.ctors[info.ctorName]? | continue
      unless next.info.induct == n && next.info.numParams == info.numParams do continue
      let some (u, slots) := formalField? next info.fieldIdx | continue
      pending := (u, t, slots, path, seen.insert n) :: pending
    else if t.isAppOfArity n f.getAppNumArgs then
      for a in f.getAppArgs, b in t.getAppArgs, i in [:t.getAppNumArgs] do
        pending := (a, b, pathsAt claims i, i :: path, seen) :: pending
  return found

private def parameterPaths (type storage : Lean.Expr) (depth : Nat) (params : Paths) : Paths := Id.run do
  if params.isEmpty then return []
  let mut pending := [(type, storage, ([] : List Nat))]
  let mut found := []
  while let (f, t, path) :: rest := pending do
    pending := rest
    let f := f.consumeMData
    if let .bvar i := f then
      if i < depth then
        for p in pathsAt params (depth - i - 1) do found := (path.reverse ++ p) :: found
    else if f.isForall && t.isForall then
      pending := (f.bindingDomain!, t.bindingDomain!, 0 :: path) ::
        (f.bindingBody!.instantiate1 anyExpr, t.bindingBody!, 1 :: path) :: pending
    else if let some n := f.getAppFn.constName? then
      if t.isAppOfArity n f.getAppNumArgs then
        for a in f.getAppArgs, b in t.getAppArgs, i in [:t.getAppNumArgs] do
          pending := (a, b, i :: path) :: pending
  return found

private def fieldPaths (types : TypeFacts) (owner : Lean.Expr) (paths : Paths) (c : Constructor)
    (index : Nat) (param : Option Nat) (stored : Lean.Expr) : Paths :=
  match param with
  | some i => if owner.getAppArgs[i]? == some stored then pathsAt paths i else []
  | none =>
    let existing := opaquePaths types c index stored
    if paths.isEmpty then existing else
      match formalField? c index with
      | some (formal, _) => (existing ++ parameterPaths formal stored (c.info.numParams + index) paths).eraseDups
      | none => existing

private def Shapes.trivialField? (s : Shapes) (t : Lean.Expr) : Option Lean.Expr := do
  let ty ← s.layout? t
  let n ← t.getAppFn.constName?
  let info ← (← s.table.facts.types.heads[n]?).impureTrivial
  let field ← (s.table.facts.impureField t info).toOption
  let live ← (← s.cx.decls.trivial n).toOption.join
  let fields ← (← s.cx.decls.fields t info.ctorName).toOption.join
  guard (live == (info.ctorName, info.fieldIdx) && fields[info.fieldIdx]? == some field)
  guard (s.hasLayout field ty)
  return field

private def Shapes.evidence (s : Shapes) : Nested.Evidence :=
  ⟨s.cx, s.table.memo⟩

private abbrev SlotKey := Lean.Expr × Paths

private def Shapes.aliasKey? (s : Shapes) (t : Lean.Expr) (paths : Paths)
    (info : TrivialStructureInfo) : Option SlotKey := do
  let field ← s.trivialField? t
  let types := s.table.facts.types
  let c ← types.ctors[info.ctorName]?
  let param := fieldParameter? (getParamTypes c.type) info.numParams info.fieldIdx
  return (field, fieldPaths types t paths c info.fieldIdx param field)

private def arrowChildren (t : Lean.Expr) (paths : Paths) : List SlotKey :=
  [(t.bindingDomain!, pathsAt paths 0), (t.bindingBody!, pathsAt paths 1)].filter fun (v, _) =>
    !v.isVoid && !v.isErased

private def Shapes.children? (s : Shapes) (t : Lean.Expr) (paths : Paths) : Option (List SlotKey) := do
  let ty ← s.layout? t
  if t.isAny then
    guard (ty == .obj && paths.contains [])
    return []
  if t.isForall then
    guard (ty == .obj && !t.hasLooseBVars)
    return arrowChildren t paths
  let .const n _ := t.getAppFn | none
  let types := s.table.facts.types
  let head ← types.heads[n]?
  if let some info := head.impureTrivial then
    return [← s.aliasKey? t paths info]
  if ty.isScalar then
    guard ((Import.ofImpure? head.impure).any (Ty.sameRep ty))
    return []
  if n == ``Array then
    let #[elem] := t.getAppArgs | none
    match ty with
    | .obj => pure ()
    | .arr e =>
      guard (Ty.leg s.shaped false ty == .keep)
      guard (e == .obj || s.hasLayout elem e)
    | _ => catchall% none
    return [(elem, pathsAt paths 0)]
  if Hpl.Boundary.leanOnly.contains n then
    guard (ty == .obj && t.getAppNumArgs == 1 && (Import.ofImpure? head.impure) == some .obj)
    return [(t.appArg!, pathsAt paths 0)]
  if Import.opaqueTypes.contains n then
    guard (t.isConst && (ty == .obj || ty == .int))
    return []
  match Ty.leg s.shaped false ty with
  | .keep => pure ()
  | .image =>
    guard (Ty.leg s.shaped true ty == .slotBox)
    guard (Ty.sameBox s.table.memo.adts s.shaped [] ty)
  | .slotBox | .scalar => none
  let runtime ← types.runtimeHead? head
  let mut children := []
  for f in ← fields? types s.cx.decls t n ty do
    let c ← types.ctors[← runtime.ctors[f.ctor]?]?
    let claims := fieldPaths types t paths c f.field f.parameter f.type
    if f.parameter.isNone && s.table.facts.placedArray s.evidence t c (.obj f.index) f.type then
      children := (f.type.appArg!, pathsAt claims 0) :: children
    else children := (f.type, claims) :: children
  return children

private structure Shared where
  slots : Std.HashSet SlotKey

private def Shared.contains (shared : Shared) (t : Lean.Expr) (paths : Paths := []) : Bool :=
  shared.slots.contains (t, paths)

private def Shapes.sharedSlots (s : Shapes) : Shared := Id.run do
  let mut keys : Gear.Intern SlotKey := Gear.Intern.ofList (s.table.memo.entries.keys.map (·, []))
  let mut graph : Gear.Graph Nat := {}
  let mut failed := []
  let mut i := 0
  while let some (t, paths) := keys.get? i do
    match s.children? t paths with
    | some children =>
      let mut indices := []
      for child in children do
        let (j, next) := keys.intern child
        keys := next
        indices := j :: indices
      graph := graph.insert i indices
    | none => failed := i :: failed
    i := i + 1
  let bad := graph.reachBack failed
  return ⟨keys.ids.fold (fun acc key i => if bad.contains i then acc else acc.insert key) {}⟩

private def Shapes.taggedFields? (s : Shapes) (t : Lean.Expr) (layout : Ty) (tagOnly := false) :
    Option (List ObjectField × List Rec) := do
  let .const n _ := t.getAppFn | none
  guard (!Import.opaqueTypes.contains n && s.hasLayout t layout)
  let head ← s.table.facts.types.runtimeHead? (← s.table.facts.types.heads[n]?)
  guard (head.impure == ImpureType.object || head.impure == ImpureType.tobject)
  let fields ← fields? s.table.facts.types s.cx.decls t n layout tagOnly
  if tagOnly && layout == .obj then return (fields, [])
  let records ← match layout with
    | .obj => do
      head.ctors.toList.mapM fun ctor => do
        s.evidence.record? layout (← (← s.cx.decls.ctor ctor).toOption) false
    | .struct k r => do
      guard (Hpl.Layout.Of.keyOf? t == some k)
      pure [r]
    | .adt k | .sum k => do
      guard ((← Hpl.Layout.Of.keyOf? t).sameFamily k)
      let a ← s.table.memo.adts[k]?
      guard (a.name == k && a.byValue == (layout matches .sum _))
      pure a.ctors
    | _ => catchall% none
  guard (records.length == head.ctors.size)
  for r in records, i in [:records.length] do guard (r.lean == .ctor i)
  return (fields, records)

private def Shapes.arrayImage (s : Shapes) (shared : Shared) (t : Lean.Expr) (e : Ty) : Bool :=
  s.evidence.arrayOfSlots t e && shared.contains t.appArg!

private def opaqueHandle? (facts : Facts) (logical : Lean.Expr) : Option Lean.Expr := do
  let mut t := logical
  repeat
    let field ← aliasField? facts t
    if field.isAny then
      let head ← facts.types.heads[← t.getAppFn.constName?]?
      let info ← head.trivial
      let ctor ← facts.types.ctors[info.ctorName]?
      guard ((opaquePaths facts.types ctor info.fieldIdx field).contains [])
      return t
    t := field

private def Shapes.opaqueSlots? (s : Shapes) (shared : Shared) (b : Boundary) (logical : Lean.Expr) :
    Option Unit := do
  let facts := s.table.facts
  let entry ← facts.abi[b.decl]?
  guard (!entry.attrs.isExtern && entry.attrs.cffi.isNone && !facts.standard.contains b.decl)
  guard (b.impure == ImpureType.tobject || (b.formal.isForall && b.impure == ImpureType.object))
  guard ((facts.types.storage logical).toOption == some b.formal)
  let mut pending := [(logical, b.formal)]
  while let (f, t) :: rest := pending do
    pending := rest
    if t.isVoid || t.isErased || shared.contains t then continue
    guard (s.hasLayout t .obj)
    let f := f.consumeMData
    if t.isAny then
      discard (opaqueHandle? facts f)
    else
      guard (t.isForall && f.isForall && !t.hasLooseBVars && !f.hasLooseBVars)
      pending := (f.bindingDomain!, t.bindingDomain!) :: (f.bindingBody!, t.bindingBody!) :: pending

private inductive Path where
  | direct
  | image
  | slot
  deriving BEq, Hashable

private def Shapes.recursive? (s : Shapes) (shared : Shared) (b : Boundary)
    (internal : Endpoint) (layout : Ty) : Option Transport.Image := do
  let storage := internal.view.storage
  guard (b.formal == storage && internal.formal == storage && s.hasLayout storage layout)
  if layout == .obj then
    let logical := internal.view.logical.consumeMData
    if storage.isAny && b.access == .constRead && Primitive.isOpaqueMajor logical then return .slot
    if (storage.isAny || storage.isForall) && (s.opaqueSlots? shared b logical).isSome then return .slot
  guard (!storage.isAny && !internal.inSlot)
  let mut seen : Std.HashSet (Lean.Expr × Path × Paths) := {}
  let mut todo := [(storage, Path.image, ([] : Paths))]
  while let item@(t, path, paths) :: rest := todo do
    todo := rest
    if seen.contains item then continue
    seen := seen.insert item
    if shared.contains t paths then continue
    let ty ← s.layout? t
    let facts := s.table.facts
    if t.isForall then
      guard (path != .direct && ty == .obj && !t.hasLooseBVars)
      let d := t.bindingDomain!
      let r := t.bindingBody!
      guard ((← (facts.runtimeKey t).toOption) ==
        .arrow (← (facts.runtimeKey d).toOption) (← (facts.runtimeKey r).toOption))
      for (u, claims) in arrowChildren t paths do
        guard (Ty.leg s.shaped true (← s.layout? u) != .image)
        todo := (u, .slot, claims) :: todo
      continue
    let n ← t.getAppFn.constName?
    let head ← facts.types.heads[n]?
    if let some info := head.impureTrivial then
      let (field, claims) ← s.aliasKey? t paths info
      guard ((← (facts.runtimeKey t).toOption) == (← (facts.runtimeKey field).toOption))
      todo := (field, path, claims) :: todo
      continue
    if t.isAppOfArity ``Array 1 then
      let elem := t.appArg!
      let actual ← s.layout? elem
      if let .arr e := ty then
        guard (actual.sameStorage e)
        if s.arrayImage shared t e then continue
        guard (t != storage || e.keptInSlot || s.evidence.arrayOfSlots t e)
      else guard (ty == .obj)
      guard (path != .direct && Ty.leg s.shaped true actual != .image)
      guard ((← (facts.runtimeKey t).toOption).elem? == some (← (facts.runtimeKey elem).toOption))
      todo := (elem, .slot, pathsAt paths 0) :: todo
      continue
    guard (Ty.leg s.shaped false ty == .image || (path != .direct && (ty matches .adt _ | .obj)))
    let (fields, records) ← s.taggedFields? t ty
    let boxed := path == .slot && Ty.leg s.shaped true ty == .slotBox
    let runtime ← facts.types.runtimeHead? head
    for field in fields do
      let r ← records[field.ctor]?
      let slot : Slot := .obj field.index
      let placed ← r.fields.lookup slot
      let actual ← s.layout? field.type
      let verified := path != .direct && facts.slotPath t r slot field.type
      if b.access == .value || layout == .obj then guard verified
      guard (placed.sameStorage actual || (verified && placed == .obj))
      let c ← facts.types.ctors[← runtime.ctors[field.ctor]?]?
      let claims := fieldPaths facts.types t paths c field.field field.parameter field.type
      if shared.contains field.type claims then continue
      let stored := r.paramAt slot || (boxed && placed != .obj)
      if stored then guard (verified && Ty.leg s.shaped true actual != .image)
      let next := if stored then Path.slot else if verified then .image else .direct
      todo := (field.type, next, claims) :: todo
  return .recursive

private def direct? (b : Boundary) (call? : Option CallPlan) (allowTail := false) : Option (CallPlan × Scheme) := do
  let call ← call?
  let .named n scheme := call.target | none
  guard (n == b.decl && call.form == .direct && (allowTail || call.tail?.isNone) && call.partial?.isNone)
  return (call, scheme)

private def parameter? (facts : Facts) (call : CallPlan) (depth : Nat) (type logical : Lean.Expr)
    (nested := false) : Option Nat := do
  let mut formal := type.consumeMData
  let mut actual := logical
  while !formal.isBVar do
    guard (formal.getAppFn.constName? == actual.getAppFn.constName?)
    formal ← aliasField? facts formal
    actual ← aliasField? facts actual
  guard (formal.bvarIdx! < depth)
  let i := depth - formal.bvarIdx! - 1
  let p ← call.positions[i]?
  guard (p.operand.role == .type && p.operand.expected.logical.consumeMData.isSort)
  guard (p.index == i && p.convention == .direct && p.operand.substitution == actual)
  guard (!Primitive.isOpaqueMajor actual || (nested && type.isBVar && actual.isAny))
  return i

private def parameterPort? (call : CallPlan) (index : Option Nat) : Option (Lean.Expr × View) := do
  let some i := index | do
    let r ← call.entryResult?
    return (r.formal, r.instantiated)
  let p ← call.positions[i]?
  guard (p.index == i && p.convention == .direct && p.operand.role == .value)
  return (p.operand.formal, p.operand.expected)

private def Shapes.parameterUses? (s : Shapes) (shared : Shared) (call : CallPlan)
    (index : Nat) (type : Lean.Expr) (result : Bool) : Option (List (Nat × Bool)) := do
  let (formal, v) ← parameterPort? call (if result then none else some index)
  let mut pending := [(type, formal, v.logical, v.storage, !result)]
  let mut uses := []
  while let (t, f, a, st, input) :: rest := pending do
    pending := rest
    let t := t.consumeMData
    let a := a.consumeMData
    if !t.hasLooseBVars then
      guard (f == st && (st.isVoid || st.isErased || shared.contains st))
    else if t.isForall then
      guard (f.isForall && a.isForall && st.isForall && s.hasLayout st .obj)
      guard (!t.bindingBody!.hasLooseBVar 0 && !a.bindingBody!.hasLooseBVar 0)
      pending := (t.bindingDomain!, f.bindingDomain!, a.bindingDomain!, st.bindingDomain!, !input) ::
        (t.bindingBody!.instantiate1 anyExpr, f.bindingBody!, a.bindingBody!.instantiate1 anyExpr,
          st.bindingBody!, input) :: pending
    else if t.getAppFn.constName?.any Hpl.Boundary.leanOnly.contains then
      let n ← t.getAppFn.constName?
      guard ([t, f, a, st].all (·.isAppOfArity n 1) && s.hasLayout st .obj)
      pending := (t.appArg!, f.appArg!, a.appArg!, st.appArg!, input) :: pending
    else
      guard (f.isAny && (s.table.facts.types.storage a).toOption == some st)
      guard (Ty.leg {} true (← s.layout? st) != .image)
      let i ← parameter? s.table.facts call index t a (!formal.isAny)
      uses := (i, input) :: uses
  return uses

private def Shapes.parameterSlot? (s : Shapes) (shared : Shared) (b : Boundary) (call? : Option CallPlan)
    (logical : Lean.Expr) (layout : Ty) : Option Unit := do
  let wrapped := b.formal.getAppFn.constName?.any Hpl.Boundary.leanOnly.contains
  guard (((b.formal.isAny || b.formal.isForall) && b.impure == ImpureType.tobject) ||
    ((wrapped || b.formal.isForall) && b.impure == ImpureType.object))
  let (call, scheme) ← direct? b call? true
  let domains := getParamTypes scheme.type
  guard (domains.size == scheme.arity && (call.tail?.map (·.start)).getD call.positions.size == scheme.arity)
  guard (b.index.all (· < scheme.arity))
  let depth := b.index.getD scheme.arity
  let type := domains[depth]?.getD scheme.type.getForallBody
  let params ← if b.formal.isAny then do
    pure [← parameter? s.table.facts call depth type logical]
  else do
    let (formal, actual) ← parameterPort? call b.index
    guard (layout == .obj && formal == b.formal && actual.logical.consumeMData == logical)
    pure ((← s.parameterUses? shared call depth type b.index.isNone).map Prod.fst).eraseDups
  guard (!params.isEmpty)
  for i in params do
    let subst := (← call.positions[i]?).operand.substitution
    if b.formal.isAny && subst.getAppFn.isFVar then continue
    guard (Ty.leg {} true layout != .image)
    let mut input := false
    let mut output := false
    for j in [i+1:scheme.arity+1] do
      let type := domains[j]?.getD scheme.type.getForallBody
      unless type.hasLooseBVar (j - i - 1) do continue
      let index := if j < scheme.arity then some j else none
      if !subst.isAny && Extern.runtimeParameter? s.table.facts b.decl scheme index == some i then
        if index.isSome then input := true
      else
        let uses ← s.parameterUses? shared call j type index.isNone
        guard (uses.any (·.1 == i))
        input := input || uses.contains (i, true)
        output := output || uses.contains (i, false)
    guard (input && (!subst.isAny || output))

private def containerSlot? (b : Boundary) (call? : Option CallPlan) (storage : Lean.Expr) : Option Nat := do
  let (call, scheme) ← direct? b call?
  let n := b.decl
  let #[param, value] := call.positions | none
  guard (param.operand.role == .type && value.operand.role == .value)
  let owner := n.getPrefix
  let contract ← Primitive.contract? owner
  let some (getter, .container other pack read) := contract.slotGetter? | none
  let #[ctor] := contract.ctors | none
  let (src, dst) ← if n == ctor.name && b.symbol == pack then some (other, owner)
    else if n == getter && b.symbol == read then some (owner, other)
    else none
  let [u] := scheme.levelParams | none
  let level := mkLevelParam u
  let .forallE _ kind (.forallE _ domain result _) _ := scheme.type | none
  guard (scheme.arity == 2 && kind == mkSort (mkLevelSucc level) &&
    domain == mkApp (mkConst src [level]) (mkBVar 0) &&
    result == mkApp (mkConst dst [level]) (mkBVar 1))
  let arg := value.operand.expected.storage
  let res := (← call.entryResult?).instantiated.storage
  guard (arg.isAppOfArity src 1 && res.isAppOfArity dst 1 && arg.appArg! == res.appArg!)
  guard (if b.index.isSome then b.index == some 1 && storage == arg else storage == res)
  return 0

private def Shapes.slotParameters (s : Shapes) (shared : Shared) (storage : Lean.Expr)
    (layout : Ty) : Option (List Nat) := do
  if storage.isAppOfArity ``Array 1 then
    match layout with
    | .obj => return [0]
    | .arr e =>
      guard (Ty.leg s.shaped false layout == .keep && s.hasLayout storage.appArg! e)
      return [0]
    | _ => catchall% none
  let .const n _ := storage.getAppFn | none
  let types := s.table.facts.types
  if let some info := (← types.heads[n]?).impureTrivial then
    let field ← s.trivialField? storage
    let ctor ← types.ctors[info.ctorName]?
    let i ← fieldParameter? (getParamTypes ctor.type) info.numParams info.fieldIdx
    guard (storage.getAppArgs[i]? == some field)
    return [i]
  let (fields, records) ← s.taggedFields? storage layout
  guard (Ty.leg s.shaped false layout == .keep ||
    (Ty.leg s.shaped true layout == .slotBox && Ty.sameBox s.table.memo.adts s.shaped [] layout))
  let mut params := []
  for field in fields do
    if field.type == storage || shared.contains field.type then continue
    let i ← field.parameter
    guard (storage.getAppArgs[i]? == some field.type)
    let r ← records[field.ctor]?
    let pos : Slot := .obj field.index
    let placed ← r.fields.lookup pos
    guard (r.paramAt pos && (placed == .obj || (placed.keptInSlot && s.hasLayout field.type placed)))
    if !params.contains i then params := i :: params
  return params

private def Shapes.referenceSlot? (s : Shapes) (b : Boundary) (call? : Option CallPlan) (logical storage : Lean.Expr)
    (layout : Ty) : Option Unit := do
  let facts := s.table.facts
  let row ← Provenance.primitive? b.decl facts.abi[b.decl]? (some b.symbol)
  let .ref op := row.op | none
  let (call, scheme) ← direct? b call?
  let roles := row.layout b.decl
  let args := call.passed
  guard (roles.length == args.size && b.impure == ImpureType.tobject)
  let mut params := #[]
  for role in roles, p in args do
    if role == .ty then
      guard (p.operand.role == .type && p.operand.expected.logical.consumeMData.isSort)
      params := params.push p
    else guard (p.operand.role == .value)
  let #[_, param] := params | none
  let handle? (t : Lean.Expr) := t.isAppOfArity ``ST.Ref 2 && t.getAppArgs == params.map (·.operand.substitution) &&
    (aliasField? facts t).any (·.isAny)
  if op != .mk then
    let ref ← args[← roles.idxOf? .ref]?
    let handle := ref.operand.expected.logical.consumeMData
    guard (ref.operand.formal.isAny && handle? handle)
    if b.index == some ref.index then
      guard (b.borrow && b.formal == storage && layout == .obj && logical == handle)
      return
  guard (!b.borrow && specializes b.formal storage)
  let actual ← match b.index with
    | some i => do
      let value ← args[← roles.idxOf? .val]?
      guard (i == value.index && b.formal.isAny)
      pure logical
    | none => do
      let n ← b.formal.getAppFn.constName?
      let info ← (← facts.types.heads[n]?).impureTrivial
      let formal ← s.trivialField? b.formal
      let field ← s.trivialField? storage
      guard (formal.isAny && logical.isAppOf n && s.hasLayout field layout)
      let value ← (facts.types.liveField logical info).toOption
      guard ((facts.types.storage value).toOption == some field)
      pure value
  if b.index.isNone then
    if op == .mk then
      guard (layout == .obj && b.formal == storage && handle? actual)
      return
    guard (op matches .get | .take | .swap)
  let i ← Extern.runtimeParameter? facts b.decl scheme b.index
  guard (param.index == i && param.operand.substitution == actual)
  guard (!Primitive.isOpaqueMajor actual.consumeMData && Ty.leg {} true layout != .image)

private def Shapes.opaqueImage? (s : Shapes) (shared : Shared) (abi : AbiEntry)
    (b : Boundary) (logical storage : Lean.Expr) : Option Transport.Image := do
  let facts := s.table.facts
  let paths := abi.opaqueSlots.toList.filterMap fun slot =>
    if slot.index == b.index && slot.formal == logical then some slot.path else none
  if storage.isAny && !logical.isAny then
    guard (!paths.isEmpty && b.impure == ImpureType.tobject)
    guard ((Provenance.primitive? b.decl (some abi) (some b.symbol)).isNone)
    guard (opaqueHandle? facts logical == some logical)
    for arg in logical.getAppArgs, i in [:logical.getAppNumArgs] do
      let stored ← (facts.types.storage arg).toOption
      if arg.isAny then guard (paths.contains [i])
      else guard (shared.contains stored)
    return .slot
  let mut pending := [(logical, storage, paths)]
  while let (t, st, paths) :: rest := pending do
    pending := rest
    guard (!paths.isEmpty)
    let ty ← s.layout? st
    if t.isAny then
      guard (st.isAny && ty == .obj && paths.contains [])
      continue
    guard (t.getAppFn.constName? == st.getAppFn.constName? && t.getAppNumArgs == st.getAppNumArgs)
    for i in ← s.slotParameters shared st ty do
      let child ← t.getAppArgs[i]?
      let stored ← st.getAppArgs[i]?
      guard ((facts.types.storage child).toOption == some stored)
      pending := (child, stored, pathsAt paths i) :: pending
  return .slot

private def Shapes.runtimeRule? (s : Shapes) (shared : Shared) (key : ImageKey) :
    Option ImageRule := do
  let ⟨b, internal, layout, _⟩ := key
  guard (b.access == .value)
  let facts := s.table.facts
  let abi ← facts.abi[b.decl]?
  guard (abi.attrs.runtime && abi.attrs.cffi.isNone && facts.standard[b.decl]? == some b.symbol)
  let storage := internal.view.storage
  guard (s.hasLayout storage layout && internal.sharesLayout facts layout)
  let logical := internal.view.logical.consumeMData
  let stored := Thunk.mk fun _ => (facts.types.storage logical).toOption
  let opaqueImage := Thunk.mk fun _ => s.opaqueImage? shared abi b logical storage
  return fun call? => do
    if let some i := containerSlot? b call? storage then
      guard (!internal.inSlot && specializes b.formal storage)
      if let .arr e := layout then
        if i == 0 && b.formal.isAppOfArity ``Array 1 && s.evidence.arrayOfSlots storage e then return .array
      guard ((← s.slotParameters shared storage layout).all (· == i))
      return .slot
    guard (stored.get == some storage)
    if (s.referenceSlot? b call? logical storage layout).isSome then return .slot
    if (s.parameterSlot? shared b call? logical layout).isSome then return .slot
    guard (b.formal == storage)
    if storage.isAny then guard (internal.inSlot && layout == .obj)
    opaqueImage.get

private def Shapes.key? (s : Shapes) (site : Site) : Option ImageKey := do
  guard (site.role == .value)
  let (name, index, formal, internal, direction) ← match site.source.convention, site.target.convention with
    | .boundary .., .boundary .. => none
    | .boundary n i, _ => some (n, i, site.source.formal, site.target, Direction.unpack)
    | _, .boundary n i => do
      let (v, _, _) ← transportView? s.table.facts site.source site.target site.origin?
      pure (n, i, site.target.formal, { site.source with view := v }, Direction.pack)
    | _, _ => none
  let facts := s.table.facts
  let b ← (checkBoundary facts name index formal).toOption
  guard (b.impure == ImpureType.tobject || b.impure == ImpureType.object || b.impure == ImpureType.tagged)
  let storage := internal.view.storage
  let layout ← facts.layouts[storage]?
  return ⟨b, internal, layout, direction⟩

private def Shapes.generalImage? (s : Shapes) (shared : Shared) (key : ImageKey) :
    Option Transport.Image := do
  let ⟨b, internal, layout, direction⟩ := key
  let storage := internal.view.storage
  if b.access == .constRead && direction == .unpack then
    return ← s.recursive? shared b internal layout
  if b.access == .value then
    if let .arr e := layout then
      if s.arrayImage shared storage e then
        guard (!internal.inSlot && b.formal.isAppOfArity ``Array 1 && specializes b.formal storage)
        guard (s.hasLayout storage layout)
        return .array
    return ← s.recursive? shared b internal layout
  guard (b.access == .tag && direction == .pack)
  discard (s.taggedFields? storage layout true)
  return .slot

private def Shapes.polymorphic? (s : Shapes) (shared : Shared) (key : ImageKey)
    (call? : Option CallPlan) : Option Transport.Image := do
  let ⟨b, internal, layout, _⟩ := key
  let abi ← s.table.facts.abi[b.decl]?
  guard (b.access == .value && !abi.attrs.isExtern && abi.attrs.cffi.isNone &&
    !s.table.facts.standard.contains b.decl && !internal.inSlot)
  let (call, scheme) ← direct? b call? true
  let (formal, actual) ← parameterPort? call b.index
  guard (formal == b.formal && actual == internal.view && internal.formal == actual.storage &&
    specializes formal actual.storage)
  let depth := b.index.getD scheme.arity
  let domains := getParamTypes scheme.type
  guard (domains.size == scheme.arity && depth <= scheme.arity &&
    (call.tail?.map (·.start)).getD call.positions.size == scheme.arity)
  let type := domains[depth]?.getD scheme.type.getForallBody
  let mut params := []
  for p in call.positions do
    if p.index < depth && p.operand.role == .type && p.operand.expected.logical.isSort &&
        p.convention == .direct && !Primitive.isOpaqueMajor p.operand.substitution then
      params := [p.index] :: params
  let paths := parameterPaths type formal depth params
  guard (!paths.isEmpty && Ty.leg {} true layout != .image &&
    s.evidence.shared formal actual.storage (← s.layout? formal) layout true)
  let mut todo := [(formal, paths)]
  let mut seen : Std.HashSet SlotKey := {}
  while let item@(t, paths) :: rest := todo do
    todo := rest
    if seen.contains item || shared.contains t paths then continue
    seen := seen.insert item
    todo := (← s.children? t paths) ++ todo
  return .slot

private def Shapes.rule (s : Shapes) (shared : Shared) (key : ImageKey) : ImageRule :=
  if shared.contains key.internal.view.storage then fun _ => some .slot
  else if let some runtime := s.runtimeRule? shared key then
    let general := Thunk.mk fun _ => s.generalImage? shared key
    fun call? => runtime call? <|> general.get
  else
    let image := s.generalImage? shared key
    if image.isSome then fun _ => image else s.polymorphic? shared key

def workerImage? (facts : Facts) (data : Ty.Datas) (cx : Hpl.Layout.Ctx)
    (n : Name) (index : Option Nat) (v : View) : Option Ty := do
  let t := v.storage
  let key ← Import.leanTypeOf? t
  guard (key.explicit && !t.hasFVar && !t.hasLooseBVars && (!(t.find? (·.isAny)).isSome || data.phantomOnly key))
  let b ← (checkBoundary facts n index t).toOption
  guard (b.access == .value && Import.ofImpure? b.impure == some .obj)
  let (.ok _, memo) := Hpl.Layout.layoutOf cx {} t | none
  let s ← (Shapes.ofTable cx { facts, memo } data).toOption
  let layout ← s.layout? t
  let shared := s.sharedSlots
  guard (shared.contains t || (s.recursive? shared b ⟨v, t, .native⟩ layout).isSome)
  return layout

end Image

def StorageKeys.imageTable (keys : StorageKeys) (cx : Hpl.Layout.Ctx) (data : Ty.Datas) :
    Except String LayoutTable := do
  let table ← keys.layoutTable cx
  let shapes ← Image.Shapes.ofTable cx table data
  let shared := shapes.sharedSlots
  let mut images : Std.HashMap ImageKey ImageRule := {}
  for site in keys.boundaries do
    if let some key := shapes.key? site then
      unless images.contains key do images := images.insert key (shapes.rule shared key)
  return { table with facts := { shapes.table.facts with images } }

end Hpl.Typed
