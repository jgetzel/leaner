module

public import Hpl.Front.Layout.Of
public import Hpl.Front.Typed.Program
import Hpl.Front.CodeKit
import Hpl.Front.IR.ConvShape

public section

namespace Hpl.Typed.Nested

open Lean Compiler.LCNF

structure Evidence where
  cx : Hpl.Layout.Ctx
  memo : Hpl.Layout.Memo

private structure Pair where
  formal : Lean.Expr
  actual : Lean.Expr
  slot : Bool
  deriving BEq, Hashable

def valueLayout? (cx : Hpl.Layout.Ctx) (t : Lean.Expr) (entry : Hpl.Layout.Entry) : Option Ty := do
  if let some ty := entry.lay then return ty
  guard (cx.decls.ty t == some (some .obj))
  return .obj

def knownLayout? (cx : Hpl.Layout.Ctx) (memo : Hpl.Layout.Memo) (t : Lean.Expr) : Option Ty := do
  let entry ← memo.entries[t]?
  guard (!entry.unknown)
  valueLayout? cx t entry

def Evidence.arrayOfSlots (ev : Evidence) (t : Lean.Expr) (elem : Ty) : Bool :=
  t.isAppOfArity ``Array 1 && (knownLayout? ev.cx ev.memo t.appArg!).any (elem.sameStorage) &&
    Ty.leg {} false (.arr elem) == .image && (Ty.leg {} true elem matches .scalar | .slotBox)

private def Evidence.layout? (ev : Evidence) (t : Lean.Expr) : Option Ty :=
  ev.memo.entries[t]?.bind (valueLayout? ev.cx t)

private def compatibleSlot (ty : Ty) : Bool :=
  Ty.leg {} true ty == .keep

def Evidence.record? (ev : Evidence) (ty : Ty) (raw : HeadCtor) (slot : Bool) : Option Rec := do
  if ty == .obj || (slot && Ty.leg {} true ty == .slotBox) then
    let slots ← raw.slots.filterMap HeadSlot.slot? |>.mapM fun s => do
      if let .scalar _ _ none := s then none else
        let s := s.fill .obj
        some (s, s.ty)
    let params ← (ev.cx.decls.params raw.name).join
    guard (params.length == raw.slots.length)
    return Hpl.Layout.leanRec raw.cidx slots (Hpl.Layout.Of.paramSlots params.toArray raw.slots)
  match ty with
  | .struct _ r =>
    guard (r.lean == .ctor raw.cidx)
    return r
  | .adt k | .sum k =>
    let adt ← ev.memo.adts[k]?
    guard (adt.name == k && adt.byValue == (ty matches .sum _))
    let r ← adt.ctors[raw.cidx]?
    guard (r.lean == .ctor raw.cidx)
    return r
  | _ => catchall% none

private def shareOuter (left right : Ty) : Bool :=
  match left, right with
  | .obj, .obj | .obj, .adt _ | .adt _, .obj => true
  | .adt a, .adt b => a.sameFamily b
  | .struct a _, .struct b _ | .sum a, .sum b => a.sameFamily b
  | _, _ => catchall% false

def Evidence.slotRecord (ev : Evidence) (storage : Lean.Expr) (placed : Ty) : Bool := Id.run do
  let mut pending := [(storage, placed)]
  while let (t, ty) :: rest := pending do
    pending := rest
    let some actual := knownLayout? ev.cx ev.memo t | return false
    if ty.sameStorage actual then
      if Ty.leg {} true ty == .image then return false
      continue
    unless actual == .obj && Ty.leg {} true ty == .slotBox do return false
    let .struct _ r := ty | return false
    let (.ok (some tuple), _) := Hpl.Layout.tupleOf ev.cx ev.memo t | return false
    unless tuple.sameStorage ty do return false
    let .const n _ := t.getAppFn | return false
    let some ind := (ev.cx.decls.ind n).join | return false
    let [ctor] := ind.ctors | return false
    let some (.ok raw) := ev.cx.decls.ctor ctor | return false
    let some (.ok (some fs)) := ev.cx.decls.fields t ctor | return false
    unless !ind.impl && ind.numIndices == 0 && raw.induct == n && raw.name == ctor &&
        raw.slots.length == fs.size && r.lean == .ctor raw.cidx do return false
    for loc in raw.slots, ft in fs do
      let some pos := loc.slot? | continue
      let some (l, child) := r.fields.find? (·.1.sameAt pos) | return false
      if pos matches .obj _ then
        unless r.paramAt l do return false
        pending := (ft, child) :: pending
  return true

private def placements (tgt : Gear.Layout.Data) (r : Rec) :=
  match r.order with
  | .hpl => Rec.hplLayoutOn tgt r.fields
  | .lean | .c _ => r.layout

private def Evidence.fields (ev : Evidence) (p : Pair) (left right : Ty) (rebuild : Bool) (ctor : Name) :
    Option (List Pair) := do
  let some (.ok raw) := ev.cx.decls.ctor ctor | none
  let some (.ok (some fs)) := ev.cx.decls.fields p.formal ctor | none
  let some (.ok (some gs)) := ev.cx.decls.fields p.actual ctor | none
  guard (raw.name == ctor && raw.slots.length == fs.size && fs.size == gs.size)
  let r ← ev.record? left raw p.slot
  let s ← ev.record? right raw p.slot
  let boxed := p.slot && Ty.leg {} true left == .slotBox
  guard (r.params == s.params && r.fields.length == s.fields.length)
  if left.isObj || p.slot then
    guard (placements ev.cx.tgt r == placements ev.cx.tgt s)
  else guard (r.plc == s.plc)
  let mut children := []
  let mut fields := r.fields.zip s.fields
  for ((loc, f), g) in (raw.slots.zip fs.toList).zip gs.toList do
    let some pos := loc.slot? | continue
    let ((u, a), (v, b)) :: rest := fields | none
    fields := rest
    guard (u.sameAt pos && v.sameAt pos)
    if f == g then
      guard (a.sameStorage b)
      continue
    guard (pos matches .obj _)
    let param := r.paramAt u
    if f.consumeMData.isAny then
      guard (param && a == .obj)
      unless compatibleSlot b do
        guard (rebuild && Ty.sameBox ev.memo.adts {} [] b && ev.slotRecord g b)
      continue
    if a != .obj || b != .obj then
      guard (a.sameStorage (← ev.layout? f) && b.sameStorage (← ev.layout? g))
    children := ⟨f, g, (boxed || param) && a == .obj && b == .obj⟩ :: children
  guard fields.isEmpty
  return children

private def Evidence.liveField? (ev : Evidence) (owner : Lean.Expr) (ty : Ty) (ctor : Name) (index : Nat) :
    Option Lean.Expr := do
  let some (.ok (some fields)) := ev.cx.decls.fields owner ctor | none
  let field ← fields[index]?
  let (.ok entry, _) := Hpl.Layout.layoutOf ev.cx ev.memo field | none
  guard (!entry.unknown && (valueLayout? ev.cx field entry).any ty.sameStorage)
  return field

private def Evidence.children (ev : Evidence) (p : Pair) (rebuild : Bool) : Option (List Pair) := do
  let f := p.formal.consumeMData
  let g := p.actual.consumeMData
  let left ← ev.layout? p.formal
  let right ← ev.layout? p.actual
  let .const name _ := f.getAppFn | none
  guard (g.isAppOf name)
  if name == ``Array then
    guard (f.getAppNumArgs == 1 && g.getAppNumArgs == 1)
    let elem (t : Ty) := match t with
      | .arr e => some e
      | .obj => some Ty.obj
      | _ => catchall% none
    let a ← elem left
    let b ← elem right
    guard (a.elemPlace == b.elemPlace)
    if a.elemPlace == .ptr then
      guard (compatibleSlot a && compatibleSlot b)
      return [⟨f.appArg!, g.appArg!, true⟩]
    guard (a.sameStorage (← ev.layout? f.appArg!) && b.sameStorage (← ev.layout? g.appArg!))
    return [⟨f.appArg!, g.appArg!, false⟩]
  let some (.ok live) := ev.cx.decls.trivial name | none
  if let some (ctor, index) := live then
    let a ← ev.liveField? f left ctor index
    let b ← ev.liveField? g right ctor index
    if a.consumeMData.isAny then
      guard (left == .obj && !b.consumeMData.isVoid && !b.consumeMData.isErased)
      guard (if p.slot then Ty.leg {} true right != .image else compatibleSlot right)
      return []
    return [⟨a, b, p.slot⟩]
  guard (shareOuter left right)
  let ind ← (ev.cx.decls.ind name).join
  guard (!ind.ctors.isEmpty)
  let formal ← ind.fieldOwner? f
  let actual ← ind.fieldOwner? g
  if ind.numIndices != 0 then guard (left matches .adt _ || right matches .adt _)
  ind.ctors.flatMapM (ev.fields { p with formal, actual } left right rebuild)

private def Evidence.rebuilds (ev : Evidence) (src dst : Ty) : Bool :=
  (Conv.shape src dst matches .ok (.sums ..) | .ok (.fields ..)) &&
    [src, dst].all fun ty => Ty.leg {} true ty == .slotBox && Ty.sameBox ev.memo.adts {} [] ty

def Evidence.shared (ev : Evidence) (formal actual : Lean.Expr) (src dst : Ty) (slot : Bool)
    (allowRebuild := false) : Bool := Id.run do
  unless (ev.layout? formal).any (src.sameStorage) && (ev.layout? actual).any (dst.sameStorage) do
    return false
  let mut ev := ev
  let mut seen : Std.HashSet Pair := {}
  let mut pending : List Pair := [⟨formal, actual, slot⟩]
  while let p :: rest := pending do
    pending := rest
    if p.formal == p.actual || seen.contains p then continue
    let f := p.formal.consumeMData
    let g := p.actual.consumeMData
    if p.slot && f.isAny then continue
    let rebuild := allowRebuild && !slot && seen.isEmpty && ev.rebuilds src dst
    seen := seen.insert p
    if f.isForall && g.isForall then
      pending := ⟨f.bindingDomain!, g.bindingDomain!, true⟩ :: ⟨f.bindingBody!, g.bindingBody!, true⟩ :: pending
      continue
    if p.slot then
      for t in [p.formal, p.actual] do
        if ev.memo.entries.contains t then continue
        let (.ok _, memo) := Hpl.Layout.layoutOf ev.cx ev.memo t | return false
        ev := { ev with memo }
    let some children := ev.children p rebuild | return false
    pending := children ++ pending
  return true

private def checkedField? (types : TypeFacts) (owner field : View) (ctor : Name) (index : Nat)
    (location : HeadSlot) : Option Field := do
  let cell ← (types.cell ctor owner.logical).toOption
  guard (cell.owner.isAppOf cell.induct && (types.storage owner.logical).toOption == some owner.storage)
  let f ← cell.fields[index]?
  guard (f.view == field && f.runtimeCtor == ctor && f.runtimeIndex == index &&
    HeadSlot.of cell.runtime.ctorInfo f.location == location)
  return f

def Evidence.field? (ev : Evidence) (types : TypeFacts) (owner field : View) (c : Constructor) (index : Nat)
    (location : HeadSlot) (inSlot : Bool := false) : Option Ty := do
  let ctor := c.info.name
  let head ← types.heads[c.info.induct]?
  let ty ← ev.layout? owner.storage
  if let some info := head.trivial <|> head.impureTrivial then
    guard (info.ctorName == ctor && info.fieldIdx == index && info.numParams == c.info.numParams)
    let _ ← checkedField? types owner field ctor index location
    if head.trivial.isSome then
      guard (owner.storage == field.storage)
    else
      let some (.ok (some live)) := ev.cx.decls.trivial c.info.induct | none
      guard (live == (ctor, index) && ev.liveField? owner.storage ty ctor index == some field.storage)
    return ty
  let some (.ok raw) := ev.cx.decls.ctor ctor | none
  guard (owner.storage.isAppOf raw.induct && raw.induct == c.info.induct && raw.name == ctor &&
    raw.cidx == c.info.cidx && raw.slots[index]? == some location)
  let ind ← (ev.cx.decls.ind raw.induct).join
  let source ← ind.fieldOwner? owner.storage
  if ind.numIndices != 0 then guard (ty matches .adt _)
  let some (.ok (some fields)) := ev.cx.decls.fields source ctor | none
  let stored ← fields[index]?
  let r ← ev.record? ty raw inSlot
  let s ← location.slot?
  let (l, t) ← r.fields.find? fun (l, _) => l.sameAt s
  if inSlot then guard (r.paramAt l && t == .obj)
  if stored != field.storage then
    let f ← checkedField? types owner field ctor index location
    if stored.consumeMData.isAny then
      guard (r.paramAt l && t == .obj && f.formal.consumeMData.isAny)
    else
      guard (stored == f.formal && ev.shared stored field.storage t t inSlot)
  return t

end Hpl.Typed.Nested
