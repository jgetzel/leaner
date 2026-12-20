module

public import Hpl.Pass.PassM
public import Hpl.Front.Rep
public import Hpl.Front.PrimSym
public import Hpl.Pass.Layout
public import Hpl.Front.Layout.Heads
public import Hpl.Base.Target
import Hpl.Front.CodeKit
import Gear.Graph
import Hpl.Front.Fresh
import Hpl.Pass.Unbox.Facts
import Hpl.Spec.Layout
open Gear

public section

namespace Hpl.Lower

open Std (HashMap)

def intrinsic : List Place.TL := [Place.TL.lbFrame, Place.TL.u128]

structure Table where
  lays : HashMap Ty.Lean Ty := {}
  missing : HashMap Ty.Lean String := {}
  outside : Std.HashSet Lean.Name := {}
  layout : Layout.Table
  decls : Layout.Decls
  data : Ty.Datas := {}

mutual
def unlevel : Ty.Lean → Ty.Lean
  | .app h _ as => .app h [] (unlevels as)
  | .arrow d c => .arrow (unlevel d) (unlevel c)
  | .mdata s t => .mdata s (unlevel t)
  | .sized n t => .sized n (unlevel t)
  | .bounded b t => .bounded b (unlevel t)
  | t@(.nat _) | t@(.other _) | t@(.var _) => t
def unlevels : List Ty.Lean → List Ty.Lean
  | [] => []
  | t :: ts => unlevel t :: unlevels ts
end

def outsideKey (out : Std.HashSet Lean.Name) : Ty.Lean → Bool
  | .app h _ _ => out.contains h
  | .sized _ t | .bounded _ t | .mdata _ t => outsideKey out t
  | _ => catchall% false

def queryHead : Import.Layout.Query → String
  | .ty t => toString t.getAppFn
  | .fields _ c | .trivial c | .ind c | .ctor c | .binders c | .recHolder c | .params c => toString c

def layOf (cx : Layout.Ctx) (m : Layout.Memo) (k : Ty.Lean) : Except String Ty × Layout.Memo :=
  match k.expr? with
  | none => (.ok .obj, m)
  | some e => match Layout.layoutOf cx m e with
    | (.ok en, m') => (.ok (en.lay.getD .obj), m')
    | (.error (.need q), _) => (.error s!"the layout table has no entry for {queryHead q}", m)
    | (.error (.fail msg), _) => (.error msg, m)

def baseKey : Ty.Lean → Ty.Lean
  | .sized _ t | .bounded _ t => baseKey t
  | k => k

def Table.extend (t : Table) (keys : List Ty.Lean) : Table :=
  let cx : Layout.Ctx := { tgt := t.layout.tgt, pol := t.layout.pol, decls := t.decls }
  let outside := t.outside
  let (lays, missing, memo) := keys.foldl (fun (acc : HashMap Ty.Lean Ty × HashMap Ty.Lean String × Layout.Memo) k =>
      let (lays, missing, m) := acc
      let k := baseKey k
      let u := unlevel k
      if lays.contains u || missing.contains u then acc
      else if outsideKey outside k then (lays, missing.insert u s!"{k.render} is not a Lean type and the runtime store has no row for it", m)
      else match layOf cx m k with
        | (.ok l, m') => (lays.insert u l, missing, m')
        | (.error why, m') => (lays, missing.insert u why, m')) (t.lays, t.missing, t.layout.memo)
  { t with lays, missing, layout := { t.layout with memo } }

def Table.of (tgt : Gear.Layout.Data) (pol : Layout.Policy) (p : Program) : Table :=
  let outside : Std.HashSet Lean.Name := p.heads.foldl (fun s h => if h.inEnv then s else s.insert h.name) {}
  let stored := p.types.foldl (fun m r => if outsideKey outside r.key then match r.rep.join with
      | some t => m.insert (unlevel r.key) t
      | none => m
    else m) (intrinsic.foldl (fun m tl => m.insert (unlevel tl.key) tl.lay) {})
  Table.extend { lays := stored, data := p.datas, outside, decls := .ofHeads p.heads, layout := .new tgt pol } (Layout.programKeys p)

def Table.canon (t : Table) : Ty.Lean → Option Ty
  | k@(.sized n u) => t.lays[unlevel k]? <|> (t.canon u).map (Layout.sizedLay t.layout.fixedOk n)
  | k@(.bounded b u) => t.lays[unlevel k]? <|> b.lay? <|> t.canon u
  | k => t.lays[unlevel k]? <|>
    if t.missing.contains (unlevel k) || outsideKey t.outside k then none
    else (layOf { tgt := t.layout.tgt, pol := t.layout.pol, decls := t.decls } t.layout.memo k).1.toOption

def Table.inlineSpine? (t : Table) (k : Ty.Lean) : Option AdtInfo := do
  guard (t.layout.pol.cells && !k.hasVar && t.canon k == some .obj)
  let (h, _) ← k.spine?
  let some ind ← t.decls.ind h | none
  guard (ind.isRec && !ind.impl && ind.numIndices == 0)
  let e ← k.expr?
  let cx : Layout.Ctx := { tgt := t.layout.tgt, pol := t.layout.pol, decls := t.decls }
  let (.ok _, memo) := Layout.layoutOf cx t.layout.memo e | none
  let (.ok (some (.adt name)), st) := (Layout.Of.adtOf ind e (· == e) (inlineParams := true)).runIn cx { toMemo := memo } | none
  guard (name == .lean k)
  let a ← st.adts[name]?
  guard (!a.spine.isEmpty && a.ctors.all fun r =>
    r.place.1.ssize <= t.layout.pol.cellBytes && r.fields.all fun (s, u) =>
      if u == .adt name then !r.paramAt s else u.leaves.all Ty.isScalar)
  return a

def Table.inlineLayout? (t : Table) (spine : Ty.Lean → Bool) (k : Ty.Lean) (ty : Ty) : Option Ty := do
  if ty == .obj then
    if spine k then return .adt (.lean k)
    let u ← k.elem?
    guard (t.layout.pol.arrays && spine u)
    return .arr (.adt (.lean u))
  let .struct n r := ty | none
  guard (r.order == .hpl && r.lean != .array)
  let slots := r.fields.attach.map fun ⟨p, _⟩ =>
    let key := if p.2 matches .obj | .struct .. then t.data.keyAt k (some r.cidx) p.1 ty else none
    let field := key.bind (fun v => t.inlineLayout? spine v p.2)
    (p.1, field.getD p.2)
  guard (slots != r.fields)
  let params := r.params.filter fun i => r.fields.lookup (.obj i) == slots.lookup (.obj i)
  return .struct (.cell n) (Layout.hplRec r.cidx slots params)

private def Table.inlinePlacement (t : Table) (adts : HashMap Ty.Key AdtInfo) (k : Ty.Lean) (canon lay : Ty) : Bool :=
  let spine (u : Ty.Lean) := (adts[Ty.Key.lean u]?).any fun a => (t.inlineSpine? u).any (a.identical ·)
  match lay with
  | .adt (.lean _) | .arr (.adt (.lean _)) | .struct (.cell _) _ =>
    (t.inlineLayout? spine k canon).any (Ty.sameStorage · lay)
  | _ => catchall% false

def Table.why (t : Table) (k : Ty.Lean) : String :=
  (t.missing[unlevel (baseKey k)]?).getD "no layout"

def Table.adts (t : Table) (p : Program) : List AdtInfo :=
  let defined := (t.layout.adts.toList.map (·.2)).mergeSort fun a b => a.name.render ≤ b.name.render
  p.adts.filter (!t.layout.adts.contains ·.name) ++ defined

def byValue : Ty → Bool
  | .struct .. | .sum _ | .arr _ | .adt _ => true
  | _ => catchall% false

def Table.want (t : Table) (tl : Place.TL) : Option Ty :=
  if tl.lay == .obj then (t.canon tl.key).filter byValue else none

def Table.leanCellOf? (t : Table) (held : Ty.Held) (ns : List Ty.Key) (tl : Place.TL) : Option (Ty.Key × Ty) :=
  (t.canon tl.key).bind (Unbox.leanCellOf? held ns · tl.lay)

def lateCells (d : Decl) : Std.HashSet Var := d.body.fold (fun s c => match c with
  | .let _ _ _ (.op (.late .note) (c :: _)) _ | .let _ _ _ (.op (.late .fill) (c :: _)) _ => s.insert c.var
  | _ => catchall% s) {}

def abiFixed (d : Decl) : Bool := d.made.any fun (_, m) => m matches .uncaught | .ffi

private abbrev CellBinder := Lean.Name × Var

private structure CellFlow where
  inputs : Graph CellBinder := {}
  reads : List CellBinder := []
  captures : List CellBinder := []
  arguments : List CellBinder := []
  applies : List CellBinder := []
  nested : List (CellBinder × CellBinder) := []
  results : List CellBinder := []
  returns : List CellBinder := []
  boxed : Std.HashSet Lean.Name := {}
  native : Std.HashSet Lean.Name := {}
  builds : List CellBinder := []
  stores : List CellBinder := []
  calls : List (CellBinder × CellBinder) := []
  blocked : List CellBinder := []
  borrowed : List CellBinder := []

private def CellFlow.forward (s : CellFlow) (f : Lean.Name) (x : Operand) (dst : CellBinder) : CellFlow :=
  if x.cast.isNone then { s with inputs := s.inputs.insert dst ((f, x.var) :: s.inputs.getD dst []) }
  else { s with blocked := dst :: s.blocked }

private def objectSlot (adts : HashMap Ty.Key AdtInfo) (ty : Ty) (tag : Option Nat) (slot : Slot) : Bool :=
  let recSlot (r : Rec) := (r.fields.lookup slot).map (· == .obj)
  match ty with
  | .obj => (slot matches .obj _)
  | .struct _ r => (recSlot r).getD false
  | .adt n | .sum n => (adts[n]?).any fun a =>
    let slots := a.ctors.filterMap fun r => if tag.all (· == r.cidx) then recSlot r else none
    !slots.isEmpty && slots.all id
  | _ => catchall% false

private def borrowedCells (p : Program) (flow : CellFlow) (eligible : CellBinder → Bool) : Std.HashSet CellBinder := Id.run do
  if flow.borrowed.isEmpty then return {}
  let inputs := flow.inputs
  let possible := Graph.reach inputs flow.borrowed (!eligible ·)
  let count (m : HashMap CellBinder Nat) (x : CellBinder) := m.insert x (m.getD x 0 + 1)
  let allowed := possible.fold (fun m y => (inputs.getD y []).foldl count m) (flow.borrowed.foldl count {})
  let byDecl := possible.fold (fun (m : HashMap Lean.Name (List Var)) (f, x) => m.insert f (x :: m.getD f [])) {}
  let decls := p.declMap
  let mut native := []
  for (f, xs) in byDecl do
    let some d := decls[f]? | continue
    let uses := d.body.fold Code.countStep {}
    for x in xs do
      if uses.getD x 0 != allowed.getD (f, x) 0 then native := (f, x) :: native
  let excluded := Graph.reach inputs native (!possible.contains ·)
  return possible.filter fun y =>
    !excluded.contains y && (!(inputs.getD y []).isEmpty || (decls[y.1]?).any (·.formals.any (·.x == y.2)))

private def CellFlow.keepClosures (flow : CellFlow) (users : Graph CellBinder) (kept : Std.HashSet CellBinder) :
    Std.HashSet CellBinder × Std.HashSet Lean.Name := Id.run do
  let results := Graph.reach users flow.results
  let returns := flow.returns.filter fun y => results.contains y && flow.boxed.contains y.1 && !flow.native.contains y.1
  let kept := kept.union (Graph.reach flow.inputs returns (!results.contains ·))
  let boxed := returns.foldl (fun s y => s.insert y.1) ({} : Std.HashSet Lean.Name)
  if flow.captures.isEmpty && (flow.nested.isEmpty || flow.arguments.isEmpty) then return (kept, boxed)
  let arguments := if flow.nested.isEmpty then {} else Graph.reach users flow.arguments
  let nested := flow.nested.filterMap fun (src, dst) => if arguments.contains src then some dst else none
  let (inputs, users) := flow.nested.foldl (fun (i, u) (src, dst) =>
    (i.insert dst (src :: i.getD dst []), u.insert src (dst :: u.getD src []))) (flow.inputs, users)
  let held := Graph.reach users (nested ++ flow.captures)
  let stores := (flow.stores ++ flow.applies).filter held.contains
  let skip (x : CellBinder) := !held.contains x && !arguments.contains x
  return (kept.union (Graph.reach inputs stores skip), boxed)

private def cellFlow (p : Program) : Std.HashSet CellBinder × Std.HashSet Lean.Name := Id.run do
  let adts := p.adtMap
  let held := Ty.heldStructs adts
  let eligible (t : Ty) :=
    (t matches .struct .. | .sum _) && (p.unboxed.isEmpty || !t.holdsStructIn held p.unboxed) &&
      !t.any adts { arr := false, adt := false } (fun
        | .arr _ => true
        | .adt n => (adts[n]?.map (·.deep)).getD true
        | _ => catchall% false)
  let candidates := p.decls.foldl (fun m d =>
    let wants := d.foldBinders (fun (s : HashMap Var Place.LTy) x tl =>
      if tl.want.any eligible then s.insert x tl.ty else s) {}
    if wants.isEmpty then m else m.insert d.name wants) ({} : HashMap Lean.Name (HashMap Var Place.LTy))
  if candidates.isEmpty then return ({}, {})
  let flatResults := p.flats.foldl (fun s t => if t.ret.isObj then s else s.insert (t.params.length, t.ret)) ({} : Std.HashSet (Nat × Ty))
  let params := p.decls.foldl (fun m d => if candidates.contains d.name then m.insert d.name d.params else m) ({} : HashMap Lean.Name (List (Var × Place.TL)))
  let decls := p.declMap
  let externs := p.extMap
  let mut flow : CellFlow := {}
  for d in p.decls do
    let f := d.name
    let mine := candidates.getD f {}
    let cell (a : Operand) := mine[a.var]?.any fun ty => a.cast.all (· == ty)
    let store (rs : List CellBinder) (a : Operand) := if cell a then (f, a.var) :: rs else rs
    let types := if mine.isEmpty then {} else d.slotMap fun tl => some (tl.want.getD tl.lay)
    let joins : HashMap JoinId (List (Var × Place.TL)) := if mine.isEmpty then {} else d.body.joins.foldl (fun m (j, ps) => m.insert j ps) {}
    flow := d.body.fold (fun (s : CellFlow) c => match c with
      | .let _ _ _ (.call g xs) _ =>
        let s := if decls[g]?.any (·.ret.want.isSome) then { s with native := s.native.insert g } else s
        (xs.zip (params.getD g [])).foldl (fun s (a, (y, _)) =>
          if (candidates.getD g {}).contains y then
            let s := s.forward f a (g, y)
            { s with calls := ((f, a.var), (g, y)) :: s.calls }
          else s) s
      | .let _ _ _ (.pap g _ n xs) _ =>
        let s := { s with stores := xs.foldl store s.stores }
        match decls[g]? with
        | some d =>
          if d.formals.length + d.voids.length != n || !candidates.contains g then s else
          let s := match d.ret.want.filter eligible with
            | some t =>
              if flatResults.contains (n - xs.length, t) then { s with native := s.native.insert g }
              else { s with boxed := s.boxed.insert g }
            | none => s
          let slots := voidSlots d.voids n d.params
          let wanted := candidates.getD g {}
          let add (rs : List CellBinder) slot := match slot with
            | some (y, _) => if wanted.contains y then (g, y) :: rs else rs
            | none => rs
          { s with captures := (slots.take xs.length).foldl add s.captures,
                   arguments := (slots.drop xs.length).foldl add s.arguments }
        | none => s
      | .let x _ _ (.ap _ xs) _ =>
        { s with applies := xs.foldl store s.applies, results := if mine.contains x then (f, x) :: s.results else s.results }
      | .ret a =>
        if cell a then { s with returns := (f, a.var) :: s.returns } else s
      | .let x _ _ (.op (.clo (.get _)) _) _ =>
        if mine.contains x then { s with captures := (f, x) :: s.captures } else s
      | .let x _ _ (.ctor tag _ _ _ fields) _ =>
        let lay := types.getD x .obj
        let candidate := mine.contains x
        let (stores, nested) := fields.foldl (fun r (slot, a) =>
          if !cell a then r else
          if objectSlot adts lay (some tag) slot then ((f, a.var) :: r.1, r.2)
          else if candidate && (slot matches .obj _) then (r.1, ((f, a.var), (f, x)) :: r.2)
          else r) (s.stores, s.nested)
        if candidate then { s with stores, nested, builds := (f, x) :: s.builds, inputs := s.inputs.insert (f, x) [] }
        else { s with stores }
      | .let x _ _ (.proj slot a) _ =>
        if !mine.contains x || a.cast.isSome then s else
        if (types[a.var]?).any (fun lay => objectSlot adts lay none slot) then
          { s with reads := (f, x) :: s.reads, inputs := s.inputs.insert (f, x) [] }
        else if mine.contains a.var && (slot matches .obj _) then
          { s with nested := ((f, a.var), (f, x)) :: s.nested }
        else s
      | .let _ _ _ (.prim g xs) _ => Id.run do
        if mine.isEmpty then return s
        let some e := externs[g]? | return s
        unless e.copy.isNone && (e.kind matches .standard _ | .inline _ | .lean _) do return s
        let borrowed := (xs.zip e.params).foldl (fun rs (a, q) =>
          if a.cast.isNone && mine.contains a.var && q.borrow && !q.erased && q.ty == .obj && e.op.isNone then (f, a.var) :: rs else rs) s.borrowed
        return { s with borrowed }
      | .let x _ _ (.var a) _ =>
        if mine.contains x then s.forward f a (f, x) else s
      | .jmp j xs =>
        (xs.zip (joins.getD j [])).foldl (fun s (a, (y, _)) =>
          if mine.contains y then s.forward f a (f, y) else s) s
      | _ => catchall% s) flow
  let borrowed := borrowedCells p flow fun (f, x) => (candidates.getD f {}).contains x
  if flow.stores.isEmpty && flow.applies.isEmpty && flow.results.isEmpty then return (borrowed, {})
  let users := flow.inputs.fold (fun g dst srcs =>
    srcs.foldl (fun g src => g.insert src (dst :: g.getD src [])) (g.insertIfNew dst [])) ({} : Graph CellBinder)
  let fromBuild := Graph.reach users flow.builds
  let buildCalls := flow.calls.filterMap fun (src, dst) => if fromBuild.contains src then some dst else none
  let invalid := Graph.reach users (flow.blocked ++ buildCalls ++ users.keys.filter (!flow.inputs.contains ·))
  let hasCell := Graph.reach users flow.reads invalid.contains
  let kept := borrowed.union (Graph.reach flow.inputs (flow.stores.filter hasCell.contains) invalid.contains)
  return flow.keepClosures users kept

def hinted (t : Table) (p : Program) : Program :=
  let p : Program := p.withAdts (t.adts p)
  let p := p.mapDecls fun d =>
    let kept : Std.HashSet Var := (lateCells d).insertMany (if abiFixed d then d.formals.map (·.x) else [])
    let d := d.mapTL fun x tl =>
      if kept.contains x then tl.setHint none
      else match tl.want.filter Ty.isCell with
        | some cell => tl.produced cell
        | none => tl.setHint (t.want tl)
    { d with ret := d.ret.setHint (if abiFixed d then none else t.want d.ret) }
  let (kept, boxed) := cellFlow p
  if kept.isEmpty then p else
  p.mapDecls fun d =>
    let d := if boxed.contains d.name then { d with ret := d.ret.annotate .absent } else d
    d.mapTL fun x tl => if kept.contains (d.name, x) then tl.setHint none else tl

def slotTy : Slot → Ty
  | .obj _ => .obj
  | .usize _ => .usize
  | .scalar _ _ t => t

def boxed (c : Ty) : Ty := Boundary.Placement.lay .slot c

def declared (e : Rep.Env) (f : Lean.Name) (pos : Option Nat) : Option Ty :=
  match e.decls[f]?, e.exts[f]? with
  | some d, _ => match pos with
    | some i => d.formals[i]?.map (·.tl.lay)
    | none => some d.ret.lay
  | none, some x => match pos with
    | some i => x.params[i]?.map (·.ty)
    | none => some x.ret
  | none, none => none

def opDemand (defs : HashMap Var Expr) (lays : Layout.Env) (p : Rep.Port) : List Ty :=
  match p.binder.bind (defs[·]?) with
  | some (.op (.arr op elem) xs) =>
    match Layout.aopSig? lays op elem (xs.map (·.var)) with
    | some (args, res) => match p.index with
      | some i => args[i]?.toList
      | none => [res]
    | none => []
  | some (.op o ys) => match o.sig? with
    | some s => match p.index with
      | some i =>
        let ps := if ys.length == s.params.length then s.params else ExtParam.actualArgs s.params s.params
        (ps[i]?.map (·.ty)).toList
      | none => [s.ret]
    | none => []
  | _ => []

def fieldOf (A : HashMap Ty.Key AdtInfo) (tag : Option Nat) (i : Nat) : Ty → Option Ty
  | .struct _ r => (r.fields[i]?).map (·.2)
  | .sum k => do
    let a ← A[k]?
    let c ← a.ctors.find? (·.cidx == tag.getD 0)
    (c.fields[i]?).map (·.2)
  | _ => catchall% none

def componentDemand (A : HashMap Ty.Key AdtInfo) (defs : HashMap Var Expr) (lays : HashMap Var Ty) (p : Rep.Port) : List Ty :=
  let fieldAt (x : Var) (tag : Option Nat) (i : Nat) := ((lays[x]?).bind (fieldOf A tag i)).toList
  match p.edge, p.binder, p.binder.bind (defs[·]?) with
  | .component _, _, some (.field i y) => fieldAt y.var none i
  | .component _, _, some (.vfield c i y) => fieldAt y.var (some c) i
  | .component i, some x, some (.mk _) => fieldAt x none i
  | .component i, some x, some (.vmk c _) => fieldAt x (some c) i
  | _, _, _ => catchall% []

def demand (e : Rep.Env) (defs : HashMap Var Expr) (lays : HashMap Var Ty) (jp : JoinId → Nat → Option Ty) (ret : Ty) (c : Ty) (p : Rep.Port) : List Ty :=
  (p.site.map (·.lay c)).toList ++ opDemand defs lays p ++ componentDemand e.adts defs lays p ++
  match p.edge, p.read with
  | .arg f i, _ => (declared e f (some i)).toList
  | .result f, _ => (declared e f none).toList
  | .capture f i, _ => boxed c :: (declared e f (some i)).toList
  | .applyArg _, _ | .applyFn, _ | .applyResult, _ => [boxed c]
  | .field _ s, _ => [slotTy s]
  | _, some (.projection s) => [slotTy s]
  | .param _, _ => [boxed c]
  | .join j i, _ => boxed c :: (jp j i).toList
  | .ret, _ => [ret]
  | _, _ => []

def shallow (A : HashMap Ty.Key AdtInfo) (c : Ty) : Ty := (Unbox.leanWant A c).getD c

private def cellOf (A : HashMap Ty.Key AdtInfo) (c l : Ty) : Bool := Id.run do
  let .adt k := l | return false
  let .struct _ r := c | return false
  unless Rep.cellOf c == l do return false
  let some a := A[k]? | return false
  let [u] := a.ctors | return false
  return !a.byValue && u.lean == r.lean && u.order == .lean && !u.planar && Ty.sameFields u.fields r.fields && u.params == r.params

private def Table.accepts (t : Table) (A : HashMap Ty.Key AdtInfo) (k : Ty.Lean) (canon lay : Ty) : Bool :=
  Ty.sameRep canon lay || Ty.sameRep (shallow A canon) lay || cellOf A canon lay ||
    t.inlinePlacement A k canon lay

def placements (e : Rep.Env) (defs : HashMap Var Expr) (lays : HashMap Var Ty) (jp : JoinId → Nat → Option Ty) (ret : Ty) (c : Ty) (ports : List Rep.Port) : List Ty :=
  c :: ports.flatMap (demand e defs lays jp ret c)

inductive Issue where
  | unkeyed (decl : Lean.Name) (x : Option Var) (key : Ty.Lean) (lay : Ty) (why : String)
  | offEdge (decl : Lean.Name) (x : Option Var) (key : Ty.Lean) (lay canon : Ty) (ports : List String)
  | twin (decl : Lean.Name) (x : Var) (srcKey dstKey : Ty.Lean) (src dst : Ty)
  | untyped (decl : Lean.Name) (x : Option Var)
  | sameRep (decl : Lean.Name) (x : Var) (src dst : Ty)
  deriving Inhabited

def varText (x : Option Var) : String := (x.map (s!"x_{·}")).getD "ret"

def Issue.text : Issue → String
  | .unkeyed d x k l w => s!"{d} {varText x}: no layout for key {k.render}: {w} (laid out as {l.show})"
  | .offEdge d x k l c ps =>
    let detail := if l.show == c.show then s!" [{(toString (repr l)).take 600}] vs [{(toString (repr c)).take 600}]" else ""
    s!"{d} {varText x}: key {k.render} is laid out as {l.show}; its layout is {c.show} and no edge of {varText x} asks for {l.show} (ports: {", ".intercalate ps}){detail}"
  | .twin d x sk dk s t => s!"{d} x_{x}: the conversion from {s.show} (key {sk.render}) to {t.show} (key {dk.render}) has neither end in its own key's layout"
  | .untyped d x => s!"{d} {(x.map (s!"x_{·}")).getD "a jump or return"}: not well typed after lowering"
  | .sameRep d x s t => s!"{d} x_{x}: a conversion from {s.show} to {t.show} is left after round trips are elided"

def portText (p : Rep.Port) : String :=
  let e := (toString (repr p.edge)).replace "Hpl.Conversion.Edge." ""
  let r := match p.read with
    | some (.projection _) => " read projection"
    | some (.field i) => s!" read field {i}"
    | some (.sum c i) => s!" read sum {c} {i}"
    | some (.element _) => " read element"
    | none => ""
  match p.site with
  | some s => s!"{e}{r} at {(toString (repr s)).replace "Hpl.Boundary.Site." ""}"
  | none => e ++ r

def placed (t : Table) (e : Rep.Env) (defs : HashMap Var Expr) (lays : HashMap Var Ty) (jp : JoinId → Nat → Option Ty) (ret : Ty) (d : Lean.Name) (x : Option Var) (tl : Place.TL) (ports : List Rep.Port) : Except Issue Ty :=
  match t.canon tl.key with
  | none => .error (.unkeyed d x tl.key tl.lay (t.why tl.key))
  | some c =>
    let ok := placements e defs lays jp ret c ports
    if t.accepts e.adts tl.key c tl.lay || ok.any (Ty.sameRep · tl.lay) then .ok tl.lay
    else .error (.offEdge d x tl.key tl.lay c (ports.map portText))

def retPorts (e : Rep.Env) (d : Decl) : List Rep.Port := [{ edge := .ret, site := e.sigSite d.name none }]

def movable (defs : HashMap Var Expr) (x : Var) : Bool :=
  match defs[x]? with
  | some (.var _) => true
  | some (.conv c _) => (c.mode matches .copy)
  | _ => catchall% false

def copySource (defs : HashMap Var Expr) (x : Var) : Option Operand :=
  match defs[x]? with
  | some (.conv c z) => if c.mode matches .copy then some z else none
  | _ => none

def feedsConversions (g : Rep.Edges) (defs : HashMap Var Expr) (x : Var) : Bool :=
  let us := g.uses.getD x []
  !us.isEmpty && us.all fun p => match p.binder.bind (defs[·]?) with
    | some (.conv c y) => (c.mode matches .copy) && y.var == x
    | _ => false

structure Lays where
  issues : List Issue := []
  moved : List (Var × Issue) := []
  trips : List Var := []
  refused : List (Option Var × Ty.Lean × Bool) := []
  lays : HashMap Var Ty := {}
  ret : Option Ty := none

def declLays (t : Table) (e : Rep.Env) (uniform : Bool) (d : Decl) : Lays :=
  let g := Rep.edges e d
  let ports (x : Var) := (g.defs[x]?).toList ++ g.uses.getD x []
  let defs : HashMap Var Expr := (Rep.letsOf d).foldl (fun m (x, a) => m.insert x a) {}
  let jps : HashMap JoinId (List Ty) := d.body.fold (fun m c => match c with
    | .jp j ps _ _ _ => m.insert j (ps.map (·.2.lay))
    | _ => catchall% m) {}
  let jp (j : JoinId) (i : Nat) : Option Ty := (jps[j]?).bind (·[i]?)
  let lays : HashMap Var Ty := g.types.fold (fun m x tl => m.insert x tl.lay) {}
  let r := d.foldBinders (fun (r : Lays) x tl =>
    if !uniform && (t.want tl).isSome then
      let port := (placed t e defs lays jp d.ret.lay d.name (some x) tl (ports x)).toBool
      { r with refused := (some x, tl.key, port) :: r.refused, lays := r.lays.insert x tl.lay } else
    match placed t e defs lays jp d.ret.lay d.name (some x) tl (ports x) with
    | .ok l => { r with lays := r.lays.insert x l }
    | .error (.offEdge n v k l c ps) =>
      let i := Issue.offEdge n v k l c (ps ++ (defs[x]?).toList.map fun a => s!"def {(toString (repr a)).take 120}")
      if uniform && (copySource defs x).isSome && feedsConversions g defs x then { r with trips := x :: r.trips, lays := r.lays.insert x l }
      else if movable defs x then { r with moved := (x, i) :: r.moved, lays := r.lays.insert x c }
      else { r with issues := i :: r.issues }
    | .error i => { r with issues := i :: r.issues }) {}
  let r := { r with issues := r.issues.reverse, moved := r.moved.reverse, trips := r.trips.reverse, refused := r.refused.reverse }
  if !uniform && (t.want d.ret).isSome then { r with ret := some d.ret.lay, refused := r.refused ++ [(none, d.ret.key, (placed t e defs lays jp (((t.canon d.ret.key).map boxed).getD d.ret.lay) d.name none d.ret (retPorts e d)).toBool)] } else
  match placed t e defs lays jp (((t.canon d.ret.key).map boxed).getD d.ret.lay) d.name none d.ret (retPorts e d) with
  | .ok l => { r with ret := some l }
  | .error i => { r with issues := r.issues ++ [i] }

mutual
def instanceOf (k k' : Ty.Lean) : Bool :=
  k'.opaqueKey || match k, k' with
    | .app h _ as, .app h' _ as' => h == h' && instancesOf as as'
    | .arrow d c, .arrow d' c' => instanceOf d d' && instanceOf c c'
    | _, _ => catchall% unlevel k == unlevel k'
def instancesOf : List Ty.Lean → List Ty.Lean → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => instanceOf k k' && instancesOf ks ks'
  | _, _ => false
end

def layKey : Ty → Option Ty.Lean
  | .struct (.lean k) _ | .sum (.lean k) | .adt (.lean k) => some k
  | .arr e => (layKey e).map fun k => .app ``Array [] [k]
  | _ => catchall% none

def Table.fits (t : Table) (A : HashMap Ty.Key AdtInfo) (k : Ty.Lean) (l : Ty) : Bool :=
  let fits (u : Ty.Lean) := (t.canon u).any (t.accepts A u · l)
  fits k || (layKey l).any fun k' => instanceOf k k' && fits k'

def twins (t : Table) (A : HashMap Ty.Key AdtInfo) (d : Decl) : List Issue :=
  let tys := d.foldBinders (fun (m : HashMap Var Place.TL) x tl => m.insert x tl) {}
  let fits := t.fits A
  d.body.fold (fun acc c => match c with
    | .let y ty _ (.conv _ x) _ =>
      match tys[x.var]? with
      | some tx => if fits tx.key tx.lay || fits ty.key ty.lay then acc else acc ++ [Issue.twin d.name y tx.key ty.key tx.lay ty.lay]
      | none => acc
    | _ => catchall% acc) []

def natKey : Ty.Lean → Bool
  | .sized _ u | .bounded _ u => natKey u
  | k => k == .natTy

def lowerDecl (t : Table) (e : Rep.Env) (elide : Bool) (d : Decl) : List Issue × Decl :=
  let d := d.clearWants
  let r := declLays t e (!elide) d
  let tys := d.foldBinders (fun (m : HashMap Var Place.TL) x tl => m.insert x tl) {}
  let layOf (v : Var) : Option Ty := r.lays[v]? <|> (tys[v]?).map (·.lay)
  let natEnd (v : Var) : Bool := (tys[v]?).any (natKey ·.key)
  let d := d.mapTL fun x tl => match r.lays[x]? with
    | some l => tl.relay l
    | none => tl
  let d := match r.ret with
    | some l => { d with ret := d.ret.relay l }
    | none => d
  let body := d.body.map { bind := fun y tl ct a k => match a with
    | .var x =>
      match layOf x.var, layOf y with
      | some lx, some ly =>
        if Ty.sameRep lx ly then .let y tl ct a k
        else
          let tl := if natEnd x.var && !natEnd y then tl.withKey ((ly.bound?.map (Ty.Lean.bounded · .natTy)).getD .natTy) else tl
          .let y tl ct (.conv { src := lx, dst := ly } x) k
      | _, _ => .let y tl ct a k
    | .conv c x =>
      match layOf x.var, layOf y with
      | some lx, some ly =>
        if (c.mode matches .copy) && Ty.sameRep lx ly && (elide || !Ty.sameRep c.src c.dst) then .let y tl ct (.var x) k
        else .let y tl ct (.conv { c with src := lx, dst := ly } x) k
      | _, _ => .let y tl ct a k
    | a => catchall% .let y tl ct a k }
  let d := { d with body }
  let left := if elide then d.body.collect fun
      | .let y _ _ (.conv c _) _ => if Ty.sameRep c.src c.dst then [Issue.sameRep d.name y c.src c.dst] else []
      | _ => catchall% []
    else []
  (r.issues ++ twins t e.adts d ++ left, d)

def typedIssues (q : Program) : List Issue :=
  let D := q.declMap
  let X := q.extMap
  let A := q.adtMap
  q.decls.filterMap fun d =>
    if Layout.declOk D X A d then none else
    let Γ := Layout.envOf d
    some (.untyped d.name (d.body.collect fun
      | .let x t _ e _ => if Layout.exprOk D X A Γ t.lay e then [] else [x]
      | _ => catchall% []).head?)

def issues (tgt : Gear.Layout.Data) (pol : Layout.Policy) (q : Program) : List Issue :=
  let t := Table.of tgt pol q
  let e := Rep.Env.of q
  q.decls.flatMap (fun d => let r := declLays t e true d; r.issues ++ r.moved.map (·.2) ++ twins t e.adts d) ++ typedIssues q

structure Decisions where
  moved : List (Lean.Name × Var) := []
  trips : List (Lean.Name × Var) := []
  refused : List (Lean.Name × Option Var × Ty.Lean × Bool) := []

def decisions (tgt : Gear.Layout.Data) (pol : Layout.Policy) (elide : Bool) (p : Program) : Decisions :=
  let t := Table.of tgt pol p
  let e := Rep.Env.of p
  p.decls.foldl (fun s d =>
    let r := declLays t e (!elide) d
    { moved := s.moved ++ r.moved.map fun (x, _) => (d.name, x), trips := s.trips ++ r.trips.map (d.name, ·),
      refused := s.refused ++ r.refused.map (d.name, ·) }) {}

def inKey (tgt : Gear.Layout.Data) (pol : Layout.Policy) (q : Program) : Bool := (issues tgt pol q).isEmpty

def program (tgt : Gear.Layout.Data) (pol : Layout.Policy) (elide : Bool) (p : Program) : Except (List Issue) Program :=
  let t := Table.of tgt pol p
  let e := Rep.Env.of p
  let rs := p.decls.map (lowerDecl t e elide)
  let q := (p.withDecls (rs.map (·.2))).withAdts (t.adts p)
  match rs.flatMap (·.1) ++ typedIssues q with
  | [] => .ok q
  | is => .error is

end Hpl.Lower

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure LowerP where
  target : Gear.Layout.Data
  layout : Options.LayoutPolicy

def lower : Pass Unit Unit phU phU where
  name := "lower"
  Params := LowerP
  params c _ := { target := c.flags.targetOrHost.layout, layout := c.layout }
  enabled c := c.lower.isSome && c.unbox
  finish := .snapS
  run prm _ p := do
    match Lower.program prm.target { flags := prm.layout } true p with
    | .ok q => return (.out q, ())
    | .error is =>
      let shown := (is.take 20).map (s!"\n  {·.text}")
      throw (.msg s!"leaner: -Z lower: {is.length} binders break the layout table or its edges:{String.join shown}")

end Hpl.Pipeline.Passes
