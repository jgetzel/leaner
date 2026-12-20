module

import Hpl.Front.CodeKit
public import Hpl.Front.IRUtil
public import Hpl.Pass.PassTypes
import Hpl.Pass.RCDefs
public import Hpl.Spec.Place

public section

namespace Hpl.Fields

open Std (HashMap HashSet)
open Hpl.Version

private def raw : Slot → Bool
  | .obj _ => false
  | _ => true

def fieldsOf : Ty → Option (List Ty)
  | .struct _ r =>
    let objs := r.fields.filter (!raw ·.1)
    if r.lean == .ctor 0 && !objs.isEmpty && objs.zipIdx.all (fun ((l, _), i) => l == .obj i)
        && r.fields.all (fun (l, t) => !raw l || Ty.isScalar t)
    then some (r.fields.map (·.2)) else none
  | _ => none

private def locsOf : Ty → List Slot
  | .struct _ { fields := fs, .. } => fs.map (·.1)
  | _ => []


def idxOf (t : Option Ty) (s : Slot) : Option Nat :=
  match t, s with
  | some t, s => (locsOf t).findIdx? (·.sameAt s)
  | none, .obj i => some i
  | none, _ => none

def norm (adts : HashMap Ty.Key AdtInfo) : Ty → Ty
  | t@(.adt n) =>
    match adts[n]? with
    | some { ctors := [c], .. } =>
      if c.leanHdr.usize == 0 && c.leanHdr.ssize == 0 && c.fields.zipIdx.all (fun (f, i) => f.1 == .obj i)
      then .struct n (Layout.structRec 0 (c.fields.zipIdx.map fun (f, i) => (.obj i, f.2)) (params := c.params)) else t
    | _ => t
  | t => t


private def retBuild (c : Code) : Bool := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let _ _ _ (.ctor ..) k => k ()
  | .let _ t _ (.conv cv _) k => cv.kind t.key == .box && k ()
  | .ret _ => true
  | .let _ _ _ (.lit ..) _ | .let _ _ _ (.var ..) _ | .let _ _ _ (.call ..) _ | .let _ _ _ (.prim ..) _ | .let _ _ _ (.proj ..) _ | .let _ _ _ (.pap ..) _ | .let _ _ _ (.ap ..) _ | .let _ _ _ (.arith ..) _ | .let _ _ _ (.natCmp ..) _ | .let _ _ _ (.mk ..) _ | .let _ _ _ (.field ..) _ | .let _ _ _ (.vmk ..) _ | .let _ _ _ (.vfield ..) _ | .let _ _ _ (.op ..) _ | .let _ _ _ (.reset ..) _ | .let _ _ _ (.reuse ..) _ | .let _ _ _ (.wide ..) _ | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. | .dec .. => false) () c

private def readOf : Expr → Option (Slot × Operand)
  | .proj sl a => some (sl, a)
  | .field i a | .vfield _ i a => some (.obj i, a)
  | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .vmk .. | .op .. | .reset .. | .reuse .. | .wide .. => none

def jpParams (c : Code) : List (JoinId × Nat × Var × Place.TL) := c.collect fun
  | .jp j ps _ _ _ => ps.zipIdx.map fun ((x, t), i) => (j, i, x, t)
  | .let .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => []

inductive Use where
  | proj (sl : Slot)
  | natSmall (result : Var)
  | cased
  | call (g : Lean.Name) (i : Nat)
  | ctor (ret : Bool)
  | jmp (j : JoinId) (i : Nat)
  | ret
  | dec
  | other

def Use.ok (strict : Bool) (up : Lean.Name → Nat → Bool) (jpOk : JoinId → Nat → Bool) (retOk : Bool) (ok : Slot → Bool) : Use → Bool
  | .proj sl => ok sl
  | .call g i => up g i
  | .ctor rb => !strict || (retOk && rb)
  | .jmp j i => jpOk j i
  | .ret => retOk
  | .cased => true
  | .natSmall _ | .dec | .other => false

abbrev Reads := List (Slot × Var × Place.TL)

structure Index where
  uses : HashMap Var (List Use) := {}
  readsRev : HashMap Var Reads := {}
  cased : HashSet Var := {}
  jps : Array (JoinId × Nat × Var × Place.TL) := #[]
  callsRev : List (Lean.Name × List Operand) := []
  hints : HashMap Var Ty := {}

def Index.reads (ix : Index) (x : Var) : Reads := (ix.readsRev.getD x []).reverse

private def addUse (m : HashMap Var (List Use)) (y : Var) (u : Use) : HashMap Var (List Use) :=
  m.insert y (u :: m.getD y [])

private def Index.use (ix : Index) (y : Var) (u : Use) : Index :=
  { ix with uses := addUse ix.uses y u }

private def Index.other (ix : Index) (e : Expr) : Index :=
  { ix with uses := e.vars.foldl (fun m y => addUse m y .other) ix.uses }

private def Index.expr (ix : Index) (x : Var) (t : Place.TL) (e : Expr) (projOnly : Bool) (rb : Option Bool) : Index :=
  match readOf e with
  | some (sl, y) =>
    let ix := ix.use y.var (.proj sl)
    if projOnly && !(e matches .proj ..) then ix else
    { ix with readsRev := ix.readsRev.insert y.var ((sl, x, t) :: ix.readsRev.getD y.var []) }
  | none =>
    match e with
    | .conv cv y => match cv.kind t.key with
      | .natSmall => ix.use y.var (.natSmall x)
      | .box | .unbox | .rebox | .natBox | .retag | .reshape => ix.other e
    | .call g xs =>
      let uses := xs.zipIdx.foldl (fun m (y, i) => addUse m y (.call g i)) ix.uses
      { ix with uses, callsRev := (g, xs) :: ix.callsRev }
    | .ctor .. => { ix with uses := e.vars.foldl (fun m y => addUse m y (.ctor (rb.getD false))) ix.uses }
    | _ => catchall% ix.other e

inductive TagPolicy where
  | single
  | zero

private def addHint (m : HashMap Var Ty) (x : Var) (t : Place.TL) : HashMap Var Ty :=
  match t.hint with
  | some w => m.insertIfNew x w
  | none => m

def Index.of (body : Code) (tags : TagPolicy := .single) (projOnly : Bool := false)
    (params : Option (List (Var × Place.TL)) := none) : Index :=
  let init : Index := { hints := (params.getD []).foldl (fun m (x, t) => addHint m x t) {} }
  (body.fold (fun (ix, rb) c =>
    let ix := if params.isSome then { ix with hints := c.binderStep addHint ix.hints } else ix
    match c with
    | .let x t _ e k =>
      let rb := match e with
        | .ctor .. => rb.orElse fun _ => some (retBuild k)
        | .conv cv _ => if cv.kind t.key == .box then rb else none
        | _ => catchall% none
      (ix.expr x t e projOnly rb, rb)
    | .jmp j xs => ({ ix with uses := xs.zipIdx.foldl (fun m (y, i) => addUse m y (.jmp j i)) ix.uses }, none)
    | .ret y => (ix.use y .ret, none)
    | .inc y _ _ => (ix.use y .other, none)
    | .dec y _ => (ix.use y .dec, none)
    | .cases x alts d =>
      let ix := ix.use x.var .cased
      let trivial := match tags with
        | .single => alts.length == 1 && d.isNone
        | .zero => alts.all (·.1 == 0)
      (if trivial then ix else { ix with cased := ix.cased.insert x.var }, none)
    | .jp j ps _ _ _ =>
      ({ ix with jps := ps.zipIdx.foldl (fun a ((x, t), i) => a.push (j, i, x, t)) ix.jps }, none)
    | .unreachable => (ix, none)) (init, (none : Option Bool))).1

private def Want.get (w : Want) (a : Operand) : Expr := match w.struct, w.slot with
  | true, .obj i => .field i a
  | _, s => .proj s a

private def Want.param (w : Want) : Place.TL := match w.unbox with
  | some t => Place.TL.stated w.read.key t
  | none => w.read.withObject none

def slotKey (D : Ty.Datas) (lay : Ty) (key : Ty.Lean) (l : Slot) (reads : Thunk Reads) : Except String Ty.Lean := do
  if let some k := D.keyAt key (some 0) l lay then return k
  let ks : List Ty.Lean := reads.get.filterMap fun (s, _, t) => if s.sameAt l then some t.key else none
  let [k] := ks.eraseDups | throw s!"leaner: fields: no unique type key for {repr l} of {key} from {repr ks}"
  return k

def wantsOf (D : Ty.Datas) (reads : Thunk Reads) (key : Ty.Lean) (t : Ty) (part : Slot → Place.LTy) (nested : Nat → Option Ty := fun _ => none) (nest : Ty → Bool := fun _ => false) : Except String (List Want) :=
  match fieldsOf t with
  | none => pure []
  | some tys => (tys.zip (locsOf t)).mapM fun (ft, l) => do
    let fk ← slotKey D t key l reads
    return match l with
    | .obj i =>
      let nt := if ft == .obj then nested i else none
      let ft := nt.getD ft
      { slot := .obj i, read := { Place.TL.stated fk .obj with ty := part (.obj i) }, unbox := if Ty.isScalar ft then some ft else none,
        hint := if ft != .obj && !Ty.isScalar ft then some ft else none, nest := nt.isSome || nest ft || (fieldsOf ft).isSome }
    | l => { slot := l.withTy ft, read := Place.TL.stated fk ft }

def dataWants (D : Ty.Datas) (reads : Thunk Reads) (G : Place.Types) (t : Place.TL) : Except String (List Want) :=
  match G.ctors t.ty with
  | [fs] => fs.mapM fun f => do
    let fk ← slotKey D .obj t.key f.lean reads
    return match f.lean with
    | .obj _ => { slot := f.lean, read := { Place.TL.stated fk .obj with ty := f.ty } }
    | .usize _ => { slot := f.lean, read := { Place.TL.usize with key := fk } }
    | .scalar _ _ t => { slot := f.lean, read := Place.TL.stated fk t }
  | _ => pure []

abbrev FieldMap := HashMap Var (List (Slot × Var × Option Ty))

structure St where
  next : Nat
  utys : List (Var × Ty) := []
  nested : List (Var × Var) := []
  sites : Array (Var × Lean.Name × Option Nat) := #[]
  gone : HashSet Var := {}
  failed : Bool := false
  tls : HashMap Var Place.TL := {}
  dropped : HashSet Var := {}
  rebuilt : Bool := false
  replaced : HashMap Var (Var × Place.TL) := {}
  writes : Decl.Writes := {}

abbrev N := StateM St

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }

def bindWants (ws : List Want) (parent : Option Var := none) : N (List (Slot × Var × Option Ty) × List (Var × Place.TL)) := do
  let mut fs := []
  let mut ps := []
  for w in ws do
    let v ← fresh
    if w.nest then
      if let some x := parent then modify fun s => { s with nested := (x, v) :: s.nested }
    if let some h := w.hint then modify fun s => { s with utys := (v, h) :: s.utys }
    fs := fs ++ [(w.slot, v, w.unbox)]
    modify fun s => { s with tls := s.tls.insert v w.param }
    if w.keep then ps := ps ++ [(v, w.param)] else modify fun s => { s with gone := s.gone.insert v }
  return (fs, ps)

private def splitWith {α : Type} (binder : α → Var × Place.TL) (project : α → Var × Place.TL → α)
    (ps : List α) (pos : List (Nat × List Want)) : N (List α × FieldMap) := do
  let mut out := []
  let mut fields : FieldMap := {}
  for (p, i) in ps.zipIdx do
    let (x, t) := binder p
    match pos.lookup i with
    | some ws =>
      modify fun s => { s with tls := s.tls.insert x t }
      let (fs, qs) ← bindWants ws (some x)
      fields := fields.insert x fs
      out := out ++ qs.map (project p)
    | none => out := out ++ [p]
  return (out, fields)

def splitParams := splitWith (α := Var × Place.TL) id fun _ => id

def splitFormals := splitWith Decl.Param.binder fun p (x, tl) =>
  { x, tl, borrowed := p.borrowed, lent := p.lent }

structure Ctx where
  calls : HashMap Lean.Name (Lean.Name × List (Nat × List Want)) := {}
  jps : HashMap JoinId (List (Nat × List Want)) := {}
  tys : HashMap Var Ty := {}
  counted : Bool := false
  writes : Decl.Writes := {}

private def boxed (bx : HashMap Var (Ty × Operand)) (t : Ty) (y : Var) : Option Operand :=
  match bx[y]? with
  | some (t', b) => if t' == t && !t.holds then some b else none
  | none => none

private def conv (bx : HashMap Var (Ty × Operand)) (b : Operand) (w : Want) : N (Operand × List (Var × Place.TL × Expr)) := do
  let some t := w.unbox | return (b, [])
  if let some v := boxed bx t b.var then return (v, [])
  let v ← fresh
  return (Operand.of v, [(v, Place.TL.stated w.read.key t, Expr.unbox t b)])

private def fieldOf (fresh : Bool) (ctors : HashMap Var (List (Slot × Operand))) (bx : HashMap Var (Ty × Operand)) (reads : List (Var × Slot × Var)) (a : Operand) (w : Want) :
    N (Option (Operand × List (Var × Place.TL × Expr))) := do
  if let some (_, b) := (ctors[a.var]?).bind (·.find? (Place.sameCell ·.1 w.slot)) then return some (← conv bx b w)
  if !w.held then return none
  if let some (_, _, y) := reads.find? fun (b, s, _) => b == a.var && Place.sameCell s w.slot then return some (← conv bx (Operand.of y) w)
  if !(fresh && w.fresh) then return none
  let f ← Hpl.fresh
  let (v, ps) ← conv bx (Operand.of f) w
  return some (v, (f, w.read.withObject none, w.get a) :: ps)

private def args (fresh : Bool) (fields : FieldMap) (ctors : HashMap Var (List (Slot × Operand))) (bx : HashMap Var (Ty × Operand)) (reads : List (Var × Slot × Var))
    (pos : List (Nat × List Want)) (xs : List Operand) : N (Option (List (Var × Place.TL × Expr) × List Var × List Operand)) := do
  let mut pre := []
  let mut decs := []
  let mut out := []
  for (a, i) in xs.zipIdx do
    let some ws := pos.lookup i | out := out ++ [a]; continue
    if let some fs := fields[a.var]? then
      for w in ws do
        let some (_, f, _) := fs.find? (Place.sameCell ·.1 w.slot) | return none
        if w.keep then out := out ++ [Operand.of f] else if w.read.lay.holds then decs := decs ++ [f]
      continue
    for w in ws do
      if !w.keep && !w.read.lay.holds then continue
      let some (v, ps) ← fieldOf fresh ctors bx reads a w | return none
      pre := pre ++ ps
      if w.keep then out := out ++ [v] else decs := decs ++ [v.var]
  return some (pre, decs, out)

private def release (decs : List Var) (k : Code) : N Code := do
  let g := (← get).gone
  return decs.foldr (fun y k => if g.contains y then k else .dec y k) k

private def rebuild (c : Ctx) (x : Var) (fs : List (Slot × Var × Option Ty)) : N ((Code → Code) × Var) := do
  let t ← fresh
  modify fun s => { s with utys := (t, (c.tys[x]?).getD .obj) :: s.utys, rebuilt := true }
  let (n, u, ss) := match c.tys[x]? with
    | some (.struct _ r) => (r.leanHdr.objs, r.leanHdr.usize, r.leanHdr.ssize)
    | _ => (fs.length, 0, 0)
  let s ← get
  let some xt := s.tls[x]? | modify fun s => { s with failed := true }; return (id, x)
  let mut slots : List (Slot × Operand) := []
  let mut boxes : List (Var × Place.TL × Expr) := []
  for (sl, f, ub) in fs do
    match ub with
    | some ft =>
      let b ← fresh
      let some tl := s.tls[f]? | modify fun s => { s with failed := true }; return (id, x)
      boxes := boxes ++ [(b, (Place.TL.stated tl.key ft).produced .obj, .box ft (Operand.of f))]
      slots := slots ++ [(sl, Operand.of b)]
    | none => slots := slots ++ [(sl, Operand.of f)]
  return (fun k => Code.wrapPlain boxes (.let t (xt.produced .obj) false (.ctor 0 n u ss slots) k), t)

structure Env where
  fields : FieldMap := {}
  ctors : HashMap Var (List (Slot × Operand)) := {}
  tags : HashMap Var Nat := {}
  bx : HashMap Var (Ty × Operand) := {}
  reads : List (Var × Slot × Var) := []
  ren : HashMap Var Operand := {}
  noCell : HashSet Var := {}

private def owned (fs : List (Slot × Var × Option Ty)) (keep : Nat → Bool) (k : Code) : N Code := do
  let tls := (← get).tls
  return fs.foldr (fun (sl, f, _) k => match sl with
    | .obj i => if keep i && (tls[f]?).any (·.lay.isObj) then .dec f k else k
    | .usize _ | .scalar .. => k) k

private def learn (c : Ctx) (ctors : HashMap Var (List (Slot × Operand))) (x : Var) (fs : List (Slot × Operand)) : HashMap Var (List (Slot × Operand)) :=
  if c.counted then ctors else ctors.insert x fs

private def construct (c : Ctx) (v : Env) (x : Var) (ty : Place.TL) (ct : Bool) (ci : Nat) (cfs : List (Slot × Operand))
    (mk : List (Slot × Operand) → Expr) (droppable : Bool) (k : Env → N Code) : N Code := do
  if !cfs.any (v.fields.contains ·.2.var) then
    let k' ← k { v with ctors := learn c v.ctors x cfs, tags := v.tags.insert x ci }
    return if !droppable || mentions x k' then .let x ty ct (mk cfs) k' else k'
  let mut wraps := []
  let mut cfs' : List (Slot × Operand) := []
  for (sl, y) in cfs do
    if let some fs := v.fields[y.var]? then
      let (w, t) ← rebuild c y.var fs
      wraps := wraps ++ [w]; cfs' := cfs' ++ [(sl, { y with var := t })]
    else cfs' := cfs' ++ [(sl, y)]
  let k' ← k v
  return wraps.foldr (fun w k => w k) (.let x ty ct (mk cfs') k')

def rw (c : Ctx) (v : Env) (code : Code) : N Code := Code.walk (fun v _ fc => match fc with
  | .let x ty ct e0 k => do
    let e := substExpr v.ren e0
    if let some w := c.writes.at? x e0 then
      modify fun s => { s with writes := substWrite v.ren x e w s.writes }
    if let some (sl, a) := readOf e then
      if let some fs := v.fields[a.var]? then
        let hit := fs.find? (Place.sameCell ·.1 sl)
        if let some (_, f, _) := hit then
          modify fun s => if s.replaced.contains f then s else { s with replaced := s.replaced.insert f (x, ty) }
        match hit with
        | some (_, f, some t) =>
          let k' ← k { v with bx := v.bx.insert x (t, Operand.of f) }
          return if mentions x k' then .let x (ty.relay .obj) ct (.box t (Operand.of f)) k' else k'
        | some (_, f, none) => return ← k { v with ren := v.ren.insert x { var := f, cast := if ct then some ty.ty else none } }
        | none => modify (fun s => { s with failed := true }); return ← k v
      if let some (_, b) := (v.ctors[a.var]?).bind (·.find? (Place.sameCell ·.1 sl)) then
        return ← k { v with ren := v.ren.insert x { b with cast := if ct then some ty.ty else b.cast } }
      return .let x ty ct e (← k { v with reads := (a.var, sl, x) :: v.reads })
    match e with
    | .var y =>
      if !ct && y.cast.isNone && v.fields.contains y.var && v.tags.contains y.var then
        return ← k { v with ren := v.ren.insert x y }
      return .let x ty ct e (← k v)
    | .ctor ci n u ss cfs => construct c v x ty ct ci cfs (.ctor ci n u ss) true k
    | .reuse w ci n u ss st cfs =>
      if v.noCell.contains w.var then construct c v x ty ct ci cfs (.ctor ci n u ss) true k
      else construct c v x ty ct ci cfs (.reuse w ci n u ss st) false k
    | e@(.conv cv y) => match cv.kind ty.key with
      | .box => do
        let k' ← k { v with bx := v.bx.insert x (cv.held, y) }
        return if mentions x k' then .let x ty ct e k' else k'
      | .unbox =>
        if let some b := boxed v.bx cv.held y.var then return ← k { v with ren := v.ren.insert x { var := b.var, cast := if ct then some ty.ty else b.cast } }
        return .let x ty ct e (← k v)
      | .natSmall => do
        let k' ← k v
        return if (← get).gone.contains y.var then k' else .let x ty ct e k'
      | .rebox | .natBox | .retag | .reshape => return .let x ty ct e (← k v)
    | e@(.call g xs) =>
      let some (cp, pos) := c.calls[g]? | return .let x ty ct e (← k v)
      let k' ← k v
      match ← args true v.fields v.ctors v.bx v.reads pos xs with
      | some (pre, decs, as) =>
        modify fun s => { s with sites := s.sites.push (x, g, some (pre.filter (·.2.2 matches .proj ..)).length) }
        return Code.wrapPlain pre (← release decs (.let x ty ct (.call cp as) k'))
      | none =>
        modify fun s => { s with sites := s.sites.push (x, g, none) }
        return .let x ty ct e k'
    | e@(.reset n y mv) =>
      let some fs := v.fields[y.var]? | return .let x ty ct e (← k v)
      modify fun s => { s with dropped := s.dropped.insert y.var }
      unless (List.range n).all fun i => fs.any (Place.sameCell ·.1 (.obj i)) do modify fun s => { s with failed := true }
      owned fs (fun i => i < n && !mv.any (·.1 == i)) (← k { v with noCell := v.noCell.insert x })
    | e@(.mk xs) => return .let x ty ct e (← k { v with ctors := learn c v.ctors x (xs.zipIdx.map fun (y, i) => (.obj i, y)) })
    | e@(.vmk ci xs) => return .let x ty ct e (← k { v with ctors := learn c v.ctors x (xs.zipIdx.map fun (y, i) => (.obj i, y)), tags := v.tags.insert x ci })
    | e@(.lit ..) | e@(.prim ..) | e@(.proj ..) | e@(.pap ..) | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.field ..) | e@(.vfield ..) | e@(.op ..) | e@(.wide ..) => return .let x ty ct e (← k v)
  | .jp j ps jc b k => do
    let (ps', fields, jc') ← match c.jps[j]? with
      | some pos => do
        let (ps', fs) ← splitParams ps pos
        let parent (y : Var) : Option Var := fs.fold (fun r x f => if f.any (·.2.1 == y) then some x else r) none
        pure (ps', fs.fold (fun m y f => m.insert y f) v.fields, jc.reparam ps ps' parent)
      | none => pure (ps, v.fields, jc)
    return .jp j ps' jc' (← b { v with fields }) (← k v)
  | .jmp j xs => do
    let xs := xs.map (substOp v.ren)
    let some pos := c.jps[j]? | return .jmp j xs
    let some (pre, decs, as) ← args true v.fields v.ctors v.bx v.reads pos xs
      | modify fun s => { s with failed := true }; return .jmp j xs
    return Code.wrapPlain pre (← release decs (.jmp j as))
  | .cases x alts d => do
    let x := substOp v.ren x
    if v.fields.contains x.var then
      let t := v.tags[x.var]?.getD (match alts, d with
        | [(t, _)], none => t
        | _, _ => 0)
      match alts.lookup t <|> d with
      | some a => a v
      | none => return .unreachable
    else
      let known := v.tags[x.var]?
      let dead := { v with ctors := v.ctors.erase x.var, tags := v.tags.erase x.var, reads := v.reads.filter (·.1 != x.var) }
      let alts' ← alts.mapM fun ta => return (ta.1, ← ta.2 (if known.any (· != ta.1) then dead else v))
      let d' ← d.mapM (· (if known.any fun t => alts.any (·.1 == t) then dead else v))
      if let some t := v.tags[x.var]? then
        if let some b := (alts'.lookup t).orElse fun _ => d' then
          if !mentions x.var b then return b
      return .cases x alts' d'
  | .ret x => do
    let x := substOp v.ren x
    let some fs := v.fields[x.var]? | return .ret x
    let (w, t) ← rebuild c x.var fs
    return w (.ret { x with var := t })
  | .inc x n k => return .inc (substOp v.ren (.of x)).var n (← k v)
  | .dec x k => do
    let x := (substOp v.ren (.of x)).var
    let k' ← k v
    if v.noCell.contains x then return k'
    if let some fs := v.fields[x]? then
      modify fun s => { s with dropped := s.dropped.insert x }
      return ← owned fs (fun _ => true) k'
    return if (← get).gone.contains x then k' else .dec x k'
  | .unreachable => return .unreachable) v code

def wrapper (c : Ctx) (d : Decl) : N Code := do
  let r ← fresh
  rw c {} (.let r (d.ret.produced d.ret.lay) false (.call d.name (d.formals.map (Operand.of ·.x))) (.ret (Operand.of r)))

end Hpl.Fields
