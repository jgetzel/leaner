module

import Hpl.Front.CodeKit
import Gear.Fix
import Std.Data.HashMap.AdditionalOperations
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
public import Hpl.Front.Fresh
import Hpl.Front.IRUtil
import Hpl.Front.Par
import Hpl.Front.PrimSym
open Gear

public section

namespace Hpl.RefCell

open Std (HashMap)

def cell? (t : Ty) : Option AdtInfo :=
  match t with
  | .struct n r =>
    if !r.fields.any (·.2 matches .arr _) then none else do
      let slots ← r.fields.mapM fun (loc, ft) => match loc with
        | .obj i => if ft.isObj then some (Slot.Of.obj i) else none
        | .usize i => if ft == .usize then some (Slot.Of.usize i) else none
        | .scalar w o _ => if ft matches .bool | .u8 | .u16 | .u32 | .u64 | .f64 | .f32 then some (Slot.Of.scalar w o ft) else none
      some { name := .cell n, deep := false, ctors := [Layout.leanRec r.cidx ((slots.zip r.fields).map fun (s, _, ft) => (s, ft)) (params := r.params)] }
  | _ => none

def op? (f : Lean.Name) : Option (Option Nat × Bool) :=
  (Prim.refOp? f).bind fun
    | .take | .get | .swap => some (Prim.arg? f .val, true)
    | .set | .put => some (Prim.arg? f .val, false)
    | .mk => none

inductive St where
  | any | ty (t : Ty) | bad (why : Reason)
  deriving Inhabited

def St.join : St → St → St
  | .any, s | s, .any => s
  | .bad w, _ | _, .bad w => .bad w
  | .ty a, .ty b => if a == b then .ty a else .bad (.conflict a b)

inductive Use where
  | bad (why : Reason)
  | cell (t : Ty)
  | arg (g : Lean.Name) (i : Nat)
  | inspect
  | project (slot : Slot) (x : Var)

def root (defs : HashMap Var Expr) (x : Var) : Var :=
  chase defs (fun x e => match e.alias? with | some y => .inl y | none => .inr x) id defs.size x

def content (ws : HashMap Var Ty) (defs : HashMap Var Expr) (v : Var) : Use :=
  match ws[root defs v]? with
  | some t => if (cell? t).isSome then .cell t else .bad (.noCell v t)
  | none => .bad (.noType v)

def uses (d : Decl) (defs : HashMap Var Expr) (c : Code) : List (Var × Use) :=
  let ws := d.wants
  c.collect fun
  | .let x _ _ e _ =>
    let bad (why : Reason) (ys : List Var) := ys.map fun y => (root defs y, Use.bad why)
    let badO (why : Reason) (ys : List Operand) := bad why (ys.map (·.var))
    (match e with
      | .var _ => []
      | .call g ys => ys.zipIdx.map fun (y, i) => (root defs y, .arg g i)
      | .prim f ys =>
        if Prim.refOp? f == some .mk && ys.length == 3 then (x, content ws defs ys[2]!.var) :: badO .stored ys
        else match op? f with
          | some (vi, res) =>
            if ys.length != (if vi.isSome then 4 else 3) then badO (.prim f) ys else
              (ys.zipIdx.filter (·.2 != 2)).map (fun (y, _) => (root defs y, Use.bad (.prim f))) ++
              (if res then [(root defs ys[2]!.var, content ws defs x)] else []) ++
              (vi.toList.map fun i => (root defs ys[2]!.var, content ws defs ys[i]!.var))
          | none => badO (.prim f) ys
      | .ctor .. => bad .ctor (Expr.vars e)
      | .pap .. | .ap .. => bad .closure (Expr.vars e)
      | .proj s y => [(root defs y, .project s x)]
      | .lit .. | .conv .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => bad .read (Expr.vars e)
      | .op o ys => badO (.operation o.what) ys)
  | .jp .. => []
  | .jmp _ xs => xs.map fun y => (root defs y.var, .bad .jump)
  | .cases x .. => [(root defs x, .inspect)]
  | .ret x => [(root defs x, .bad .returned)]
  | .inc x .. | .dec x _ => [(root defs x, .bad .counted)]
  | .unreachable => []

private structure ResultCell where
  path : List Slot
  ty : Ty
  sources : List Var

private def results (d : Decl) : List ResultCell := Id.run do
  let (defs, counts) := d.body.defUses .altsFirst
  let ws := d.wants
  let rec through : Nat → Var → List ResultCell
    | 0, _ => []
    | fuel + 1, x => Id.run do
      unless counts[x]? == some 1 do return []
      match defs[x]? with
      | some (.prim g [_, _, a]) =>
        unless Prim.refOp? g == some .mk do return []
        let .cell t := content ws defs a.var | return []
        return [⟨[], t, [x]⟩]
      | some (.ctor _ _ _ _ fields) =>
        return fields.flatMap fun (s, a) =>
          (through fuel a.var).map fun r => { r with path := s :: r.path }
      | some (.var a) => return through fuel a.var
      | _ => catchall% return []
  let first :: rest := d.body.rets.map (through defs.size) | return []
  return rest.foldl (fun rs next => rs.filterMap fun r => do
    let v ← next.find? fun v => v.path == r.path && v.ty == r.ty
    return { r with sources := v.sources ++ r.sources }) first

private structure UseIndex where
  defs : HashMap Var Expr := {}
  byVar : HashMap Var (List Use) := {}
  children : HashMap (Var × Slot) Var := {}
  members : HashMap Var (List Var) := {}
  escapes : Std.HashSet Var := {}

private def indexUses (returned : HashMap Lean.Name (List ResultCell)) (defs : HashMap Var Expr)
    (us : List (Var × Use)) : UseIndex := Id.run do
  let mut byVar : HashMap Var (List Use) := {}
  let mut group : HashMap Var Var := {}
  let mut children : HashMap (Var × Slot) Var := {}
  let mut members : HashMap Var (List Var) := {}
  let mut escapes : Std.HashSet Var := {}
  for (x, u) in us do
    byVar := byVar.insert x (u :: byVar.getD x [])
    if returned.isEmpty then continue
    let some parent := group[x]? <|> (do
      let .call g _ ← defs[x]? | none
      guard (returned.contains g)
      return x) | continue
    match u with
    | .inspect => pure ()
    | .project s y =>
      let child := children.getD (parent, s) y
      children := children.insert (parent, s) child
      group := group.insert y child
      members := members.insert child (y :: members.getD child [])
    | .bad _ | .cell _ | .arg .. => escapes := escapes.insert parent
  return { defs, byVar := byVar.map fun _ xs => xs.reverse, children, members, escapes }

private def UseIndex.projections (us : UseIndex) : List Slot → Var → Option (List Var)
  | [], x => some ((us.members.getD x [x]).filter us.byVar.contains)
  | s :: ss, x => do
    guard (!us.escapes.contains x)
    us.projections ss (← us.children[(x, s)]?)

private def clone (made : List (Lean.Name × Made)) (g : Lean.Name) (ps : List Nat) : Lean.Name × List (Lean.Name × Made) :=
  let c := Made.refCell ps
  match made with
  | (b, v) :: t =>
    if v == .fast || v == .slow then
      let base := c.name b
      (v.name base, (base, v) :: (b, c) :: t)
    else (c.name g, (g, c) :: made)
  | [] => (c.name g, [(g, c)])

structure Rw where
  next : Nat
  hints : List (Var × Ty) := []
  want : List (Lean.Name × List (Nat × Ty)) := []
  log : Array Event := #[]
  made : Fresh.MadeMap := {}
  datas : Ty.Datas := {}
  tls : HashMap Var Place.TL := {}
  results : HashMap Var (List (Nat × Ty)) := {}

abbrev M := StateT Rw (Except String)

instance : Supply .var Rw := { get := Rw.next, set := fun s n => { s with next := n } }

def repack (c : Rec) (v : Operand) (target : Option Var) (t : Place.TL) : M (Var × List (Var × Place.TL × Expr)) := do
  let D := (← get).datas
  let ps ← c.placed.mapM fun f => do
    let some k := D.keyAt t.key (some c.cidx) f.lean
      | throw s!"leaner: refcell: missing type key for {repr f.lean} of {t.key} at x_{v.var}"
    return (← fresh, f.lean, k)
  let x ← match target with | some x => pure x | none => fresh
  let lh := c.leanHdr
  let reads := ps.map fun (p, s, k) => (p, Place.TL.stated k (Slot.ty s), Expr.proj s v)
  return (x, reads ++ [(x, t, .ctor c.cidx lh.objs lh.usize lh.ssize (ps.map fun (p, s, _) => (s, Operand.of p)))])

def toCell (a : AdtInfo) (v : Operand) : M (Var × List (Var × Place.TL × Expr)) := do
  let some c := a.ctors.head? | throw s!"leaner: refcell: no constructor for {a.name}"
  let some t := (← get).tls[v.var]? | throw s!"leaner: refcell: unbound x_{v.var}"
  let (cv, ls) ← repack c v none (Place.TL.stated t.key .obj)
  modify fun s => { s with hints := (cv, .adt a.name) :: s.hints }
  return (cv, ls)

def rw (fn : Lean.Name) (defs : HashMap Var Expr) (priv : HashMap Var Ty) (c : Code) : M Code := Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => do
    let k' ← k
    let keep := Code.let x t ct e k'
    match e with
    | .call g ys =>
      let ps := ys.zipIdx.filterMap fun pa => (priv[root defs pa.1]?).map (pa.2, ·)
      let ps := ps ++ (← get).results.getD x []
      if ps.isEmpty then return keep
      let cn := (clone ((← get).made.getD g []) g (ps.map (·.1))).1
      modify fun s => { s with want := (g, ps) :: s.want, log := s.log.push (.call fn x g cn) }
      return .let x t ct (.call cn ys) k'
    | .prim f ys =>
      if Prim.refOp? f == some .mk then
        let (some ty, some v) := (priv[x]?, ys[2]?) | return keep
        let some a := cell? ty | return keep
        let (cv, ls) ← toCell a v
        modify fun s => { s with log := s.log.push (.localCell fn x ty) }
        return Code.wrapPlain ls (.let x t false (.prim f (ys.set 2 (Operand.of cv))) k')
      let (some (vi, res), some r) := (op? f, ys[2]?) | return keep
      let some ty := priv[root defs r.var]? | return keep
      let some a := cell? ty | return keep
      let (ys, pre) ← match vi with
        | some i => do
          let some v := ys[i]? | throw s!"leaner: refcell: missing value at argument {i} of {f}"
          let (cv, ls) ← toCell a v
          pure (ys.set i (Operand.of cv), ls)
        | none => pure (ys, [])
      if !res then return Code.wrapPlain pre (.let x t false (.prim f ys) k')
      let cv ← fresh
      modify fun s => { s with hints := (cv, .adt a.name) :: s.hints }
      let some c := a.ctors.head? | throw s!"leaner: refcell: no constructor for {a.name}"
      let (_, ls) ← repack c (.of cv) x (t.relay .obj)
      return Code.wrapPlain (pre ++ [(cv, t.produced .obj, .prim f ys)]) (.cases (Operand.of cv) [(c.cidx, Code.wrapPlain ls k')] none)
    | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => return keep }) () c

def program (modes : Bool) (p : Program) : Except String (Program × Report) := do
  let decls : HashMap Lean.Name Decl := p.declMap
  let mo := Fresh.madeOf p.decls
  let bodies : HashMap Lean.Name (HashMap Var Expr × List (Var × Use)) := p.decls.foldl (fun m d =>
    let defs := Version.lets {} d.body
    m.insert d.name (defs, uses d defs d.body)) {}
  let cells := bodies.fold (fun (s : Lean.NameSet) f (_, us) =>
    if us.any (·.2 matches .cell _) then s.insert f else s) {}
  if cells.isEmpty then return (p, {})
  let returned := p.decls.foldl (fun (m : HashMap Lean.Name (List ResultCell)) d =>
    if d.keepsCode modes || !cells.contains d.name then m else
    let rs := results d
    if rs.isEmpty then m else m.insert d.name rs) {}
  let us := bodies.map fun _ (defs, rows) => indexUses returned defs rows
  let copyable (g : Lean.Name) (n : Nat) : Option Decl := (decls[g]?).filter fun d => d.formals.length == n && !d.keepsCode modes
  let stOf (st : HashMap (Lean.Name × Nat) St) (ix : UseIndex) (x : Var) : St :=
    (ix.byVar.getD x []).foldl (fun s u => s.join (match u with
      | .bad w => .bad w
      | .inspect => .bad .matched
      | .project .. => .bad .read
      | .cell t => .ty t
      | .arg g i => match decls[g]? with
        | some d => if (copyable g d.formals.length).isSome && i < d.formals.length then st.getD (g, i) .any
                    else .bad (.annotated g)
        | none => .bad (.passed g))) .any
  let round (st : HashMap (Lean.Name × Nat) St) : Fix.Step (HashMap (Lean.Name × Nat) St) :=
    let (st, changed) := p.decls.foldl (init := (st, false)) fun acc d => d.params.zipIdx.foldl (init := acc) fun (st, changed) ((x, _), i) =>
      let s := stOf st (us.getD d.name {}) x
      let differs := match st.getD (d.name, i) .any, s with
        | .any, .any | .ty _, .ty _ | .bad _, .bad _ => false
        | _, _ => true
      if differs then (st.insert (d.name, i) s, true) else (st, changed)
    Fix.Step.ofChanged st changed
  let some st := (match Fix.iterate round (2 * p.decls.foldl (· + ·.params.length) 0 + 1) {} with
    | .converged st => some st
    | .fuelOut _ => none) | return (p, { events := #[.fuelOut] })
  let mut log : Array Event := #[]
  let mut tys : List Ty := []
  let mut requests : HashMap Lean.Name (HashMap Var (List (Nat × Ty))) := {}
  let mut privs : HashMap Lean.Name (HashMap Var Ty) := {}
  for d in p.decls do
    let mut priv : HashMap Var Ty := {}
    let mut needed : HashMap Var (List (Nat × Ty)) := {}
    let ix := us.getD d.name {}
    for (x, e) in ix.defs.toList do
      if let .call g args := e then
        let some rs := returned[g]? | continue
        let some callee := copyable g args.length | continue
        let mut outs := []
        for (r, i) in rs.zipIdx do
          let some xs := ix.projections r.path x | continue
          if xs.isEmpty then continue
          let .ty t := xs.foldl (fun s y => s.join (stOf st ix y)) (St.ty r.ty) | continue
          for y in xs do
            priv := priv.insert y t
            log := log.push (.localCell d.name y t)
          tys := t :: tys
          outs := (callee.formals.length + i, t) :: outs
        unless outs.isEmpty do needed := needed.insert x outs.reverse
      if let .prim g _ := e then if Prim.refOp? g == some .mk then
        match stOf st ix x with
        | .ty t => priv := priv.insert x t; tys := t :: tys
        | .bad w => if (ix.byVar.getD x []).any (· matches .cell _) then log := log.push (.kept d.name x w)
        | .any => pure ()
    privs := privs.insert d.name priv
    unless needed.isEmpty do requests := requests.insert d.name needed
  let mk (d : Decl) (name : Lean.Name) (made : List (Lean.Name × Made)) (ps : List (Nat × Ty)) : Except String (Decl × Rw) := do
    let priv := ps.foldl (fun m (i, t) => match d.formals[i]? with
      | some p => m.insert p.x t
      | none => match (returned.getD d.name [])[i - d.formals.length]? with
        | some r => r.sources.foldl (fun m x => m.insert x t) m
        | none => m) (privs.getD d.name {})
    if priv.isEmpty then return (d, { next := 0 }) else
      let (b, s) ← (rw name (us.getD d.name {}).defs priv d.body).run { next := Decl.firstVar d, made := mo, datas := p.datas, tls := d.tlMap, results := requests.getD d.name {} }
      return (Decl.putWants { d with name, made, internal := d.internal || name != d.name, body := b } s.hints, s)
  let mut out := #[]
  let mut want : List (Lean.Name × List (Nat × Ty)) := []
  for d in p.decls do
    let (d', s) ← mk d d.name d.made []
    out := out.push d'; want := want ++ s.want; log := log ++ s.log
  let mut made : List Lean.Name := []
  while true do
    let (g, ps) :: rest := want | break
    want := rest
    let (cn, lineage) := clone (mo.getD g []) g (ps.map (·.1))
    if made.contains cn then continue
    made := cn :: made
    let some d := decls[g]? | continue
    let (d', s) ← mk d cn lineage ps
    out := out.push d'; want := want ++ s.want; log := log ++ s.log
  let cells := tys.filterMap cell?
  let q := if cells.isEmpty then p else p.withAdts (p.adts ++ cells)
  if q.adtIndex.duplicate?.isSome then return (p, { events := log, undone := true })
  let q := (q.adtIndex.compact?.map q.withAdts).getD q
  return (q.withDecls out.toList, { events := log })

end Hpl.RefCell

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def refcell : Pass Unit Unit phN phN :=
  let ks : List Knob := [.refcell, .unique]
  { name := "refcell"
    Params := Bool × Gates
    params c _ := (c.unbox, gates ks c)
    finish := .snapS
    run := fun (unbox, g) _ counted => do
      if !unbox && counted.exts.any (·.kind matches .cffi ..) then
        throw (.msg "leaner: a call of a @[c_ffi] function passes hpl's contiguous arrays and structs: drop -Z no-unbox")
      if !unbox || g.off .refcell then return (.out counted, ())
      let q ← reported .refcell (← checkedAround counted (RefCell.program (!g.off .unique))
        (fun r report => { report with events := report.events.map (·.rename r) }))
      return (.out q, ()) }

end Hpl.Pipeline.Passes
