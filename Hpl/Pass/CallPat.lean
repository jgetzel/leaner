module

import Hpl.Front.Analysis
import Gear.Graph
import Hpl.Front.IR.Text
import Hpl.Front.CodeKit
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
import Hpl.Pass.Closure
import Hpl.Base.InlineLimit
import Hpl.Front.Fresh
import Hpl.Front.IRUtil
import Hpl.Front.Par
import Hpl.Pass.VersionBase
import Hpl.Pass.LayoutEnv
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.HashMap.Lemmas
public import Hpl.Spec.Place
import Hpl.Front.IRKey
import Hpl.Front.Rep
import Hpl.Pass.Place
import Hpl.Pass.PlaceCheck
import Hpl.Pass.PlaceSub
open Gear

public section

namespace Hpl.CallPat

open Std (HashMap HashSet)

deriving instance BEq for Lit

inductive Constant where
  | literal (l : Lit)
  | global (g : Lean.Name)
  deriving BEq, Hashable, Inhabited

def Constant.expr : Constant → Expr
  | .literal l => .lit l
  | .global g => .prim g []

inductive Pat where
  | known (ty : Ty) (value : Constant)
  | leaf (ty : Ty)
  | box (ty : Ty)
  | pap (fn : Lean.Name) (sym : String) (arity : Nat) (args : List (Var × Pat))
  | ctor (cidx size usize ssize : Nat) (fields : List ((Slot × Var) × Pat))
  deriving Inhabited

def slotKey : Slot → String
  | .obj i => s!"o{i}" | .usize i => s!"u{i}" | .scalar w o t => s!"s{w}.{o}:{Gear.Text.text t}"

def Pat.key : Pat → String
  | .known _ v => s!"constant:{hash v}"
  | .leaf t => if t == .obj then "_" else s!"_:{Gear.Text.text t}"
  | .box t => s!"box:{Gear.Text.text t}"
  | .pap g _ n as => s!"pap({g}/{n}{"".intercalate (as.map (", " ++ ·.2.key))})"
  | .ctor c sz u ss fs => s!"ctor{c}/{sz}.{u}.{ss}({", ".intercalate (fs.map fun pa => s!"{slotKey pa.1.1}={pa.2.key}")})"

def Pat.hasPap : Pat → Bool
  | .known .. | .leaf _ | .box _ => false
  | .pap .. => true
  | .ctor _ _ _ _ fs => fs.any (·.2.hasPap)

def Pat.depth : Pat → Nat
  | .known .. | .leaf _ | .box _ => 0
  | .pap _ _ _ as => 1 + as.foldl (fun m a => max m a.2.depth) 0
  | .ctor _ _ _ _ fs => 1 + fs.foldl (fun m f => max m f.2.depth) 0

partial def resolve (defs : HashMap Var Expr) (x : Var) : Var :=
  match defs[x]? with
  | some (.var y) => resolve defs y
  | some (.proj s o) => match defs[resolve defs o]? with
    | some (.ctor _ _ _ _ fs) => match fs.find? (·.1 == s) with
      | some (_, y) => resolve defs y
      | none => x
    | _ => x
  | none | some (.lit _) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk _) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => x

partial def patOf (key : Var → Ty.Lean) (defs : HashMap Var Expr) (t : Ty) (x : Var) : Pat × List Var :=
  let x := resolve defs x
  match defs[x]? with
  | some (.pap g s n as) =>
    let rs := as.map fun a => patOf key defs .obj a.var
    (.pap g s n ((as.zip rs).map fun (a, r) => (a.var, r.1)), rs.flatMap (·.2))
  | some (.ctor c sz u ss fs) =>
    let rs := fs.map fun (s, y) => ((s, y.var), patOf key defs (Slot.ty s) y)
    (.ctor c sz u ss (rs.map fun (s, r) => (s, r.1)), rs.flatMap (·.2.2))
  | some (.conv cv z) => if cv.kind (key x) == .box then (.box cv.held, [z.var]) else (.leaf t, [x])
  | none | some (.lit _) | some (.var _) | some (.call ..) | some (.prim ..) | some (.proj ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk _) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => (.leaf t, [x])

def interesting (p : Program) : HashSet (Lean.Name × Nat) :=
  Analysis.Demand.positions <| Analysis.demand p fun d =>
    { direct := d.body.collect fun
        | .let _ _ _ (.ap c _) _ => [c.var]
        | .let _ _ _ (.proj _ x) _ | .cases x .. => [x.var]
        | _ => catchall% [] }

def maxCopies : Nat := 8

def spend (budget cost : Nat) : Option Nat := do
  guard (cost ≤ budget)
  return budget - cost

def staticBudget (budget : Nat) : SVal → Option Nat
  | .scalar n => spend budget (1 + n.log2 / 64)
  | .str s => spend budget (1 + s.utf8ByteSize / 8)
  | .ctor _ fs => do
    fs.attach.foldlM (fun b ⟨v, _⟩ => staticBudget b v) (← spend budget 1)
  | .clo _ s _ fs => do
    fs.attach.foldlM (fun b ⟨v, _⟩ => staticBudget b v) (← spend budget (1 + s.utf8ByteSize / 8))

def Constant.budget (budget : Nat) : Constant → Option Nat
  | .literal (.static v) => staticBudget budget v
  | .literal (.str s) => staticBudget budget (.str s)
  | .literal (.nat n) | .literal (.int _ n) => staticBudget budget (.scalar n)
  | .literal (.bool _) | .literal (.f64 _) | .literal (.f32 _) | .literal (.boxed ..) | .literal .erased | .global _ => spend budget 1

def constantsFit (vs : List Constant) : Bool :=
  (vs.foldlM Constant.budget Inline.loopMax).isSome

def constant? (globals : HashSet Lean.Name) : Expr → Option Constant
  | .lit .erased => none
  | .lit l => some (.literal l)
  | .prim f [] => if globals.contains f then some (.global f) else none
  | _ => catchall% none

def constantGlobals (p : Program) : HashSet Lean.Name :=
  p.exts.foldl (fun gs e => if e.kind matches .const _ true then gs.insert e.name else gs) {}

def loopSized (d : Decl) : Bool :=
  d.body.nodeCount + d.formals.length ≤ Inline.loopMax

structure Plan where
  positions : HashSet (Lean.Name × Nat)
  modes : Bool
  late : Bool := false
  globals : HashSet Lean.Name := {}

def loopPlan (modes : Bool) (p : Program) : Plan := Id.run do
  let mut positions : HashSet (Lean.Name × Nat) := {}
  for d in p.decls do
    let self := d.body.argVarsTo d.name
    if self.isEmpty || !loopSized d then continue
    for ((x, t), i) in d.params.zipIdx do
      if t.key.explicit && !t.key.hasVar && self.all (·[i]? == some x) then
        positions := positions.insert (d.name, i)
  return { positions, modes, late := true, globals := constantGlobals p }

def Plan.select (plan : Plan) (tys : HashMap Var Place.TL) (defs : HashMap Var Expr) (pv : HashSet Var)
    (g : Lean.Name) (i : Nat) (pt : Place.TL) (a : Operand) : Option (Pat × List Var) := do
  guard (plan.positions.contains (g, i))
  if plan.late then
    let y := resolve defs a.var
    let t ← tys[y]?
    guard (a.cast.isNone && t.key == pt.key && t.lay == pt.lay)
    let v ← constant? plan.globals (← defs[y]?)
    return (.known pt.lay v, [])
  let (pat, leaves) := patOf (fun v => ((tys[v]?).map (·.key)).getD .anyTy) defs pt.lay a.var
  guard ((pat matches .pap .. | .ctor ..) && (pat.hasPap || pv.contains (resolve defs a.var)))
  return (pat, leaves)

structure St where
  memo : HashMap (Lean.Name × String × List Constant) Lean.Name := {}
  count : HashMap Lean.Name Nat := {}
  todo : Array (Decl × HashSet Var × Nat) := #[]
  requests : HashMap Lean.Name (Option Ty) := {}
  log : Array Event := #[]
  changed : Bool := false
  used : Std.HashSet Lean.Name := {}

abbrev M := StateT St Pipeline.LogM

def nestedKey (tys : HashMap Var Place.TL) (y : Var) (template : Option Ty.Lean) : M Ty.Lean := do
  if let some k := template then return k
  let some t := tys[y]?
    | throw (.msg s!"leaner: callpat: missing type key for x_{y}")
  return t.key

def build (D : Ty.Datas) (decls : HashMap Lean.Name Decl) (tys : HashMap Var Place.TL)
    (x : Var) (src : Place.TL) (next : Var) :
    Pat → M (List (Var × Place.TL × Expr) × List (Var × Place.TL) × Var)
  | .known t v => pure ([(x, src.retype { key := src.key, ty := src.ty, lay := t }, v.expr)], [], next)
  | .leaf t => pure ([], [(x, Place.TL.stated src.key t)], next)
  | .box t => pure ([(x, { key := src.key, ty := .ofLay t, lay := .obj }, .box t (Operand.of next))], [(next, Place.TL.stated src.key t)], next + 1)
  | .pap g s n as => do
    let slots := decls[g]?.bind (Closure.cloSlots · n)
    let (ls, ps, vs, next, _) ← as.foldlM (fun (ls, ps, vs, v, i) a => do
      let k := (slots.bind (·[i]?)).map fun | none => Ty.Lean.erasedTy | some (_, t) => t.key
      let ak ← nestedKey tys a.1 k
      let (l, p, next') ← build D decls tys v (.stated ak .obj) (v + 1) a.2
      return (ls ++ l, ps ++ p, vs ++ [Operand.of v], next', i + 1)) ([], [], [], next, 0)
    return (ls ++ [(x, { key := src.key, ty := if src.ty.isFn then src.ty else .closure, lay := .obj }, .pap g s n vs)], ps, next)
  | .ctor c sz u ss fs => do
    let (ls, ps, vs, next) ← fs.foldlM (fun (ls, ps, vs, v) a => do
      let (s, y) := a.1
      let fk ← nestedKey tys y (D.keyAt src.key (some c) s)
      let (l, p, next') ← build D decls tys v (.stated fk .obj) (v + 1) a.2
      return (ls ++ l, ps ++ p, vs ++ [(s, Operand.of v)], next')) ([], [], [], next)
    return (ls ++ [(x, src.retype { key := src.key, ty := src.ty, lay := .obj }, .ctor c sz u ss vs)], ps, next)

def fold (defs : HashMap Var Expr) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e _ k =>
      let (e, ct) := if e matches .proj .. then (let y := resolve defs x; if y != x then (.var (Operand.of y), false) else (e, ct)) else (e, ct)
      .let x t ct e k
    cases := fun _ x alts d => match defs[resolve defs x]? with
      | some (.ctor c ..) => (Code.arm? alts d c).getD .unreachable
      | _ => .cases x alts d }) () c

def site (D : Ty.Datas) (G : Place.Types) (tys : HashMap Var Place.TL) (decls : HashMap Lean.Name Decl) (plan : Plan) (caller : Lean.Name)
    (hints : HashMap Var Ty) (defs : HashMap Var Expr) (pv : HashSet Var) (lim : Option Nat) (x : Var) (g : Lean.Name) (xs : List Operand) : M Expr := do
  let keep := Expr.call g xs
  let some d := decls[g]? | return keep
  if d.formals.length != xs.length then return keep
  let sel := (d.formals.zip xs).zipIdx.map fun ((p, a), i) =>
    (p, a, plan.select tys defs pv g i p.tl a)
  let pats := sel.filterMap (·.2.2)
  if pats.isEmpty then return keep
  let values := pats.filterMap fun | (.known _ v, _) => some v | _ => none
  if plan.late && !constantsFit values then return keep
  let key := ";".intercalate (sel.map fun (_, _, s) => (s.map (·.1.key)).getD "-")
  let note (outcome : Outcome) := modify fun s =>
    { s with log := s.log.push ⟨caller, x, g, outcome, key⟩, changed := s.changed || (outcome matches .specialised _) }
  if d.keepsCode plan.modes then
    note (.kept .annotated); return keep
  let depth := pats.foldl (fun m (p, _) => max m p.depth) 0
  if depth > lim.getD depth then
    note (.kept (.depth (lim.getD 0))); return keep
  let args := sel.flatMap fun (_, a, s) => match s with | some (_, ls) => ls.map Operand.of | none => [a]
  let uret := if plan.late then d.ret.want else d.ret.want <|> hints[x]?
  let leafHints := sel.map fun (_, _, s) => match s with
    | some (_, ls) => ls.map fun v => tys[v]?.bind (·.want)
    | none => []
  let dropped := if plan.late then [] else sel.filterMap fun (p, a, s) => s.map fun _ => (p.tl.ty, a.cast.or (tys[a.var]?.map (·.ty)))
  let σ := G.fixed d.tvars (dropped.map (·.1)) (dropped.map (·.2))
  let fixes := σ.zipIdx.any fun p => p.1 != .var p.2 []
  let T (tl : Place.TL) : Place.TL := if fixes then tl.instTy σ else tl
  let mkey := s!"{g}\t{key}\t{Gear.Text.text uret}" ++ (if leafHints.any (·.any (·.isSome)) then s!"\t{Gear.Text.text leafHints}" else "") ++
    (if fixes then s!"\t{σ.map Place.ltyName}" else "")
  let identity := (g, mkey, values)
  if let some cp := (← get).memo[identity]? then
    note (.specialised cp)
    return .call cp args
  let n := (← get).count.getD g 0
  if n ≥ maxCopies then
    note (.kept (.copies maxCopies)); return keep
  let tag := Made.callPat (hash (plan.late, mkey, values))
  let cp := tag.name g
  if (← get).used.contains cp then
    match decls[cp]? with
    | some e =>
      if e.made.head? == some (g, tag) && e.params.length == args.length then
        note (.specialised cp); return .call cp args
      throw (.msg s!"leaner: two call-pattern copies of different content hash to the same name: {cp}")
    | none => throw (.msg s!"leaner: two call-pattern copies of different content hash to the same name: {cp}")
  let mut next := Decl.firstVar d
  let mut lets : List (Var × Place.TL × Expr) := []
  let mut formals : List Decl.Param := []
  let mut lhs : List (Var × Ty) := []
  for ((p, _, s), hs) in sel.zip leafHints do
    match s with
    | none => formals := formals ++ [{ p with tl := T p.tl }]
    | some (pat, _) =>
      let (ls, ps, next') ← build D decls tys p.x (T p.tl) next pat
      lets := lets ++ ls; formals := formals ++ ps.map Decl.Param.plain; next := next'
      lhs := lhs ++ (ps.zip hs).filterMap fun ((y, yt), h?) => if yt.lay == .obj then h?.map (y, ·) else none
  let copy : Decl := Decl.inferWants { d with
    name := cp, made := (g, tag) :: d.made, formals, ret := T d.ret, internal := true
    body := Code.wrapPlain lets (if fixes then d.body.mapTL fun _ tl => T tl else d.body) } lhs
  let copy := { copy with ret := copy.ret.keepHint (!·.tupOnly) }
  modify fun s => { s with
    memo := s.memo.insert identity cp, count := s.count.insert g (n + 1), used := s.used.insert cp
    requests := s.requests.insert cp uret, todo := s.todo.push (copy, lets.foldl (fun h (y, _) => h.insert y) {}, lim.getD depth) }
  note (.specialised cp)
  return .call cp args

def calls (D : Ty.Datas) (G : Place.Types) (tys : HashMap Var Place.TL) (decls : HashMap Lean.Name Decl) (plan : Plan) (caller : Lean.Name)
    (hints : HashMap Var Ty) (defs : HashMap Var Expr) (pv : HashSet Var) (lim : Option Nat) (c : Code) : M Code := Code.rewriteM (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e _ k => match e with
      | .call g xs => do
        let e ← site D G tys decls plan caller hints defs pv lim x g xs
        return .let x t ct e (← k)
      | _ => (.let x t ct e ·) <$> k }) () c

private def resultSources (body : Code) : List (Var × Var) :=
  (body.fold (b := (({} : HashMap Var Var), [])) fun (roots, results) c => match c with
    | .let x _ _ (.var y) _ => (roots.insert x (roots.getD y.var y.var), results)
    | .ret y => (roots, (y.var, roots.getD y.var y.var) :: results)
    | _ => catchall% (roots, results)).2

private def agreed : List (Option Ty) → Option Ty
  | some t :: rest => if rest.all (·.any (t.sameStorage ·)) then some t else none
  | _ => none

private def returnHints (decls : HashMap Lean.Name Decl) (cands : List Decl)
    (requests : HashMap Lean.Name (Option Ty) := {}) : HashMap Lean.Name Decl := Id.run do
  let stated (d : Decl) := d.ret.want.isSome && d.ret.inferred.isNone
  let names := HashSet.ofList ((cands.filter (!stated ·)).map (·.name))
  let mut calls : Graph Lean.Name := {}
  let mut hints : HashMap Lean.Name (List (Option Ty)) := {}
  let mut binders : HashMap Lean.Name (List Var) := {}
  for d in cands do
    let defs := Version.lets {} d.body
    let ws := d.wants
    let mut known := (requests.getD d.name d.ret.want).toList.map some
    let mut deps := []
    let mut vars := []
    for (y, z) in resultSources d.body do
      vars := y :: z :: vars
      if y != z then
        if let some t := ws[y]? then known := some t :: known
      if let some t := ws[z]? then known := some t :: known
      match defs[z]? with
      | some (.call g _) =>
        if names.contains g then deps := g :: deps
        else known := (decls[g]?.bind (·.ret.want)) :: known
      | none => if !ws.contains z then known := none :: known
      | some _ => pure ()
    calls := calls.insert d.name deps
    hints := hints.insert d.name known
    binders := binders.insert d.name (dedup vars)
  let mut solved : HashMap Lean.Name Decl := {}
  for comp in Graph.sccs calls (cands.map (·.name)) do
    let member := match comp with
      | [f] => (· == f)
      | _ => (HashSet.ofList comp).contains
    let mut possible := comp.flatMap (hints.getD · [])
    for f in comp do
      for g in calls.getD f [] do
        unless member g do possible := (solved[g]?.bind (·.ret.want)) :: possible
    let result := agreed possible
    for f in comp do
      let some d := decls[f]? | continue
      let d := match result with
        | some t =>
          let d := d.inferWants ((binders.getD f []).map (·, t))
          if stated d then d else d.inferRet t
        | none => if stated d then d else { d with ret := d.ret.setWant none }
      solved := solved.insert f d
  return solved

def program (modes : Bool) (p : Program) (phase := Pipeline.When.early) : Pipeline.LogM Program := do
  let plan := match phase with
    | .early => { positions := interesting p, modes }
    | .late => loopPlan modes p
  if plan.late && plan.positions.isEmpty then return p
  let targets : HashSet Lean.Name := plan.positions.fold (fun s (f, _) => s.insert f) {}
  let decls : HashMap Lean.Name Decl := p.declMap
  let G := Place.Types.ofProgram p
  let datas := p.datas
  let simplify (d : Decl) (b : Code) :=
    let ks := b.keyMap d.params
    (Code.dce (fun x e => if plan.late then e matches .lit _ | .var _
      else (e matches .pap .. | .ctor .. | .proj .. | .var _) || e.conv?.any fun (c, _) => (c.kind (ks.getD x .anyTy)) matches .box | .unbox) b).1
  let mut st : St := { used := Fresh.used p }
  let mut done : HashMap Lean.Name Decl := {}
  for d in p.decls.toArray.qsort (·.name.cmp ·.name == .lt) do
    unless d.body.any (fun | .let _ _ _ (.call f _) _ => targets.contains f && (!plan.late || d.name != f) | _ => false) do continue
    let hints := if plan.late then {} else d.wants
    let (b, st') ← (calls datas G d.tlMap decls plan d.name hints (Version.lets {} d.body) {} none d.body).run { st with changed := false }
    st := st'
    if st.changed then done := done.insert d.name { d with body := simplify d b }
  let mut out : Array Decl := (p.decls.map fun d => done.getD d.name d).toArray
  let mut i := 0
  while true do
    let some (d, pv, lim) := st.todo[i]? | break
    i := i + 1
    if plan.late then
      let (b, st') ← (calls datas G d.tlMap decls plan d.name {} (Version.lets {} d.body) pv (some lim) d.body).run st
      st := st'
      out := out.push { d with body := simplify d b }
      continue
    let b := fold (Version.lets {} d.body) d.body
    let (b, _) := (Closure.rw datas d.name decls (fun _ _ => false) d.tlMap (fun _ _ => ([], [])) (fun _ => false) false {} b).run { next := Decl.firstVar { d with body := b } }
    let defs := Version.lets {} b
    let ws := d.wants
    let results := dedup ((resultSources b).map (·.2))
    let known := results.filterMap fun y => ws[y]? <|> (match defs[y]? with
      | some (.call g _) => decls[g]?.bind (·.ret.want)
      | _ => none)
    let request := st.requests.getD d.name d.ret.want
    let demand := agreed ((request.toList ++ known).map some)
    let utys := match demand with
      | some t => results.foldl (fun m y => m.insertIfNew y t) ws
      | none => ws
    let tys := ({ d with body := b } : Decl).tlMap
    let (b, st') ← (calls datas G tys decls plan d.name utys defs pv (some lim) b).run st
    st := st'
    out := out.push { d with body := simplify d b }
  Pipeline.LogM.events (.callpat st.log)
  if plan.late || st.requests.isEmpty then return p.withDecls out.toList
  let ds := out.toList
  let copies := ds.filter (st.requests.contains ·.name)
  let cands := copies.filter (·.ret.lay == .obj)
  let solved := returnHints (copies.foldl (fun m d => m.insert d.name d) decls) cands st.requests
  return p.withDecls (ds.map fun d => solved.getD d.name d)

def layoutIn (decls : HashMap Lean.Name Decl) (key : Var → Ty.Lean) (ws : HashMap Var Ty) (defs : HashMap Var Expr) (jas : HashMap Var (List Var))
    (tys : HashMap Var Ty) (seen : List Var) (v : Var) : Option Ty :=
  let r := resolve defs v
  let own (y : Var) : Option Ty := match tys[y]? with | some .obj | none => none | some t => some t
  ws[v]? <|> own v <|> ws[r]? <|> own r <|> match defs[r]? with
    | some (.call g _) => (decls[g]?).bind (·.ret.want)
    | some (.conv cv _) => if cv.kind (key r) == .box then some cv.held else none
    | some (.lit _) | some (.var _) | some (.prim ..) | some (.ctor ..) | some (.proj ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk _) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => none
    | none =>
      if seen.contains r then none else
      match _h : jas[r]? with
      | some (a :: as) =>
        let ts := (a :: as).map (layoutIn decls key ws defs jas tys (r :: seen))
        match ts with
        | some t :: rest => if rest.all (· == some t) then some t else none
        | _ => none
      | _ => none
termination_by unseen jas.keys seen

def layoutVia (key : Var → Ty.Lean) (defs : HashMap Var Expr) (jas : HashMap Var (List Var)) (seen : List Var) (v : Var) : List Var :=
  if seen.contains v then [] else
  match _h : defs[v]? with
  | some (.var y) => v :: layoutVia key defs jas (v :: seen) y
  | some (.conv cv _) => if cv.kind (key v) == .box then [] else [v]
  | some (.lit _) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.proj ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk _) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => [v]
  | none => v :: match _h' : jas[v]? with
    | some ys => ys.flatMap (layoutVia key defs jas (v :: seen))
    | none => []
termination_by unseen (defs.keys ++ jas.keys) seen

def accCases (x : Var) (c : Code) : Bool := c.any fun
  | .cases y .. => y == x
  | _ => false

def accJmp (x : Var) (c : Code) : Bool := c.any fun
  | .jmp _ ys => ys.any (·.var == x)
  | _ => false

def accLayout? (decls : HashMap Lean.Name Decl) (d : Decl) (ws : HashMap Var Ty) (i : Nat) (p : Var) : Option (Ty × List Var × List Var) := Id.run do
  let defs := Version.lets {} d.body
  let jas := Version.jpArgs d.body
  let tys := d.tyMap
  let keys := d.keyMap
  let key (v : Var) : Ty.Lean := keys.getD v .anyTy
  let layoutOf := layoutIn decls key ws defs jas tys []
  let mut acc : List Var := [p]
  let mut el : Option Ty := none
  let mut via : List Var := []
  let lets := (Version.lets {} d.body).toList
  let mut changed := true
  while changed do
    changed := false
    for (x, e) in lets do
      if acc.contains x then continue
      match e with
      | .prim g [_, a, v] =>
        if Prim.op? g == some (.arr .arr .push) && acc.contains a.var then
          let some t := layoutOf v | return none
          if t == .obj || el.any (· != t) then return none
          el := some t; acc := x :: acc; changed := true
          via := (layoutVia key defs jas [] v).filter (fun y => tys[y]?.all (· == .obj)) ++ via
      | .call g ys => if g == d.name && (ys[i]?).any (fun y => acc.contains y.var) then acc := x :: acc; changed := true
      | .var y => if acc.contains y then acc := x :: acc; changed := true
      | .lit _ | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => pure ()
  let some t := el | return none
  let okUse (x : Var) : Bool := lets.all fun (_, e) => match e with
    | e@(.prim g [_, _, v]) => if Prim.op? g == some (.arr .arr .push) then v.var != x else !(Expr.vars e).contains x
    | .call g ys => if g == d.name then ys.zipIdx.all fun (y, j) => y.var != x || j == i else !ys.any (·.var == x)
    | .var _ => true
    | e@(.lit _) | e@(.prim ..) | e@(.ctor ..) | e@(.proj ..) | e@(.conv ..) | e@(.pap ..) | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.mk _) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..) | e@(.op ..) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) => !(Expr.vars e).contains x
  let bad := acc.any fun x => !okUse x || accCases x d.body || accJmp x d.body
  if bad then return none
  return some (.arr t, acc, via.eraseDups)

private def accHints (p : Program) (copies : Lean.NameSet) : Program × Array String := Id.run do
  let mut decls : HashMap Lean.Name Decl := p.declMap
  let mut log := #[]
  for d0 in p.decls do
    unless copies.contains d0.name do continue
    for ((x, _), i) in d0.params.zipIdx do
      let some d := decls[d0.name]? | continue
      if d.formals.any (fun p => p.x == x && p.tl.want.isSome) then continue
      let some (t, acc, via) := accLayout? decls d d.wants i x | continue
      let mut starts : List (Lean.Name × Var) := []
      let mut ok := true
      for c in decls.values do
        if c.name == d.name then continue
        let defs := Version.lets {} c.body
        let uses := Layout.readsC c.body
        for (_, e) in defs.toList do
          let .call g ys := e | continue
          unless g == d.name do continue
          let some y := ys[i]? | ok := false; continue
          match defs[y.var]? with
          | some (.prim f _) =>
            if Prim.emptyOf? f == some .arr && (c.wants[y.var]?).isNone && uses.count y.var == 1 then starts := (c.name, y.var) :: starts
            else ok := false
          | _ => ok := false
      unless ok do continue
      let ws := d.wants
      let accd := acc.filter (fun y => !ws.contains y)
      let viad := via.filter (fun y => !ws.contains y)
      let retAcc := (Code.rets d.body).all acc.contains
      let newRet := retAcc && d.ret.want.isNone && d.ret.lay == .obj
      let el := match t with | .arr e => e | e => e
      let d := if newRet then d.inferRet t else { d with ret := d.ret.keepHint (!·.tupOnly) }
      decls := decls.insert d.name (d.inferWants (accd.map (fun y => (y, t)) ++ viad.map (fun y => (y, el))))
      for (cn, y) in starts do
        if let some c := decls[cn]? then decls := decls.insert cn (c.inferWants [(y, t)])
      log := log.push s!"libacc\t{d.name}\tx_{x}\t{t.show}"
  return ((p.mapDecls fun d => decls.getD d.name d), log)

def copyRets (p : Program) : Program × Array String := Id.run do
  let names := p.libraryCopies
  let (p, accLog) := accHints p names
  let mut decls : HashMap Lean.Name Decl := p.declMap
  let copies := p.decls.filter fun d => names.contains d.name && d.ret.lay == .obj
  let cands := copies.filter (·.ret.want.isNone)
  let retKeyed (d : Decl) : Decl :=
    let keys := d.keyMap
    match ((Code.rets d.body).map (keys[·]?)).eraseDups with
    | [some k] => if k.closed && k != d.ret.key then { d with ret := d.ret.withKey k } else d
    | _ => d
  let solved := returnHints decls cands
  for d in cands do
    decls := decls.insert d.name (retKeyed (solved.getD d.name d))
  let log := copies.foldl (fun log d => match (decls.getD d.name d).ret.want with
    | some t => log.push s!"libret\t{d.name}\t{t.show}"
    | none => log) accLog
  return ((p.mapDecls fun d => decls.getD d.name d), log)

end Hpl.CallPat

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def callpat : Pass Unit Program {} {} where
  name := "callpat"
  Params := Gates
  params c _ := gates [.callpat, .unique] c
  finish := .snapS
  run g _ p := do
    let q ← if g.off .callpat then logged (p, #[]) else CallPat.program (!g.off .unique) p
    return (.out q, p)

def copyrets : Pass Unit Unit {} {} where
  name := "copyrets"
  label := "libcall-late"
  enabled c := !c.flags.off .libcall
  run _ _ p := do return (.out (← logged (CallPat.copyRets p)), ())

end Hpl.Pipeline.Passes
