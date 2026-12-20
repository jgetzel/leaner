module

import Hpl.Front.CodeKit
import Gear.Fix
public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
public import Hpl.Pass.Fields
import Hpl.Front.IRUtil
import Hpl.Pass.Imply
import Hpl.Pass.Inline
import Hpl.Front.WalkP
import Gear.Dedup
import Std.Data.HashMap.AdditionalOperations
open Gear

public section

namespace Hpl.Kjp

open Std (HashMap HashSet)

abbrev Known := HashMap Var (Nat × List (Slot × Operand))

private def remember (env : Known) (x : Var) : Expr → Known
  | .ctor c _ _ _ fs => env.insert x (c, fs)
  | .vmk c fs => env.insert x (c, fs.zipIdx.map fun (v, i) => (.obj i, v))
  | .var y => match env[y.var]? with
    | some k => env.insert x k
    | none => env
  | .lit .. | .call .. | .prim .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => env

def learn (counts : HashMap Var Nat) (env : Known) (x : Var) (e : Expr) : Known :=
  if counts[x]? == some 1 then remember env x e else env

abbrev Incoming := Array (Array (Option (Var × Nat × List (Slot × Operand))))

structure Jumps where
  rows : HashMap JoinId Incoming := {}
  seen : HashSet JoinId := {}
  repeated : HashSet JoinId := {}

def Jumps.of (counts : HashMap Var Nat) (c : Code) (env : Known := {}) (active : HashSet JoinId := {}) : Jumps :=
  let scope : Code.Scope (Known × HashSet JoinId) := {
    letK := fun (env, js) x _ e => (learn counts env x e, js)
    jpK := fun (env, js) j _ _ => (env, js.insert j) }
  c.foldScoped .altsFirst scope (fun (env, js) ix n => match n with
    | .jp j .. =>
      if ix.seen.contains j then { ix with repeated := ix.repeated.insert j }
      else { ix with seen := ix.seen.insert j }
    | .jmp j xs =>
      if !js.contains j then ix else
      let row := xs.foldl (fun a x => a.push (env[x.var]?.map (x.var, ·))) #[]
      { ix with rows := ix.rows.alter j fun rs => some ((rs.getD #[]).push row) }
    | .let .. | .cases .. | .inc .. | .dec .. | .ret .. | .unreachable => ix) (env, active) {}

def Jumps.incoming (ix : Jumps) (j : JoinId) (counts : HashMap Var Nat) (env : Known) (k : Code) : Incoming :=
  let ix := if ix.repeated.contains j then Jumps.of counts k env {j} else ix
  ix.rows.getD j #[]

def jumped (rows : Incoming) (i : Nat) : Option (List (Nat × List (Slot × Operand))) := do
  let cs ← rows.foldrM (fun row cs => do return (← row[i]?.join) :: cs) []
  return (cs.mergeSort (·.1 ≤ ·.1)).map Prod.snd

structure Ctx where
  datas : Ty.Datas
  adts : HashMap Ty.Key AdtInfo
  firstVar : Var
  allowance : Nat
  counts : HashMap Var Nat
  jumps : Jumps
  tys : HashMap Var Place.TL
  counted : Bool
  writes : Decl.Writes := {}

def spineCases (p : Var) (c : Code) : Option (List (Nat × Code)) :=
  Code.walkP (ρ := HashSet Var) (fun aliases _ fc => match fc with
    | .cases y alts _ => if aliases.contains y.var then some (alts.map fun a => (a.1, a.2.1)) else none
    | .let x _ false (.var y) (_, k) =>
      k (if y.cast.isNone && aliases.contains y.var then aliases.insert x else aliases)
    | .let _ _ _ _ (_, k) | .inc _ _ (_, k) | .dec _ (_, k) | .jp _ _ _ _ (_, k) => k aliases
    | .jmp .. | .ret _ | .unreachable => none) {p} c

private def splitKey (cx : Ctx) (p : Var) (c : Nat) (s : Slot)
    (cs : List (Nat × List (Slot × Operand))) (read : Ty.Lean) : Ty.Lean := Id.run do
  let key := read.refineRead (cx.tys[p]?.bind fun t =>
    match t.lay, s with
    | .sum _, .obj i => cx.datas.valueField? cx.adts t.lay t.key c i
    | _, _ => cx.datas.keyAt t.key (some c) s (t.hint.getD t.lay))
  if !key.anyHead then return key
  let incoming : Option (List Ty.Lean) := (cs.filter (·.1 == c)).mapM fun (_, fs) => do
    let (_, a) ← fs.find? (·.1.sameAt s)
    return (← cx.tys[a.var]?).key
  let some (k :: ks) := incoming | return key
  return if ks.all (· == k) then key.refineRead (some k) else key

private structure Branch where
  tag : Nat
  slots : List Slot
  params : List (Var × Place.TL)
  body : Code
  writes : Decl.Writes
  size : Nat

private structure Demand where
  site : Var
  j : JoinId
  i : Nat
  jumps : Nat
  branches : List Branch
  cost : Nat

private def Demand.before (a b : Demand) : Bool :=
  if a.cost != b.cost then a.cost < b.cost
  else if a.jumps != b.jumps then a.jumps > b.jumps
  else if a.site != b.site then a.site < b.site
  else a.i ≤ b.i

private inductive Bid where
  | oversized
  | fit (d : Demand)

private def demand (cx : Ctx) (rows : Incoming) (fields : Thunk Fields.Index)
    (j : JoinId) (params : List (Var × Place.TL)) (i : Nat) (p : Var) (b : Code) : Option Bid := do
  let cs ← jumped rows i
  let tags := dedup (cs.map Prod.fst)
  if tags.length > 1 then
    let alts ← spineCases p b
    guard ((tags.filter fun tag => !alts.any (·.1 == tag)).length ≤ 1)
  let others := params.eraseIdx i
  let mut branches : List Branch := []
  let mut size := 0
  let mut largest := 0
  let rds := fields.get.reads p
  for c in tags do
    let incoming := (cs.filter (·.1 == c)).map Prod.snd
    let some fs := incoming.head? | none
    let ws := fs.filterMap fun (s, o) => (cx.tys[o.var]?.orElse fun _ => (rds.find? (Place.sameCell ·.1 s)).map (·.2.2)).map fun t =>
      ({ slot := s, read := t, fresh := false } : Fields.Want)
    let ((fm, fps), s1) := (Fields.bindWants ws).run { next := cx.firstVar }
    let (body, s2) := (Fields.rw { counted := cx.counted, writes := cx.writes } { fields := (∅ : Fields.FieldMap).insert p fm, tags := (∅ : HashMap Var Nat).insert p c } b).run s1
    guard (!s2.failed && !s2.rebuilt)
    let used := body.fold (Code.useStep (·.insert ·)) ({} : HashSet Var)
    guard (!used.contains p)
    let ps : List (Slot × Var × Place.TL) := (fm.zip fps).filterMap fun ((s, v, _), (_, t)) => do
      guard (used.contains v)
      let read := ((s2.replaced[v]?).map (·.2)).getD t
      return (s, v, (read.withKey (splitKey cx p c s cs read.key)).withObject none)
    if s2.dropped.contains p then
      guard (ws.length == fs.length && !ps.any fun (_, _, t) => t.lay.holds && !t.lay.isObj)
    let slots := ps.map (·.1)
    guard (incoming.all fun row => slots.all fun s => row.any (·.1 == s))
    let n := if tags.length == 1 then 0 else body.nodeCount
    size := size + n
    largest := max largest n
    if size - largest > cx.allowance then return .oversized
    branches := { tag := c, slots, params := others ++ ps.map Prod.snd, body, writes := s2.writes, size := n } :: branches
  branches := branches.mergeSort fun a b => if a.size == b.size then a.tag ≤ b.tag else a.size > b.size
  return .fit { site := (← params.head?).1, j, i, jumps := rows.size, branches, cost := size - largest }

private structure Bids where
  offers : Array Demand := #[]
  oversized : Bool := false

private def demands (cx : Ctx) (c : Code) : Bids :=
  Code.walkP (ρ := Known) (γ := Bids → Bids) (fun env _ fc acc => match fc with
    | .let x _ _ e (_, k) => k (learn cx.counts env x e) acc
    | .jp j ps _ (b, fb) (k, fk) =>
      let before := acc.offers.size
      let nested := fb env acc
      let acc := if ps.isEmpty || nested.offers.size != before then nested else Id.run do
        let rows := cx.jumps.incoming j cx.counts env k
        if rows.isEmpty || b.jumpsTo j then return nested
        let fields := Thunk.mk fun _ => Fields.Index.of b
        let mut best : Option Demand := none
        let mut oversized := nested.oversized
        for ((p, _), i) in ps.zipIdx do
          match demand cx rows fields j ps i p b with
          | none => continue
          | some .oversized => oversized := true
          | some (.fit d) =>
            if !best.any (·.before d) then best := some d
            if d.cost == 0 then break
        let offers := match best with | some d => nested.offers.push d | none => nested.offers
        return { offers, oversized }
      fk env acc
    | .cases _ alts d =>
      let acc := alts.foldl (fun a p => p.2.2 env a) acc
      match d with | some (_, f) => f env acc | none => acc
    | .inc _ _ (_, k) | .dec _ (_, k) => k env acc
    | .jmp .. | .ret _ | .unreachable => acc) {} c {}

private structure Split where
  first : JoinId
  i : Nat
  branches : List Branch

private structure Plan where
  splits : HashMap Var Split := {}
  writes : Decl.Writes := {}
  remaining : Nat
  log : Array String

private def prepare (first : Var) (g : Branch) (copy : Bool) : Inline.M Branch := do
  let st ← get
  let bound := if copy then g.params else g.params.filter (·.1 ≥ first)
  let ren : HashMap Var Var := bound.foldl (fun m (v, _) => m.insert v (st.next + m.size)) {}
  set { st with next := st.next + bound.length }
  let r (x : Var) := ren.getD x x
  let subst := Version.ofVars ren
  let body ← if copy then Inline.copy [] subst {} Code.ret g.body g.writes
    else do
      modify fun st => { st with writes := g.writes.rows.foldl (fun out (x, w) =>
        Version.substWrite subst x (Version.substExpr subst w.expr) w out) st.writes }
      pure (if bound.all fun (x, _) => r x == x then g.body else g.body.mapVars (.alpha r))
  return { g with body, writes := {}, params := g.params.map fun (x, t) => (r x, t) }

private def plan (d : Decl) (cx : Ctx) (log : Array String) : Plan := Id.run do
  let mut st : Inline.St := { next := cx.firstVar, nextJ := d.firstJoin, writes := d.writes }
  let mut out : Plan := { remaining := cx.allowance, log }
  let bids := demands cx d.body
  if bids.offers.isEmpty && bids.oversized then
    return { out with log := log.push s!"kjp\t{d.name}\tbudget\tkept\ta split would copy more than {cx.allowance} remaining nodes" }
  for req in bids.offers.toList.mergeSort Demand.before do
    if req.cost > out.remaining then break
    let first := st.nextJ
    let n := req.branches.length
    let (branches, next) := (req.branches.zipIdx.mapM fun (g, i) => prepare cx.firstVar g (i != 0)).run { st with nextJ := first + n }
    st := next
    out := { writes := st.writes, splits := out.splits.insert req.site { first, i := req.i, branches }
             remaining := out.remaining - req.cost
             log := out.log.push s!"kjp\t{d.name}\tjp {req.j}\tparam {req.i}\tsplit\tbranches={n}" }
  return out

private abbrev Routes := HashMap JoinId Split

private def redirect (env : Known) (routes : Routes) (j : JoinId) (ys : List Operand) : Option Code := do
  let some s := routes[j]? | return .jmp j ys
  let (c, fs) ← ys[s.i]? >>= fun a => env[a.var]?
  let (g, i) ← s.branches.zipIdx.find? (·.1.tag == c)
  let xs ← g.slots.mapM fun sl => (fs.find? (·.1 == sl)).map Prod.snd
  return .jmp (s.first + i) (ys.eraseIdx s.i ++ xs)

private def retarget (env : Known) (routes : Routes) (c : Code) : Option Code :=
  if routes.isEmpty then some c else
  Code.rewriteM (Code.Hooks.toRewrite { jmp := fun env => redirect env routes }
    { letK := fun env x _ e => remember env x e }) env c

private def applyPlan (plan : Plan) (c : Code) : Option Code :=
  let lookup (ps : List (Var × Place.TL)) := ps.head?.bind fun p => plan.splits[p.1]?
  Code.rewriteM (m := Option) (ρ := Known × Routes)
    { scope := {
        letK := fun (env, routes) x _ e => (remember env x e, routes)
        jpK := fun (env, routes) j ps _ => match lookup ps with
          | some s => (env, routes.insert j s)
          | none => (env, routes) }
      node := fun (env, routes) c f => match f with
        | .jmp j ys => redirect env routes j ys
        | .jp j ps jc b k => do
          let some s := lookup ps | return .jp j ps jc (← b) (← k)
          let mut out ← k
          for (g, i) in s.branches.zipIdx.reverse do
            let fields := g.params.drop (ps.length - 1)
            let ct := if jc.params.isEmpty then jc else JpContract.ofCounts
              (jc.counts.eraseIdx s.i ++ fields.map fun (_, t) => if t.lay.holds then jc.counts.getD s.i 0 else 0)
            out := .jp (s.first + i) g.params ct (← retarget env routes g.body) out
          return out
        | .ret _ | .unreachable => some c
        | .let .. | .cases .. | .inc .. | .dec .. => Code.F.embed <$> f.seq } ({}, {}) c

def thread (env : HashMap JoinId (List Var × JoinId × List Operand)) (c : Code) : StateM (Array (JoinId × JoinId)) Code :=
  Code.walk (ρ := HashMap JoinId (List Var × JoinId × List Operand)) (fun env c fc => match fc with
    | .jmp j ys => return match env[j]? with
      | some (ps, j2, zs) => .jmp j2 (zs.map (Operand.subst fun v => match ps.idxOf? v with | some i => ys[i]! | none => .of v))
      | none => .jmp j ys
    | .jp j ps jc b k => do
      let b ← b (env.erase j)
      if let .jmp j2 zs := b then
        if j2 != j then
          modify (·.push (j, j2))
          return (← k (env.insert j (ps.map (·.1), j2, zs)))
      return .jp j ps jc b (← k (env.erase j))
    | .let x t ct e k => return .let x t ct e (← k env)
    | .cases x alts d => do
      let alts' ← alts.mapM fun p => return (p.1, ← p.2 env)
      return .cases x alts' (← match d with | some a => some <$> a env | none => pure none)
    | .inc x n k => return .inc x n (← k env)
    | .dec x k => return .dec x (← k env)
    | .ret _ | .unreachable => return c) env c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] thread

end

def droppable : Expr → Bool
  | .lit _ | .var _ | .proj .. | .ctor .. | .mk _ | .field .. | .vmk .. | .vfield .. => true
  | .conv cv _ => cv.layKind == .box
  | .call .. | .prim .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .op .. | .reset .. | .reuse .. | .wide .. => false

def cancel (c : Code) : Code :=
  Code.walk (ρ := Option (Var × Nat)) (fun pend _ fc => match pend, fc with
    | some (x, n), .dec y k => if x == y then (if n == 1 then k none else k (some (x, n - 1))) else .inc x n (.dec y (k none))
    | some (x, n), fc => .inc x n (flush fc)
    | none, fc => flush fc) none c
where flush : Code.F (Option (Var × Nat) → Code) → Code
  | .let x t ct e k => .let x t ct e (k none)
  | .jp j ps jc b k => .jp j ps jc (b none) (k none)
  | .cases x alts d => .cases x (alts.map fun p => (p.1, p.2 none)) (d.map (· none))
  | .inc x n k => k (some (x, n))
  | .dec x k => .dec x (k none)
  | .jmp j xs => .jmp j xs
  | .ret x => .ret x
  | .unreachable => .unreachable

def dce (c : Code) : Code := (Code.dce (fun _ e => droppable e) (cancel c)).1

private def producers (c : Code) : Nat :=
  c.fold (fun n c => match c with
    | .let _ _ _ (.ctor ..) _ | .let _ _ _ (.vmk ..) _ | .let _ _ _ (.reuse ..) _ => n + 1
    | _ => catchall% n) 0

private structure Work where
  decl : Decl
  remaining : Nat
  producers : Nat
  log : Array String

private def specialize (datas : Ty.Datas) (adts : HashMap Ty.Key AdtInfo) (counted : Bool) (w : Work) : Work := Id.run do
  let d := w.decl
  if w.producers == 0 || !d.body.any (fun c => c matches .jp _ (_ :: _) ..) then return w
  let (tys, counts) := d.binderUses
  let cx : Ctx := {
    datas, adts, counted, counts, tys, writes := d.writes, jumps := Jumps.of counts d.body, firstVar := d.firstVar, allowance := w.remaining }
  let p := plan d cx w.log
  if p.splits.isEmpty then return { w with log := p.log }
  let some b := applyPlan p d.body | return { w with log := w.log.push s!"kjp\t{d.name}\tkept\tcannot retarget jumps" }
  let body := dce b
  return { decl := { d with body, writes := p.writes.current body }, remaining := p.remaining, producers := producers body, log := p.log }

def jpScoped (js : List JoinId) (c : Code) : Bool :=
  Code.walk (ρ := List JoinId) (fun js _ fc => match fc with
    | .jp j _ _ b k => !js.contains j && b (j :: js) && k (j :: js)
    | .jmp j _ => js.contains j
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k js
    | .cases _ alts d => alts.all (·.2 js) && (match d with | some a => a js | none => true)
    | .ret _ | .unreachable => true) js c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] jpScoped

end

def threadOk (d : Decl) : Bool := Imply.fresh ((Decl.binders d).map (·.1)) {} && jpScoped [] d.body

def threadDecl (d : Decl) : Decl × Array String :=
  if threadOk d then
    let (body, th) := (thread {} d.body).run #[]
    ({ d with body }, th.map fun (j, j2) => s!"kjp\t{d.name}\tjp {j}\tthread\tto jp {j2}")
  else (d, #[s!"kjp\t{d.name}\tthread\tkept\tbinders not distinct or a jump out of scope"])

def decl (datas : Ty.Datas) (d : Decl) (adts : HashMap Ty.Key AdtInfo := {}) (counted : Bool := false) : Decl × Array String :=
  let (d, log) := threadDecl d
  let cap := 4 * Code.nodeCount d.body + 1000
  let w := Fix.shrink (fun w : Work => w.remaining + w.producers) (specialize datas adts counted)
    { decl := d, remaining := cap, producers := producers d.body, log }
  (w.decl, w.log)

def program (counted : Bool) (p : Program) : Program × Array String :=
  let adts := p.adtMap
  p.mapDeclsLogged (decl p.datas · adts counted)

def jpWants (D : Ty.Datas) (uses : HashMap Var (List Fields.Use)) (rds : HashMap Var (List (Slot × Var × Place.TL))) (cased : HashSet Var) (p : Var) (t : Place.TL) : Option (List Fields.Want × List Nat) := do
  let .struct _ r := t.lay | none
  let fs := r.fields
  unless (uses.getD p []).all (· matches .proj _ | .cased) && !cased.contains p do none
  let rd := rds.getD p []
  let ws ← fs.zipIdx.mapM fun ((_, ft), i) => do
    let reads := rd.filter (Place.sameCell ·.1 (.obj i))
    let live : List Fields.Use := (reads.flatMap fun (_, y, _) => uses.getD y []).filter fun
      | .natSmall x => uses.contains x
      | _ => true
    let release := if ft.holds then live matches [.dec] else live.isEmpty
    let mut key := D.valueField? {} t.lay t.key r.cidx i
    for (_, _, u) in reads do
      key := some (← match key with
        | some k => k.mergeEvidence? u.key
        | none => some u.key)
    let k ← key
    let read := match reads.head? with
      | some (_, _, u) => (u.relay ft).withKey k
      | none => Place.TL.stated k ft
    return ({ slot := .obj i, read, struct := true, keep := !release } : Fields.Want)
  let gone := (ws.zipIdx.filter (!·.1.keep)).map (·.2)
  if gone.isEmpty then none
  return (ws.filter (·.keep) ++ ws.filter (!·.keep), gone)

private structure FieldPlan where
  jps : HashMap JoinId (List (Nat × List Fields.Want)) := {}
  lines : Array String := #[]
  body : Code
  failed : Bool := false
  writes : Decl.Writes
  index : Fields.Index

def jpFields (p : Program) : Program × Array String :=
  let datas := p.datas
  p.mapDeclsLogged fun d =>
    if !d.body.any (fun
      | .jp _ ps .. => ps.any (fun (_, t) => t.lay matches .struct ..)
      | _ => catchall% false) then (d, #[]) else
    let initial := Fields.Index.of d.body
    let step (s : FieldPlan) : FieldPlan := Id.run do
      let ix := s.index
      let rds := ix.readsRev.map fun _ rs => rs.reverse
      let mut jps := s.jps
      let mut lines := s.lines
      let mut more := false
      for (j, i, q, t) in ix.jps do
        if s.jps.contains j then continue
        let some (ws, gone) := jpWants datas ix.uses rds ix.cased q t | continue
        jps := jps.insert j (jps.getD j [] ++ [(i, ws)])
        lines := lines.push s!"jpfields\t{d.name}\tjp {j}\tparam {i} x_{q}\treleased by the jumps={",".intercalate (gone.map toString)} of {t.lay.show}"
        more := true
      if !more then return s
      let (b, st) := (Fields.rw { jps, counted := true, writes := d.writes } {} d.body).run { next := Decl.firstVar d }
      return { jps, lines, body := b, failed := st.failed, writes := st.writes, index := Fields.Index.of b (params := some d.params) }
    let plan := Fix.shrink (fun s => initial.jps.size - s.jps.size) step { body := d.body, writes := d.writes, index := initial }
    if plan.lines.isEmpty || plan.failed then (d, #[]) else ({ d with body := dce plan.body, writes := plan.writes }, plan.lines)

end Hpl.Kjp

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def kjpRun (counted : Bool) (p : Program) : LogM (Step × Unit) := return (.out (← logged (Kjp.program counted p)), ())

def kjp : Pass Unit Unit {} {} where
  name := "kjp"
  enabled c := !c.flags.off .kjp
  finish := .snapS
  run _ _ := kjpRun false

def kjpLate : Pass Unit Unit phC phC :=
  withJpContracts {
    name := "kjp-late"
    enabled c := !c.flags.off .kjp
    finish := .snapS
    run _ _ := kjpRun true }

def jpfields : Pass Unit Unit phC phC :=
  withJpContracts {
    name := "jpfields"
    enabled c := !c.flags.off .jpfields
    finish := .snapS
    run _ _ p := return (.out (← logged (Kjp.jpFields p)), ()) }

end Hpl.Pipeline.Passes
