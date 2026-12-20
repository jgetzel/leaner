module

import Std.Data.HashMap.AdditionalOperations
import Hpl.Front.WalkP
import Hpl.Front.DeclEq
import Hpl.Front.IRKey
public import Hpl.Pass.UniqueTypes
import Hpl.Front.CodeKit
import Hpl.Front.IR.Names
import Hpl.Front.IR.ImagePlan
import Hpl.Pass.Unique
import Hpl.Pass.Unique.Modes
open Gear

public section

namespace Hpl.Unique

open Std

private def runFactsWith (R : Rules) (p : Program) (data : Ty.Datas) (shaped : Thunk (HashSet Ty.Key)) (shares : Thunk Ty.Shares) (extOf : HashMap Lean.Name ExtFn) (rets : Retains) (d : Decl) : S :=
  let c : Ctx := { toBase := Base.ofDecl p d p.declMap extOf, userBorrow := [], retains := rets, tagged := taggedCtors d.body, data, shaped, shares, wantFacts := false }
  let init := d.formals.foldl (init := ({} : HashMap Var St)) fun m p =>
    let (x, t) := p.binder
    if !t.lay.holds then m else
    m.insert x (modeSt (p.mode.getD {}) (.sh { id := .param, node := 0, what := reason!"x_{x} is a parameter" }))
  ((goWith R 1 d.body).exec c { st := init }).2

def rewriteExcl (xs : VarSet) (c : Code) : Code := Code.rewriteLets (fun x e => match e with
  | .op (.excl .test) _ => if xs.contains x then some (.lit (.bool true)) else none
  | _ => catchall% none) c

def ownCopies (c : Code) : Code := Code.walkP (ρ := Bool) (γ := Code) (fun drop node fc => match fc with
  | .let y t ct (.prim f xs) (.dec x _, k) =>
    if isCopy f && xs.getLast?.map (·.var) == some x then
      .let y t false (match spineCopy? f with | some (_, r) => .prim (spineCopyName true r) xs.getLast?.toList | none => .op (.excl (.ensure false)) xs.getLast?.toList) (k true)
    else .let y t ct (.prim f xs) (k false)
  | .let x t ct e (_, k) => .let x t ct e (k false)
  | .jp j ps jc (_, b) (_, k) => .jp j ps jc (b false) (k false)
  | .cases x alts d => .cases x (alts.map fun ta => (ta.1, ta.2.2 false)) (d.map (·.2 false))
  | .inc x n (_, k) => .inc x n (k false)
  | .dec x (_, k) => if drop then k false else .dec x (k false)
  | .jmp .. | .ret _ | .unreachable => node) false c

private def weakenParam (m : Mode) : Option Mode :=
  if !m.unique && !m.spine.isEmpty then some { m with spine := [] }
  else if m.unique && (!m.fields.isEmpty || !m.spine.isEmpty) then some { m with fields := [], spine := [] }
  else none

private def weakenResult (m : Mode) (rets : Array St) : Mode :=
  if m.unique || rets.isEmpty then {} else
  let proven (p : List Nat) := rets.all fun r => (at? r p).any (· matches .uniq ..)
  let fields := m.fields.filter fun i => proven [i]
  let comps := (path m.comps).map fun (p, b) => b && proven p
  let next := { m with fields, comps, spine := [] }
  if next == m || !demands next then {} else next

def ensureFor (adts : List AdtInfo) (gd : Decl) (i : Nat) (y : Var) : Option Expr := do
  let p ← gd.formals[i]?
  let pt := p.tl
  let m ← p.mode
  guard (m.unique && pt.lay.isObj && !p.borrowed)
  let r := match m.spine.head? with
    | some r0 => pt.lay.spine adts r0
    | none => []
  return if r.isEmpty then .op (.excl (.ensure false)) [Operand.of y] else .prim (spineCopyName true r) [Operand.of y]

private abbrev Site := Lean.Name × Var × Nat

private def annotated (p : Program) (g : Lean.Name) (i : Nat) : Bool :=
  ((p.decl? g).bind fun d => d.formals[i]?.bind (·.mode)).any (·.unique)

private abbrev Sites := HashMap Site (Var × Place.TL)

private def availableSites (p : Program) (callees : HashMap Lean.Name (List Lean.Name)) : Sites := Id.run do
  let mut params : HashMap Lean.Name (List Nat) := {}
  for d in p.decls do
    let is := d.formals.zipIdx.filterMap fun (a, i) => if a.mode.any (·.unique) then some i else none
    if !is.isEmpty then params := params.insert d.name is
  let mut sites : Sites := {}
  for d in p.decls do
    unless (callees.getD d.name []).any params.contains do continue
    let tls := d.tlMap
    for c in d.body.nodes do
      if let .let x _ _ (.call g ys) _ := c then
        let some is := params[g]? | continue
        let ys := ys.toArray
        for i in is do
          let some y := ys[i]? | continue
          let some t := tls[y.var]? | continue
          sites := sites.insert (d.name, x, i) (y.var, t)
  return sites

private abbrev Copy := Var × Nat × Place.TL × Expr

private def ensureSites (d : Decl) (copies : List Copy) : Decl := Id.run do
  if copies.isEmpty then return d
  let first := d.firstVar
  let mut es : HashMap Var (List (Nat × Var × Place.TL × Expr)) := {}
  for (x, i, t, e) in copies, j in [:copies.length] do
    es := es.insert x ((i, first + j, t, e) :: es.getD x [])
  let body := Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => match e, es[x]? with
    | .call g ys, some ws =>
      let ys := ws.foldl (fun ys (i, y', _, _) => ys.modify i fun y => { y with var := y' }) ys.toArray
      ws.foldl (fun c (_, y', ty, ex) => .let y' ty false ex c) (.let x t ct (.call g ys.toList) k)
    | _, _ => catchall% (.let x t ct e k) }) () d.body
  return { d with body }

private structure Observations where
  seen : HashMap (Obs × Var) Seen
  failures : Array Failure
  weaker : Mode
  offers : Array (Var × Lean.Name × Nat)

private def assumedComponents (p : Decl.Param) : Option (List Bool) := p.mode.bind fun m =>
  if m.unique || !m.fields.isEmpty then
    let n := match p.tl.lay with
      | .struct _ { fields := fs, .. } => fs.length
      | _ => m.fields.foldl (fun a i => max a (i + 1)) 0
    let cs := (List.range n).map m.fields.contains
    if m.unique && !cs.any id then none else some cs
  else if m.comps.any id then some m.comps else none

private def finishDecl (d : Decl) (s : Observations) (d0 : Decl) : Decl :=
  let tys := d.tyMap
  let isObj (x : Var) := (tys[x]?).any (·.isObj)
  let uniqOf (k : Obs) : List Var := s.seen.fold (init := []) fun acc (k', x) v => if k' == k && v matches .uniq _ then x :: acc else acc
  let releases := s.seen.fold (init := ({} : Decl.Releases)) fun acc (k, x) v => match k, v with
    | .dec, .uniq spine => if isObj x then acc.addExclusive x spine else acc
    | _, _ => acc
  let targets : HashMap Var Var := s.seen.fold (init := {}) fun acc (k, y) v => match k, v with
    | .tgt x, .uniq _ => acc.insert x y
    | _, _ => acc
  let writes := if targets.isEmpty then d0.writes else
    d0.body.fold (fun acc c => match c with
      | .let x _ _ e _ => match targets[x]? with
        | some y => if (acc.at? x e).isSome then acc else acc.add x e y .inferred
        | none => acc
      | _ => acc) d0.writes
  { d0 with writes
            releases
            formals := (d0.formals.zip d.formals).map fun (orig, p) =>
              { orig with assumed := p.mode.isSome, acomps := assumedComponents p }
            resets := (uniqOf .res).mergeSort
            xrmode := { unique := d0.rmode.unique && d.rmode.unique, comps := if d.rmode.comps == d0.rmode.comps then d0.rmode.comps else [] }
            body := let ex : VarSet := (uniqOf .excl).foldl (·.insert ·) {}; if ex.isEmpty then d0.body else rewriteExcl ex d0.body }

structure BrokenPromise where
  caller : Lean.Name
  callee : Lean.Name
  index : Nat
  cause : Diag

def BrokenPromise.text (e : BrokenPromise) : String :=
  s!"leaner: internal error: {e.caller} passes parameter {e.index} of {e.callee} a value its specialisation key promises unique, but it is not: {e.cause.msg}"

structure FactsResult where
  prog : Program
  log : Array String := #[]
  offers : Array (Lean.Name × Var × Lean.Name × Nat) := #[]
  broken : Option BrokenPromise := none

private structure Signature where
  params : List (Option Mode × Bool)
  result : Mode
  once : Bool
  noAlloc : Bool
  retains : List Bool
  deriving BEq, Hashable

private def signature (rets : Retains) (d : Decl) : Signature :=
  ⟨d.formals.map fun p => (p.mode, p.borrowed), d.rmode, d.once, d.noAlloc, rets.getD d.name []⟩

local instance : BEq Place.TL := ⟨Place.TL.beq⟩

deriving instance BEq for Rules, Ty.Data, ExtParam, ExtKind, ExtFn

private structure FactKey where
  own : List (Option Mode) × Mode
  callees : List (Option Signature)
  copies : List Copy
  exts : List (Option ExtFn)
  deriving BEq, Hashable

local instance : BEq AdtInfo := ⟨AdtInfo.identical⟩

private structure FactContext where
  rules : Rules
  adts : List AdtInfo
  data : List Ty.Data
  deriving BEq

private structure FactSource where
  decl : Decl
  digest : UInt64

private instance : Hashable FactSource := ⟨(·.digest)⟩

private def sameExpr (a b : Expr) : Bool :=
  a == b && match a, b with
    | .conv x _, .conv y _ => x.layKind == y.layKind && Ty.sameStorage x.held y.held
    | _, _ => catchall% true

private instance : BEq FactSource where
  beq a b := a.digest == b.digest &&
    { a.decl with body := .unreachable } == { b.decl with body := .unreachable } &&
    Code.beqWith sameExpr Place.TL.beq a.decl.body b.decl.body

private abbrev Walks := HashMap FactKey Observations

structure FactsMemo where
  private mk ::
  private ctx : FactContext
  private rows : HashMap FactSource Walks

private structure Trial where
  source : FactSource
  calls : List Lean.Name
  prims : List Lean.Name
  prior : Walks
  current : Walks := {}

private def Trial.walk (t : Trial) (key : FactKey) (run : Unit → S) : Observations × Trial :=
  match t.current[key]? with
  | some s => (s, t)
  | none =>
    let s := match t.prior[key]? with
      | some s => s
      | none =>
        let r := run ()
        let weaker := if r.failures.any (· matches .result _) then weakenResult key.own.2 r.rets else {}
        { seen := r.seen, failures := r.failures, weaker, offers := r.offers }
    (s, { t with current := t.current.insert key s })

private structure Snapshot where
  prog : Program
  available : Sites
  copies : HashMap Lean.Name (List Copy) := {}
  log : Array String := #[]
  broken : Option BrokenPromise := none

private def modeHeight (m : Mode) : Nat :=
  m.unique.toNat + m.fields.length + m.comps.count true + (!m.spine.isEmpty).toNat

private def Snapshot.rank (s : Snapshot) : Nat :=
  s.prog.decls.foldl (init := s.available.size) fun n d =>
    d.formals.foldl (fun n p => n + modeHeight (p.mode.getD {})) (n + modeHeight d.rmode)

private structure Plan where
  params : HashSet (Lean.Name × Nat) := {}
  results : HashMap Lean.Name Mode := {}
  copies : HashMap Site (Place.TL × Expr) := {}
  log : Array String := #[]
  broken : Option BrokenPromise := none

private def planFailures (R : Rules) (p0 : Program) (s : Snapshot) (fails : List (Lean.Name × Failure × Mode)) : Plan := Id.run do
  let mut plan : Plan := { log := s.log, broken := s.broken }
  let mut possible : Array (Lean.Name × Site × Place.TL × Expr) := #[]
  for (caller, failure, weaker) in fails do
    match failure with
    | .result g =>
      if plan.results.contains g then continue
      plan := { plan with results := plan.results.insert g weaker }
      if (p0.decl? g).any (·.rmode.unique) then
        plan := { plan with log := plan.log.push s!"unique\t{g}\tresult\t-\tdropped\tits result is not unique on the emitted program" }
    | .argument g i x cause =>
      let some gd := s.prog.decl? g | continue
      if gd.keyed?.any (fun (_, us) => us.contains i) then
        if plan.broken.isNone then
          plan := { plan with broken := some { caller, callee := g, index := i, cause } }
        continue
      if plan.params.contains (g, i) then continue
      let repair := x.bind fun x => do
        let site := (caller, x, i)
        let (y, t) ← s.available[site]?
        return (g, site, t, ← ensureFor p0.adts gd i y)
      if let some copy := repair then
        possible := possible.push copy
        continue
      plan := { plan with params := plan.params.insert (g, i) }
      let mode := gd.formals[i]?.bind (·.mode)
      if mode.any (fun m => !m.fields.isEmpty || !m.spine.isEmpty) then
        plan := { plan with log := plan.log.push s!"unique\t{g}\tfields\t{i}\tdropped\tthe call in {caller} does not pass a cell with those fields unique on the emitted program" }
      if annotated p0 g i && (mode.bind weakenParam).isNone then
        plan := { plan with log := plan.log.push s!"unique\t{g}\tparam\t{i}\tdropped\tthe call in {caller} does not pass a unique value on the emitted program" }
  if R.ensures && !possible.isEmpty then
    let mut logged := HashSet.ofArray plan.log
    for (g, site, e) in possible do
      let (caller, _, i) := site
      if plan.params.contains (g, i) || plan.copies.contains site then continue
      let l := s!"unique\t{g}\tparam\t{i}\tensured\tthe call in {caller} copies a shared argument before the call"
      let (seen, next) := logged.containsThenInsert l
      logged := next
      plan := { plan with copies := plan.copies.insert site e, log := if seen then plan.log else plan.log.push l }
  return plan

private def addOwnedCopies (p : Program) (names : List Lean.Name) : Program :=
  p.addExts (names.map fun f => { (ExclOp.ensure false).ext with name := f })

private def Snapshot.program (s : Snapshot) : Program :=
  if s.copies.isEmpty then s.prog else
  let names := s.copies.fold (init := ({} : HashSet Lean.Name)) fun names _ cs =>
    cs.foldl (fun ns (_, _, _, e) => match e with
      | .prim f _ => ns.insert f
      | _ => catchall% ns) names
  addOwnedCopies s.prog (names.toList.mergeSort Lean.Name.quickLt)

private def Snapshot.apply (s : Snapshot) (plan : Plan) : Snapshot := Id.run do
  if plan.params.isEmpty && plan.results.isEmpty && plan.copies.isEmpty then return s
  let mut copies := s.copies
  let mut available := s.available
  for ((caller, x, i), t, e) in plan.copies do
    copies := copies.insert caller ((x, i, t, e) :: copies.getD caller [])
    available := available.erase (caller, x, i)
  let prog := if plan.params.isEmpty && plan.results.isEmpty then s.prog else s.prog.mapDecls fun d =>
    let formals := d.formals.zipIdx.map fun (p, i) =>
      if plan.params.contains (d.name, i) then { p with mode := p.mode.bind weakenParam } else p
    { d with formals, rmode := plan.results.getD d.name d.rmode }
  return { prog, copies, available, log := plan.log, broken := plan.broken }

private def factsLoopWith (R : Rules) (p0 : Program) (rets : Retains) (callees : HashMap Lean.Name (List Lean.Name)) (live : HashSet Lean.Name)
    (p : Program) (prims : List (List Lean.Name)) (memo : Option FactsMemo) (save : Bool) : FactsResult × Option FactsMemo :=
  let data := p.datas
  let shaped : Thunk (HashSet Ty.Key) := Ty.leanShaped p.adtMap
  let shares : Thunk Ty.Shares := Ty.Shares.of p.adts
  let ctx : FactContext := ⟨R, p.adts, p.keyData⟩
  let prior := match memo with
    | some m => if save && m.ctx == ctx then m.rows else {}
    | none => {}
  let trials := (p0.decls.zip prims).map fun (d, fs) =>
    let source : FactSource := ⟨d, if save then hash d else 0⟩
    let calls := if p.declMap.contains d.name then callees.getD d.name [] else callsOf d.body
    ({ source, calls, prims := fs, prior := prior.getD source {} } : Trial)
  let rec loop (s : Snapshot) (trials : List Trial) : FactsResult × Option FactsMemo :=
    let p := s.program
    let (ds, extOf) := Ctx.index p
    let sigs := ds.map fun _ d => signature rets d
    let (rows, trials) := (p.decls.zip trials).foldl (init := (#[], #[])) fun (rows, next) (d, t) =>
      if !live.contains d.name then (rows.push none, next.push t) else
      let copies := (s.copies.getD d.name []).mergeSort fun (x, i, _) (y, j, _) => x < y || x == y && i ≤ j
      let reads := t.calls.map (sigs[·]?)
      let extra := copies.filterMap fun (_, _, _, e) => match e with
        | .prim f _ => some f
        | _ => catchall% none
      let key : FactKey := { own := (d.formals.map (·.mode), d.rmode), copies, callees := reads,
                             exts := (extra ++ t.prims).map (extOf[·]?) }
      let d := ensureSites d copies
      let (st, t) := t.walk key fun _ => runFactsWith R p data shaped shares extOf rets d
      (rows.push (some (d, st)), next.push t)
    let rows := rows.toList
    let fails := rows.flatMap fun
      | some (d, st) => st.failures.toList.map (d.name, ·, st.weaker)
      | none => []
    let plan := planFailures R p0 s (fails.mergeSort fun a b => !Lean.Name.quickLt b.1 a.1)
    let next := s.apply plan
    if _h : next.rank < s.rank then loop next trials.toList else
    let decls := (rows.zip p0.decls).map fun
      | (some (d, st), d0) => finishDecl d st { d0 with body := d.body }
      | (none, d0) => d0
    let offers := rows.foldl (init := #[]) fun acc row => match row with
      | some (d, st) => st.offers.foldl (fun acc (x, g, i) => acc.push (d.name, x, g, i)) acc
      | none => acc
    let out := if save then some (FactsMemo.mk ctx (trials.foldl (fun m t => m.insert t.source t.current) {})) else none
    ({ prog := p.withDecls decls, log := plan.log, offers, broken := plan.broken }, out)
  termination_by s.rank
  loop { prog := p, available := availableSites p0 callees } trials

private def prepareFacts (p0 : Program) : Program × List (List Lean.Name) :=
  let p0 := p0.mapDecls fun d =>
    let body := ownCopies d.body
    let guarded := d.writes.keep fun _ w => w.authority != .inferred
    { d with body, writes := guarded.current body }
  let prims := p0.decls.map fun d => d.body.collect fun
    | .let _ _ _ (.prim f _) _ => [f]
    | _ => []
  let owned := (prims.flatten.filter fun f => (spineCopy? f).any (·.1)).eraseDups
  (addOwnedCopies p0 owned, prims)

def factsInput (p0 : Program) : Program := (prepareFacts p0).1

def projNeeds (p : Program) : HashMap (Lean.Name × Var) (List Nat) × HashMap Lean.Name (List Nat) := Id.run do
  let ds := p.declMap
  let mut back : Graph (Lean.Name × Var) := {}
  let mut roots : HashMap Nat (List (Lean.Name × Var)) := {}
  let mut rneed : HashMap Lean.Name (List Nat) := {}
  for d in p.decls do
    for (q, y) in RC.jumpPairs {} d.body do
      let k := (d.name, q)
      back := back.insert k ((d.name, y) :: back.getD k [])
    let mut results : HashMap Var Lean.Name := {}
    for c in d.body.nodes do
      match c with
      | .let _ _ _ (.proj (.obj i) y) _ =>
        roots := roots.insert i ((d.name, y.var) :: roots.getD i [])
        if let some g := results[y.var]? then
          unless (rneed.getD g []).contains i do rneed := rneed.insert g (i :: rneed.getD g [])
      | .let _ _ _ (.conv cv y) _ =>
        let some g := results[y.var]? | continue
        let .struct _ r := cv.dst | continue
        unless cv.layKind == .unbox && r.lean != .array do continue
        for f in (ImagePlan.Policy.native {}).members cv.slot r do
          let some (i, _) := f.indices? .unbox | continue
          if (f.step.ty matches .arr _) && f.step.leg == .keep then
            unless (rneed.getD g []).contains i do rneed := rneed.insert g (i :: rneed.getD g [])
      | .let x _ _ (.call g ys) _ =>
        results := results.insert x g
        if let some gd := ds[g]? then
          for (q, t) in gd.params, y in ys do
            if t.lay.isObj then
              let k := (g, q)
              back := back.insert k ((d.name, y.var) :: back.getD k [])
      | _ => catchall% pure ()
  let mut need : HashMap (Lean.Name × Var) (List Nat) := {}
  for i in roots.keys.mergeSort (· ≥ ·) do
    for k in Graph.reach back (roots.getD i []) do
      need := need.insert k (i :: need.getD k [])
  return (need, rneed)

def liveDecls (p : Program) (root : Lean.Name → Bool) (callees : HashMap Lean.Name (List Lean.Name)) :
    HashSet Lean.Name :=
  let cbs := p.callbacks.map (·.fn)
  Graph.reach callees ((p.decls.filter fun d => d.entry || d.noAlloc || root d.name || cbs.contains d.name ||
    (d.madeAs .hpl).any cbs.contains).map (·.name))

def factsMemo (R : Rules) (p0 : Program) (inferable entryInferable exported root : Lean.Name → Bool)
    (save := true) : StateM (Option FactsMemo) FactsResult := fun memo =>
  let (p0, prims) := prepareFacts p0
  let (need, rneed) := projNeeds p0
  let projs (d : Decl) (x : Var) : List Nat := need.getD (d.name, x) []
  let ms := (analyzeModes p0 .uses).1
  let tps := targetsOf ms
  let wf := writtenOf p0 ms
  let mc : ModeCx := { adts := p0.adts, keys := p0.datas, components := p0.paramComponents, inferable, entryInferable, exported, projs, rneed, tps, xfs := exclFieldsOf ms,
                       wfs := fun f x => wf.getD (f, x) [] }
  let p := p0.mapDecls (initDecl mc)
  let (rets, callees) := retainsAndCalls p
  factsLoopWith R p0 rets callees (liveDecls p0 root callees) p prims memo save

def factsWith (R : Rules) (p0 : Program) (inferable : Lean.Name → Bool := fun _ => false) (entryInferable : Lean.Name → Bool := fun _ => false)
    (exported : Lean.Name → Bool := fun _ => false) (outside : Lean.Name → Bool := fun _ => true) : FactsResult :=
  (factsMemo R p0 inferable entryInferable exported (fun n => !inferable n || outside n) false).run' none

abbrev facts := @factsWith {}

end Hpl.Unique
