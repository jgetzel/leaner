module

import Hpl.Front.CodeKit
import Gear.Fix
import Gear.Graph
public import Hpl.Pass.Fuse.Foldr
public import Hpl.Pass.PassM
public import Hpl.Front.Import.RtEntry
import Hpl.Front.Fresh
import Hpl.Front.Rep
import Hpl.Front.PrimSym
import Hpl.Pass.Alias
import Hpl.Pass.Facts
import Hpl.Pass.Inline
import Hpl.Pass.Sink
public import Hpl.Pass.Fuse.Rep
public import Hpl.Spec.Place
import Hpl.Pass.Fuse.Clean
import Hpl.Pass.Fuse.Emit
import Hpl.Pass.Fuse.List
import Hpl.Pass.Fuse.Str
import Hpl.Pass.Place
import Gear.Dedup
import Hpl.Front.IRKey
import Hpl.Spec.Fuse
open Gear

public section

namespace Hpl.Fuse

open Std (HashMap HashSet)
structure PSt where
  decls : HashMap Lean.Name Decl
  exts : HashMap Lean.Name ExtFn := {}
  order : Array Lean.Name
  modes : Bool
  log : Array Event := #[]
  nextF : Nat := 0
  cnt : Bool := false
  rng : Bool := false
  sized : Array Lean.Name := #[]
  zip : Bool := false
  used : HashSet Lean.Name := {}
  zips : HashMap Lean.Name Lean.Name := {}
  rep : Bool := false
  slice : Bool := false
  views : HashMap (Lean.Name × Nat) Lean.Name := {}
  native : Bool := true
  reads : List (Lean.Name × Lean.Name) := []
  types : Place.Types := { data := [] }
  datas : Thunk Ty.Datas := Thunk.mk fun _ => {}

def defaultExpansionDepth : Nat := 8

def strStep (tp : HashSet Lean.Name) (s : PSt) (n : Lean.Name) : PSt :=
  match s.decls[n]? with
  | none => s
  | some d =>
    let r := strDecl d
    if r.2.isEmpty then s
    else { s with log := s.log ++ r.2, decls := s.decls.insert n (tidy tp r.1) }

def sliceStep (tp : HashSet Lean.Name) (s : PSt) (n : Lean.Name) : PSt :=
  match s.decls[n]? with
  | none => s
  | some d =>
    let plan : WindowCopies := { modes := s.modes, used := s.used, names := s.views }
    let (r, out) := sliceWith tp s.decls d (some plan)
    if !r.2.1 then { s with log := s.log ++ r.2.2 }
    else
      let out := out.getD plan
      let s := { s with
        slice := true, log := s.log ++ r.2.2, decls := s.decls.insert n (tidy tp r.1)
        used := out.used, views := out.names }
      out.made.foldl (fun s w =>
        { s with decls := s.decls.insert w.name (tidy tp w), order := s.order.push w.name }) s

private structure Reads where
  cands : HashMap Lean.Name Decl
  to : HashMap Lean.Name Lean.Name
  gone : Thunk (HashSet Lean.Name)

private def PSt.readPlan (s : PSt) : Reads :=
  let cands : HashMap Lean.Name Decl := s.reads.foldl (fun m (_, w) => match s.decls[w]? with
    | some wd => m.insert w wd
    | none => m) {}
  let to := HashMap.ofList s.reads
  let gone := Thunk.mk fun _ => cands.fold (fun s w wd => wd.body.callees.foldl (·.insert ·) (s.insert w)) ({} : HashSet Lean.Name)
  ⟨cands, to, gone⟩

private def Reads.target? (reads : Reads) (p : Lean.Name) (xs : List Operand) : Option Lean.Name := do
  let w ← reads.to[p]?
  guard ((← reads.cands[w]?).formals.length == xs.length)
  return w

private def Reads.toCalls (reads : Reads) (c : Code) : Code × Bool := Code.para (fun c fc => match fc with
  | .let x t ct e (k, b) => match e with
    | .prim p xs => match reads.target? p xs with
      | some w => (.let x t ct (.call w xs) k, true)
      | none => (.let x t ct e k, b)
    | _ => (.let x t ct e k, b)
  | .jp j ps jc (b, x) (k, y) => (.jp j ps jc b k, x || y)
  | .cases x alts' dflt' =>
    (.cases x (alts'.map fun (t, (a, _)) => (t, a)) (dflt'.map (·.1)), alts'.any (·.2.2) || dflt'.any (·.2))
  | .inc x n (k, b) => (.inc x n k, b)
  | .dec x (k, b) => (.dec x k, b)
  | .jmp .. | .ret _ | .unreachable => (c, false)) c

private def canonicalAliases (d : Decl) : Decl :=
  let pinned := Thunk.mk fun _ => HashSet.ofList ((Check.tabs d).map (·.2) ++ d.borrowed ++ d.lent)
  d.collapseAliases fun x t y src =>
    !pinned.get.contains x && !pinned.get.contains y && t.semantic.beq src.semantic

private structure Caller where
  decl : Decl
  binders : HashMap Var Place.TL
  nextV : Var

private def callerOf (d : Decl) : Caller :=
  let (tys, last) := d.foldBinders (fun (m, n) x t => (m.insert x t, max n x)) (({} : HashMap Var Place.TL), d.tabMax)
  ⟨d, tys, last + 1⟩

private def expandReads (s : PSt) (reads : Reads) (caller : Caller) : Option Decl := Id.run do
  if reads.cands.isEmpty then return none
  let d := caller.decl
  let (body, any) := reads.toCalls d.body
  unless any do return none
  let (body, st) := (Inline.inl s.types d.name reads.cands (fun _ => none) {} (fun _ => none) (fun _ => false) false 1 caller.binders body).run
    { next := caller.nextV, nextJ := d.firstJoin }
  return some (canonicalAliases { d with body, shapes := d.shapes ++ st.shapes.toList })

@[inline] private def callCount (keep : Lean.Name → Bool) (c : Code) : Nat :=
  c.fold (fun n c => match c with
    | .let _ _ _ (.call g _) _ => if keep g then n + 1 else n
    | _ => n) 0

private def sinkable : Expr → Bool
  | .lit _ => true
  | .prim g _ => [`Nat, `Int, `UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `Float, `Float32, `Bool].contains g.getRoot
  | _ => catchall% false

def sinkLets (tp : HashSet Lean.Name) (d : Decl) : Decl :=
  let step x ty ct e k := if sinkable e && totalExpr tp e then Sink.floatOne .enter [] x ty ct e k else pure (.let x ty ct e k)
  { d with body := (Sink.walk step d.body).run' (Decl.firstVar d) }

private def callerRun (reads : Reads) (tp total : HashSet Lean.Name) (l2 : Bool) (s : PSt) (d0 : Decl) (n : Lean.Name) : Decl × (Code × FSt) × List Event :=
    let caller := callerOf d0
    let callerJps := Thunk.mk fun _ => HashMap.ofList d0.body.joins
    let run (input : Caller) : Code × FSt :=
      let d := input.decl
      let body := clean tp (inlineJps (unalias (norm s.types tp s.decls {} {} {} d.body)))
      let (defs, uses) := body.defUses .defaultFirst
      (rw d.name defs uses {} body).run
        { decls := s.decls, exts := s.exts, nextF := s.nextF, nextV := input.nextV, total, tp, binders := input.binders, lb := l2, native := s.native,
          used := s.used, types := s.types, callerTys := caller.binders, callerJps }
    match expandReads s reads caller with
      | some d' =>
        let gone := reads.gone.get
        let r' := run (callerOf d')
        if callCount gone.contains (Code.dropLets (fun x _ => r'.2.drop.contains x) r'.1) > callCount gone.contains d0.body then
          let ws := r'.2.log.toList.filterMap fun
            | .site a => if gone.contains a.producer || a.consumer.any gone.contains then some (Event.read n a.producer a.consumer a.outcome) else none
            | _ => none
          (d0, run caller, if ws.isEmpty then [.noRead n] else ws)
        else (d', r', [])
      | none => (d0, run caller, [])

private abbrev Param := Lean.Name × Var

private abbrev Parameters := List (Var × Place.TL)

private structure CaptureFlow where
  sources : HashSet Var := {}
  inputs : Array (Lean.Name × Parameters × List Operand) := #[]

private def CaptureFlow.bind (s : CaptureFlow) (ps : Parameters) : CaptureFlow :=
  { s with sources := ps.foldl (fun m (x, t) => if t.key.anyHead then m.insert x else m) s.sources }

private def forwarded? (D : Thunk Ty.Datas) (keys : HashMap Var Ty.Lean) (key : Ty.Lean) (e : Expr) :
    Option Operand := do
  guard key.anyHead
  match e with
  | .var a => return a
  | .proj s a =>
    guard (keys[a.var]? == some key)
    let .app head us args := key | none
    let owner := Ty.Lean.app head us ((List.range args.length).map Ty.Lean.var)
    guard (D.get.keyAt owner none s == some owner)
    return a
  | _ => catchall% none

private def captureFlow (D : Thunk Ty.Datas) (params : HashMap Lean.Name Parameters) (d : Decl)
    (keys : HashMap Var Ty.Lean) : CaptureFlow :=
  Code.walk (ρ := HashMap JoinId Parameters) (γ := CaptureFlow → CaptureFlow) (fun js _ fc s =>
    match fc with
    | .let _ _ _ (.call g args) k =>
      match params[g]? with
      | some ps => k js { s with inputs := s.inputs.push (g, ps, args) }
      | none => k js s
    | .let x t false e k =>
      match forwarded? D keys t.key e with
      | some a => k js { sources := s.sources.insert x, inputs := s.inputs.push (d.name, [(x,t)], [a]) }
      | none => k js s
    | .jp j ps _ b k =>
      let js := js.insert j ps
      k js (b js (s.bind ps))
    | .jmp j args =>
      match js[j]? with
      | some ps => { s with inputs := s.inputs.push (d.name, ps, args) }
      | none => s
    | .cases _ alts other =>
      let s := alts.foldl (fun s a => a.2 js s) s
      match other with | some k => k js s | none => s
    | .let _ _ true _ k | .inc _ _ k | .dec _ k => k js s
    | .ret _ | .unreachable => s)
    {} d.body (({} : CaptureFlow).bind (params.getD d.name []))

def captureKeys (caller : Decl) (workers : Array Decl) (D : Thunk Ty.Datas := Thunk.mk fun _ => {}) : Array Decl := Id.run do
  unless workers.any (·.params.any fun p => p.2.key.anyHead) do return workers
  let params := workers.foldl (init := ({} : HashMap Lean.Name Parameters)) fun m d => m.insert d.name d.params
  let mut edges : Array (Param × Param × Ty.Lean) := #[]
  let mut facts : HashMap Param (Option Ty.Lean) := {}
  let add (m : HashMap Param (Option Ty.Lean)) (p : Param) (key : Ty.Lean) (actual : Option Ty.Lean) :=
    let a := actual.filter fun k => k.explicit && !k.hasVar && key.mergeEvidence? k == some k
    match m[p]? with
    | none => m.insert p a
    | some b => if a == b then m else m.insert p none
  for d in workers.push caller do
    if d.body.paps.any (params.contains ·.1) then return workers
    let keys := d.keyMap
    let flow := captureFlow D params d keys
    for (g, ps, args) in flow.inputs do
      for (x, t) in ps, a in args do
        unless t.key.anyHead do continue
        if a.cast.isSome then
          facts := add facts (g, x) t.key none
        else if flow.sources.contains a.var then
          edges := edges.push ((d.name, a.var), (g, x), t.key)
        else
          facts := add facts (g, x) t.key keys[a.var]?
  let step (m : HashMap Param (Option Ty.Lean)) (i : Nat) :=
    let (p, q, key) := edges[i]!
    match m[p]? with
    | none => (m, [])
    | some k =>
      let m' := add m q key k
      (m', if m'[q]? == m[q]? then [] else [q])
  let .converged solved := Fix.worklist edges.size (fun i => [edges[i]!.1]) step 3 facts | return workers
  return workers.map fun d => Id.run do
    let formals := d.formals.map fun p => { p with tl := p.tl.withKey (solved[(d.name, p.x)]?.join.getD p.tl.key) }
    return { d with formals }

private abbrev Callers := HashMap Lean.Name (HashSet Lean.Name)

private def updateCallers (reads : Reads) (add : Bool) (m : Callers) (d : Decl) : Callers :=
  let link (m : Callers) (g : Lean.Name) :=
    m.alter g fun xs =>
      if add then some ((xs.getD {}).insert d.name)
      else xs.map (·.erase d.name)
  d.body.fold (fun m c => match c with
    | .let _ _ _ (.call g _) _ | .let _ _ _ (.pap g ..) _ => link m g
    | .let _ _ _ (.lit (.static v)) _ => v.clos.foldl (fun m p => link m p.1) m
    | .let _ _ _ (.prim p xs) _ =>
      if (reads.target? p xs).isSome then reads.cands.fold (fun m g _ => link m g) m else m
    | _ => catchall% m) m

private def affected (callers : Callers) (roots : List Lean.Name) : HashSet Lean.Name := Id.run do
  let mut seen : HashSet Lean.Name := {}
  let mut todo := roots
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    todo := (callers.getD n {}).toList ++ todo
  return seen

private def refreshTotals (tp : HashSet Lean.Name) (div : Decl → Bool) (decls : HashMap Lean.Name Decl)
    (total dirty : HashSet Lean.Name) : HashSet Lean.Name :=
  let graph := dirty.fold (init := ({} : Graph Lean.Name)) fun g n =>
    match decls[n]?.bind (totalCalls? tp div) with
    | none => g
    | some deps => g.insert n (deps.filter fun k => dirty.contains k || !total.contains k)
  let closed := Graph.greatestClosed graph
  dirty.fold (fun t n => if closed.contains n then t.insert n else t.erase n) total

private structure Batch where
  state : PSt
  depth : HashMap Lean.Name Nat := {}
  updates : Array Decl := #[]

private def callerStep (reads : Reads) (tp total : HashSet Lean.Name) (l2 : Bool) (limit : Nat)
    (b : Batch) (n : Lean.Name) : Batch := Id.run do
  let s := b.state
  let some d0 := s.decls[n]? | return b
  let (d, (body, st), why) := callerRun reads tp total l2 s d0 n
  if st.drop.isEmpty && st.added.isEmpty then
    return { b with state := { s with log := s.log ++ st.log ++ why.toArray } }
  let caller := tidy tp { d with body := Code.dropLets (fun x _ => st.drop.contains x) body }
  let depth := b.depth.getD n limit
  let shrinks := callCount (fun _ => true) caller.body < callCount (fun _ => true) d0.body
  if depth == 0 && (!shrinks || !st.added.isEmpty) then
    return { b with state := { s with log := s.log.push .fuelOut } }
  let workers := st.added.map fun fd => tidy tp (sinkLets tp { fd with body := cancelCode {} (unalias fd.body) })
  let workers := captureKeys caller workers s.datas
  let depths := if shrinks then b.depth else b.depth.insert n (depth - 1)
  let depths := workers.foldl (fun m fd => m.insert fd.name (depth - 1)) depths
  let state := { s with
    log := s.log ++ st.log ++ why.toArray, order := workers.foldl (fun ns w => ns.push w.name) s.order,
    cnt := s.cnt || st.cnt, rng := s.rng || st.rng, sized := s.sized ++ st.sized,
    nextF := st.nextF, used := st.used, rep := s.rep || st.rep }
  return { state, depth := depths, updates := b.updates.push caller ++ workers }

private def fuseCallers (tp : HashSet Lean.Name) (div : Decl → Bool) (l2 : Bool) (limit : Nat) (s : PSt) : PSt := Id.run do
  let mut s := s
  let mut total := totals tp s.decls div
  let mut reads := s.readPlan
  let mut callers := s.decls.fold (fun m _ d => updateCallers reads true m d) {}
  let mut todo := s.order
  let mut depth := {}
  while !todo.isEmpty do
    let batch := (todo.qsort Lean.Name.quickLt).foldl (callerStep reads tp total l2 limit) { state := s, depth }
    s := batch.state
    if batch.updates.isEmpty then break
    depth := batch.depth
    let mut decls := s.decls
    for d in batch.updates do
      if let some old := decls[d.name]? then
        callers := updateCallers reads false callers old
      decls := decls.insert d.name d
      callers := updateCallers reads true callers d
    s := { s with decls }
    reads := s.readPlan
    let dirty := affected callers (batch.updates.toList.map (·.name))
    total := refreshTotals tp div decls total dirty
    todo := dirty.toArray
  return s

def sizeStep (tp : HashSet Lean.Name) (s : PSt) (n : Lean.Name) : PSt :=
  match (s.decls[n]?).bind (fun d => (hoistSizes (Fresh.pick s.used (Made.loop.name n)) d).map fun (w, l) => (w, { l with made := (n, .loop) :: d.made })) with
  | none => s
  | some (w, l) => { s with decls := (s.decls.insert w.name (tidy tp w)).insert l.name (tidy tp l), order := s.order.push l.name, used := s.used.insert l.name }

def zipStep (tp : HashSet Lean.Name) (s : PSt) (n : Lean.Name) : PSt :=
  match s.decls[n]? with
  | none => s
  | some d =>
    if !d.body.any (fun c => match c with
      | .let _ _ _ e _ => (isEmpty e).isSome
      | _ => false) then s else
    let (defs, uses) := d.body.defUses .defaultFirst
    let r := (zipCalls s.decls defs uses d.body).run { used := s.used, zips := s.zips }
    if !r.2.hit then s
    else
      r.2.made.foldl (fun (s : PSt) (g, z) =>
          { s with decls := s.decls.insert z.name z, order := s.order.push z.name,
                   log := s.log.push (.zip n g z.name) })
        { s with zip := true, decls := s.decls.insert n (tidy tp { d with body := r.1 }), used := r.2.used, zips := r.2.zips }

def phases (tp : HashSet Lean.Name) (div : Decl → Bool) (lb strArr slice : Bool) (depth : Nat) (s : PSt) : PSt :=
  let s := (if strArr then s.order else #[]).foldl (strStep tp) s
  let s := (if slice then s.order else #[]).foldl (sliceStep tp) s
  let s := (if lb then [false, true] else [false]).foldl (fun s l2 => fuseCallers tp div l2 depth s) s
  let s := s.sized.foldl (sizeStep tp) s
  s.order.foldl (zipStep tp) s

private def newExts (exts : List ExtFn) (s : PSt) : List ExtFn :=
  let ops : List PrimOp := (if s.rep then [.num .nat .decEq, .num .nat .sub, .num .nat .add] else []) ++ (if s.cnt then [.num .usize .add, .conv .usize .nat] else []) ++
    (if s.rng then [.num .nat .decLt, .num .nat .add] else []) ++ (if s.zip then [.arr .arr .set!, .arr .arr .set, .arr .arr .shrink] else []) ++
    if s.slice then [.num .nat .decLt, .num .usize .add, .arr .floats .size, .num .nat .sub, .num .nat .add, .conv .nat .usize, .arr .arr .size] else []
  let want := Prim.namesOf ops
  exts.filter fun e => want.contains e.name

def program (modes : Bool) (p : Program) (exts : List ExtFn := []) (div : Decl → Bool := fun _ => true) (total : Lean.Name → Bool := fun _ => false) (lb : Bool := true) (strArr : Bool := true) (slice : Bool := true) (native : Bool := true) (reads : List (Lean.Name × Lean.Name) := []) (noinline : Lean.Name → Bool := fun _ => false) (expansionDepth : Nat := defaultExpansionDepth) : Program × Array Event × Array Lean.Name :=
  let decls := p.declMap
  let reads := reads.filter fun (_, w) => decls[w]?.any (!Inline.isNoinline noinline ·)
  let s := phases (totalPrims (p.addExtDefaults exts).exts total) div lb strArr slice expansionDepth
    { decls, exts := p.extMap, order := p.decls.toArray.map (·.name), modes, used := Fresh.used p, native, reads, types := Place.Types.ofProgram p, datas := Thunk.mk fun _ => p.datas }
  let (ds, ren, clash) := contentNames (p.decls.foldl (·.insert ·.name) {}) (s.order.toList.filterMap (s.decls[·]?))
  let origin (n : Lean.Name) := (s.decls[n]?).map (·.origin) |>.getD n
  let log := s.log.toList.map fun e => e.rename (fun n => ren.getD n n) origin
  ({ (p.withDecls ds).addExtDefaults (newExts exts s) with
    callbacks := p.callbacks.map fun cb => { cb with fn := ren.getD cb.fn cb.fn },
    entry? := p.entry?.map fun n => ren.getD n n },
   (dedup log).toArray, clash.toArray)

end Hpl.Fuse

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure FuseP where
  index : PassCache.Facts.Index
  fexts : List ExtFn
  word : Nat
  gates : Gates
  reads : List (Name × Name)
  expansionDepth : Nat

def fuse : Pass Unit Unit {} {} where
  name := "fuse"
  Params := FuseP
  params c _ :=
    let reads := if c.flags.off .libcall then [] else
      (Prim.arrayCopies c.pre.lateCopies (updatesOnly := true)).toList.map fun (g, copy, _) => (g, copy)
    { index := c.facts.index, fexts := c.pre.fexts, word := c.flags.word,
      gates := gates [.fuse, .lb, .strarr, .slice, .native, .libcall, .unique] c, reads, expansionDepth := Fuse.defaultExpansionDepth }
  enabled c := !c.flags.off .fuse
  finish := .snapS
  run prm _ p := do
    let ix := prm.index
    let off := prm.gates.off
    let (p, frlog) := Fuse.Foldr.program prm.word prm.fexts ix.total (p.mapDecls Fuse.canonicalAliases)
    events (.fuse frlog)
    let ix := ix.forDecls p.decls
    let (q, flog, clash) := Fuse.program (!off .unique) p prm.fexts ix.declMayDiverge ix.total (lb := !off .lb) (strArr := !off .strarr && Rt.Row.strOfArray.decl?.any fun n => p.declMap.contains n)
      (slice := !off .slice) (native := !off .native) (reads := prm.reads) (noinline := ix.noinline) (expansionDepth := prm.expansionDepth)
    if let some n := clash[0]? then
      throw (.msg s!"leaner: two fused functions of different content hash to the same name: {n}")
    events (.fuse flog)
    return (.out q, ())

end Hpl.Pipeline.Passes
