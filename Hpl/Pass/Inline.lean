module

import Hpl.Front.CodeKit
import Gear.Graph
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
public import Hpl.Base.InlineLimit
import Hpl.Front.Par
import Hpl.Pass.PlaceSub
public import Hpl.Spec.Place
import Hpl.Spec.Fuse
import Hpl.Pass.Cold
import Hpl.Pass.Place
import Hpl.Pass.Known
open Gear

public section

namespace Hpl.Inline

open Std (HashMap HashSet)

def closureThreshold : Nat := 2 * threshold

def loopThreshold : Nat := 3 * threshold

def scalarStruct (d : Decl) : Bool := match d.ret.want with
  | some t@(.struct ..) => !t.holds
  | _ => false

def closureFns (p : Program) : HashSet Lean.Name :=
  p.decls.foldl (fun s d => d.body.closFns.foldl (·.insert ·) s) {}

def recursive (p : Program) (graph := p.callGraph) (names := p.decls.map (·.name)) : HashSet Lean.Name :=
  Graph.cycles graph names

structure St where
  next : Var
  nextJ : JoinId
  log : Array Event := #[]
  shapes : Array (Var × ShapeFact) := #[]
  writes : Decl.Writes := {}

abbrev M := StateM St

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }
instance : Supply .join St := { get := St.nextJ, set := fun s n => { s with nextJ := n } }

def sharedShapes (d : Decl) (ts : List Place.LTy) (args : List (Option Place.LTy)) : List (Var × ShapeFact) :=
  let blocked := (d.params.zip args).filterMap fun ((p, t), a) =>
    if a.any fun a => Place.LTy.beq a (t.ty.inst ts) && !(a matches .any | .never | .var ..) then none else some p
  d.shapes.filter fun e => !blocked.contains e.1

def copy (sh : List (Var × ShapeFact)) (ren : HashMap Var Operand) (jren : HashMap JoinId JoinId) (onRet : Operand → Code) (c : Code) (writes : Decl.Writes := {}) : M Code :=
  Code.walkM (ρ := HashMap Var Operand × HashMap JoinId JoinId) (fun (ren, jren) _ fc => match fc with
  | .let x t ct e k => do
    let x' ← fresh
    let rhs := Version.substExpr ren e
    if let some w := writes.at? x e then
      modify fun s => { s with writes := Version.substWrite ren x' rhs w s.writes }
    return .let x' t ct rhs (← k (ren.insert x (.of x'), jren))
  | .jp j ps jc b k => do
    let j' ← freshJ
    let ps' ← ps.mapM fun (p, t) => do return (p, ← fresh, t)
    let renB := ps'.foldl (fun m (p, p', _) => m.insert p (.of p')) ren
    return .jp j' (ps'.map fun (_, p', t) => (p', t)) (jc.mapVars fun y => (renB.getD y (.of y)).var) (← b (renB, jren.insert j j')) (← k (ren, jren.insert j j'))
  | .jmp j xs => return .jmp (jren.getD j j) (xs.map (Version.substOp ren))
  | .cases x alts d => do
    let x' := Version.substOp ren x
    modify fun s => { s with shapes := s.shapes ++ (sh.filter (·.1 == x.var)).map fun (_, e) => (x'.var, e) }
    let alts' ← alts.mapM fun p => return (p.1, ← p.2 (ren, jren))
    return .cases x' alts' (← match d with | some a => some <$> a (ren, jren) | none => pure none)
  | .ret x => return onRet (Version.substOp ren x)
  | .unreachable => return .unreachable
  | .inc x n k => return .inc (Version.substOp ren (.of x)).var n (← k (ren, jren))
  | .dec x k => return .dec (Version.substOp ren (.of x)).var (← k (ren, jren))) (ren, jren) c

def out (w : Option Place.LTy) (r : Operand) : Operand := { r with cast := w.or r.cast }

def splice (j : JoinId) (x : Var) (t : Place.TL) (k : Code) (c : Code) : Option Code := Code.walk (ρ := Unit) (γ := Option Code) (fun _ _ fc => match fc with
  | .let y ty ct e c => (c ()).map (.let y ty ct e ·)
  | .jmp j' [r] => if j' == j then some (.let x t false (.var r) k) else none
  | .jp .. | .cases .. | .ret .. | .unreachable .. | .inc .. | .dec .. | .jmp .. => none) () c

section
variable (j : JoinId) (x : Var) (t : Place.TL) (k : Code)

end

attribute [irreducible] splice

abbrev Sub := HashMap Lean.Name Decl → (Lean.Name → Option String) → HashMap Var Place.TL → Code → M Code

private def listInputs (c : Code) : HashSet Var :=
  let (defs, uses) := c.defUses .defaultFirst
  let add (s : HashSet Var) (v : Var) :=
    if uses.getD v 0 == 1 && defs[v]?.any (· matches .call ..) then s.insert v else s
  c.fold (fun s n => match n with
    | .let _ _ _ (.call _ xs) _ | .let _ _ _ (.prim _ xs) _ | .let _ _ _ (.ap _ xs) _ =>
      xs.foldl (fun s x => add s x.var) s
    | .cases x .. => add s x.var
    | _ => catchall% s) {}

def step (G : Place.Types) (caller : Lean.Name) (cands : HashMap Lean.Name Decl) (why : Lean.Name → Option String)
    (candsL : HashMap Lean.Name Decl) (whyL : Lean.Name → Option String) (up : Decl → Bool)
    (pending : Thunk (HashSet Var)) (sub : Option Sub) :
    HashMap Var Place.TL → Code → Code.F (Code × (HashMap Var Place.TL → M Code)) → M Code := fun tys node fc => match fc with
  | .let x t ct (.call g xs) (k, fk) => do
    let some d := cands[g]?.filter (·.params.length == xs.length)
      | if let some w := why g then modify fun s => { s with log := s.log.push (.kept caller g w) }
        return .let x t ct (.call g xs) (← fk (tys.insert x t))
    if ((t.key.spine?).any (·.1 == ``List) || (d.ret.key.spine?).any (·.1 == ``List)) && pending.get.contains x then
      modify fun s => { s with log := s.log.push (.kept caller g "its list result feeds a consumer before fusion") }
      return .let x t ct (.call g xs) (← fk (tys.insert x t))
    match sub with
    | none =>
      modify fun s => { s with log := s.log.push (.fuelOut caller) }
      return .let x t ct (.call g xs) (← fk (tys.insert x t))
    | some sub =>
    let some ks := d.keyArgs? tys xs t.key
      | return .let x t ct (.call g xs) (← fk (tys.insert x t))
    modify fun s => { s with log := s.log.push (.inlined caller g (Code.nodeCount d.body)) }
    let (candsI, whyI) := if up d then (candsL, whyL) else (cands, why)
    let ren : HashMap Var Operand := (d.formals.map (·.x)).zip xs |>.foldl (fun m (p, a) => m.insert p a) {}
    let w : Option Place.LTy := if ct then some t.ty else none
    let ts := G.targs false d.tvars (d.formals.map (·.tl.ty)) d.ret.ty (xs.map fun a => a.cast.or (tys[a.var]?.map (·.ty))) (if ct then .any else t.ty)
    let body := d.body.instTy ts
    let body := body.instKeys ks
    let sh := sharedShapes d ts (xs.map fun a => a.cast.or (tys[a.var]?.map (·.ty)))
    if let .ret r := k then
      if r.var == x then return ← sub candsI whyI tys (← copy sh ren {} (fun a => .ret (out (r.cast.or w) a)) body)
    let j ← freshJ
    let body ← sub candsI whyI tys (← copy sh ren {} (fun r => .jmp j [out w r]) body)
    let k ← fk (tys.insert x t)
    return (splice j x t k body).getD (.jp j [(x, t)] {} k body)
  | .let x t ct e (_, k) => return .let x t ct e (← k (tys.insert x t))
  | .jp j ps jc (_, b) (_, k) => return .jp j ps jc (← b (ps.foldl (fun m q => m.insert q.1 q.2) tys)) (← k tys)
  | .cases x alts d => do
    let alts' ← alts.mapM fun p => return (p.1, ← p.2.2 tys)
    return .cases x alts' (← match d with | some (_, a) => some <$> a tys | none => pure none)
  | .inc x n (_, k) => return .inc x n (← k tys)
  | .dec x (_, k) => return .dec x (← k tys)
  | .jmp .. | .ret _ | .unreachable => return node

def inl (G : Place.Types) (caller : Lean.Name) (cands : HashMap Lean.Name Decl) (why : Lean.Name → Option String)
    (candsL : HashMap Lean.Name Decl) (whyL : Lean.Name → Option String) (up : Decl → Bool) (beforeFuse : Bool) :
    Nat → HashMap Var Place.TL → Code → M Code
  | fuel, tys, c =>
    let pending := Thunk.mk fun _ => if beforeFuse then listInputs c else {}
    let sub : Option Sub := match fuel with
      | 0 => none
      | fuel + 1 => some fun cs ws => inl G caller cs ws candsL whyL up beforeFuse fuel
    Code.walkP (step G caller cands why candsL whyL up pending sub) tys c

def isNoinline (noinline : Lean.Name → Bool) (d : Decl) : Bool :=
  noinline d.name || d.made.any (noinline ·.1)

def blocked (noinline : Lean.Name → Bool) (rec_ : HashSet Lean.Name) (d : Decl) : Option String :=
  if isNoinline noinline d then some "@[noinline]"
  else if rec_.contains d.name then some "recursive"
  else if (Par.kind? d).isSome then some "parallel loop (the driver is at the call)"
  else if d.once then some "closed term computed once"
  else if d.cold then some "@[cold]"
  else if d.cinline then some "always_inline in C (a runtime operation's hot part)"
  else if d.ccold then some "noinline, cold in C (a runtime operation's cold part)"
  else if d.updatesErased then some "in-place update of an array with erased elements"
  else if !d.ranges.isEmpty then some "Range parameter"
  else none

def growLimit (loop : Bool := false) : Nat := 8 * (if loop then loopThreshold else threshold)

def expanded (base : HashMap Lean.Name Decl) (lim : Nat) : Nat → HashMap Lean.Name Nat → Lean.Name → Nat × HashMap Lean.Name Nat
  | 0, m, _ => (lim + 1, m)
  | fuel + 1, m, g =>
    match m[g]?, base[g]? with
    | some n, _ => (n, m)
    | none, none => (0, m)
    | none, some d =>
      let (n, m) := d.body.callees.foldl (init := (Code.nodeCount d.body, m)) fun (n, m) h =>
        if base.contains h then
          let (k, m) := expanded base lim fuel m h
          (if k ≤ lim then n + k else n, m)
        else (n, m)
      (n, m.insert g n)

def expandedAll (base : HashMap Lean.Name Decl) (lim : Nat) : HashMap Lean.Name Nat :=
  base.fold (fun m g _ => (expanded base lim (base.size + 1) m g).2) {}

def bigCallee (base : HashMap Lean.Name Decl) (ex : HashMap Lean.Name Nat) (g : Lean.Name) : Option (Lean.Name × Nat) :=
  match base[g]? with
  | none => none
  | some d => d.body.callees.foldl (init := none) fun best h =>
    if !base.contains h then best
    else match best with
      | some (_, k) => if ex.getD h 0 > k then some (h, ex.getD h 0) else best
      | none => some (h, ex.getD h 0)

def descend (base : HashMap Lean.Name Decl) (ex : HashMap Lean.Name Nat) (deficit : Nat) : Nat → Lean.Name → Lean.Name
  | 0, c => c
  | fuel + 1, c => match bigCallee base ex c with
    | some (c', k) => if k ≥ deficit then descend base ex deficit fuel c' else c
    | none => c

def fitBase (order : Array Lean.Name) (lim : Nat) : Nat → HashMap Lean.Name Decl → Array (Lean.Name × Lean.Name × Nat) →
    HashMap Lean.Name Decl × Array (Lean.Name × Lean.Name × Nat)
  | 0, base, cuts => (base, cuts)
  | fuel + 1, base, cuts =>
    let ex := expandedAll base lim
    match order.find? fun g => base.contains g && ex.getD g 0 > lim with
    | none => (base, cuts)
    | some g =>
      let n := ex.getD g 0
      let c := match bigCallee base ex g with
        | some (c, k) => if k ≥ n - lim then descend base ex (n - lim) base.size c else g
        | none => g
      fitBase order lim fuel (base.erase c) (cuts.push (c, g, n))

inductive Rejection where
  | blocked (reason : String)
  | size (nodes limit : Nat)

def Rejection.text : Rejection → String
  | .blocked reason => reason
  | .size n limit => s!"size={n}>{limit}"

structure Entry where
  decl : Decl
  ordinary : Option Rejection
  loop : Option Rejection

def assess (noinline : Lean.Name → Bool) (rec_ cf : HashSet Lean.Name) (d : Decl) : Entry :=
  match blocked noinline rec_ d with
  | some w => ⟨d, some (.blocked w), some (.blocked w)⟩
  | none =>
    let n := bodyCost d.body
    let check (limit : Nat) : Option Rejection := if n > limit then some (.size n limit) else none
    let limit := if cf.contains d.name then closureThreshold else threshold
    ⟨d, check limit, check (max limit loopThreshold)⟩

def Entry.rejection (e : Entry) (loop : Bool) : Option Rejection :=
  if loop then e.loop else e.ordinary

structure Analysis where
  recursive : HashSet Lean.Name
  order : Array Lean.Name
  entries : List Entry

def analyze (p : Program) (noinline : Lean.Name → Bool) (clo : Bool) (graph := p.callGraph) : Analysis :=
  let names := p.decls.map (·.name)
  let rec_ := recursive p graph names
  let cf := if clo then closureFns p else {}
  { recursive := rec_, order := names.toArray.qsort (·.cmp · == .lt), entries := p.decls.map (assess noinline rec_ cf) }

structure Fit where
  candidates : HashMap Lean.Name Decl
  cuts : Array (Lean.Name × Lean.Name × Nat)

def fitted (a : Analysis) (loop : Bool) : Fit :=
  let base : HashMap Lean.Name Decl := a.entries.foldl (fun m e =>
    if (e.rejection loop).isNone then m.insert e.decl.name e.decl else m) {}
  let (candidates, cuts) := fitBase a.order (growLimit loop) (base.size + 1) base #[]
  { candidates, cuts }

def candidates (p : Program) (noinline : Lean.Name → Bool) (clo : Bool := false) (loop : Bool := false) : HashMap Lean.Name Decl :=
  (fitted (analyze p noinline clo) loop).candidates

structure Plan where
  recursive : HashSet Lean.Name
  index : HashMap Lean.Name Entry
  cold : HashSet Lean.Name
  ordinary : Fit
  loops : Fit
  continuations : HashMap Lean.Name Decl
  continuationTargets : HashSet Lean.Name

def plan (p : Program) (noinline : Lean.Name → Bool) (clo : Bool := false)
    (lifted : Lean.Name → Bool := fun _ => false) : Plan :=
  let graph := p.callGraph
  let a := analyze p noinline clo graph
  let index : HashMap Lean.Name Entry := a.entries.foldl (fun m e => m.insertIfNew e.decl.name e) {}
  let ordinary := fitted a false
  let loops := fitted a true
  let continuationTargets : HashSet Lean.Name := p.decls.foldl (fun s d =>
    if lifted d.origin || scalarStruct d then s.insert d.name else s) {}
  let continuations := loops.candidates.fold (fun m n d =>
    if continuationTargets.contains n then m.insert n d else m) ordinary.candidates
  { recursive := a.recursive, index, cold := Cold.ofGraph p graph, ordinary, loops, continuations, continuationTargets }

def Plan.reason (a : Plan) (loop : Bool) (g : Lean.Name) : Option String :=
  (a.index[g]?.bind (·.rejection loop)).map Rejection.text

def Plan.appendGrowth (a : Plan) (log : Array Event) : Array Event := Id.run do
  let mut out := log
  for (loop, fit) in [(false, a.ordinary), (true, a.loops)] do
    for (c, g, n) in fit.cuts do
      out := out.push (.grown c g n (growLimit loop) loop)
  return out

def pick (cold : Bool) (m : HashMap Lean.Name Decl) : HashMap Lean.Name Decl := if cold then {} else m

def Plan.apply (a : Plan) (G : Place.Types) (beforeFuse : Bool) (d : Decl) : Decl × Array Event :=
  let loop := a.recursive.contains d.name && d.mapLoop
  let cont := a.recursive.contains d.name && !loop
  let c := a.cold.contains d.name
  let candsL := a.loops.candidates
  let cands := pick c (if loop then candsL else if cont then a.continuations else a.ordinary.candidates)
  let w (g : Lean.Name) : Option String :=
    if c then (if candsL.contains g then some "the caller is cold" else none)
    else a.reason (loop || cont && a.continuationTargets.contains g) g
  let (b, st) := (inl G d.name cands w candsL (a.reason true) (cont && scalarStruct ·) beforeFuse candsL.size
    (d.params.foldl (fun m q => m.insert q.1 q.2) {}) d.body).run { next := Decl.firstVar d, nextJ := d.firstJoin }
  let body := if st.log.any (· matches .inlined ..) then
    (Code.dce (fun _ e => Fuse.totalExpr {} e) (Known.simp b)).1
  else b
  ({ d with body, shapes := d.shapes ++ st.shapes.toList }, st.log)

def program (p : Program) (noinline : Lean.Name → Bool) (clo : Bool := false) (growth : Bool := true)
    (lifted : Lean.Name → Bool := fun _ => false) (beforeFuse : Bool := false) : Program × Array Event := Id.run do
  let a := plan p noinline clo lifted
  let (q, log) := p.mapDeclsLogged (a.apply (Place.Types.ofProgram p) beforeFuse)
  return (q, if growth then a.appendGrowth log else log)

def run (p : Program) (facts : PassCache.Facts.Index) (clo : Bool := false) (growth : Bool := true)
    (beforeFuse : Bool := false) : Program × Array Event :=
  let ix := facts.forDecls p.decls
  program p ix.noinline clo growth (fun n => (ix.find? n).any (·.lifted)) beforeFuse

end Hpl.Inline

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def inlineStage (w : InlineAt) (r : Program × Array Inline.Event) : LogM Step := do
  events (.inline w r.2)
  return .out r.1

def inline : Pass Unit Unit {} {} where
  name := "inline"
  Params := PassCache.Facts.Index × Bool
  params c _ := (c.facts.index, !c.flags.off .fuse)
  enabled c := !c.flags.off .inline
  finish := .snap
  run args _ p := do
    let (ix, beforeFuse) := args
    return (← inlineStage .main (Inline.run p ix (beforeFuse := beforeFuse)), ())

def inlineLate : Pass Bool Unit {} {} where
  name := "inline-late"
  Params := PassCache.Facts.Index × Bool
  params c _ := (c.facts.index, !c.flags.off .fuse)
  enabled c := !c.flags.off .inline
  finish := .snap
  run args lateInline p := do
    let (ix, beforeFuse) := args
    return (← inlineStage .late (if lateInline then Inline.run p ix (clo := true) (beforeFuse := beforeFuse) else (p, #[])), ())

def inlineLibcall : Pass Bool Unit {} {} where
  name := "libcall-inline"
  label := "libcall-late"
  Params := PassCache.Facts.Index
  params c _ := c.facts.index
  enabled c := !c.flags.off .inline
  finish := .note
  run ix sent p := do
    return (← inlineStage .libcall (if sent then Inline.run p ix (growth := false) else (p, #[])), ())

end Hpl.Pipeline.Passes
