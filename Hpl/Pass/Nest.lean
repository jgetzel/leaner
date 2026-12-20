module

public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
public import Hpl.Pass.VersionBase
public import Hpl.Front.IRUtil
public import Hpl.Front.Fresh
public import Hpl.Spec.Place
public import Hpl.Front.Rep
import Hpl.Pass.PlaceSub
import Hpl.Pass.Inline
import Hpl.Front.Par
import Hpl.Front.WalkP
import Hpl.Front.Spec.Key
public import Hpl.Pass.Inline
public import Hpl.Pass.PlaceSub
import Hpl.Pass.Place
open Gear

public section

namespace Hpl.Nest

open Std (HashMap HashSet)

def threshold : Nat := 400

abbrev Site := Lean.Name × Bool

def tailCall (x : Var) (k : Code) : Bool := match k with
  | .ret r => r.var == x
  | _ => false

def sites (c : Code) : List Site := c.collect fun
  | .let x _ _ (.call h _) k => [(h, tailCall x k)]
  | _ => []

def family (d : Decl) : Lean.Name := (d.keyed?.map (·.1)).getD d.name

structure Candidate where
  decl : Decl
  size : Nat
  family : Lean.Name
  calls : List Site
  loop : Bool
  exits : Bool

def Candidate.cost (c : Candidate) : Nat := c.size + if c.loop then 2 else 0

abbrev Candidates := HashMap Lean.Name Candidate

structure Versions where
  dispOf : HashMap Lean.Name Lean.Name := {}
  disps : HashSet Lean.Name := {}

def candidates (p : Program) (facts : PassCache.Facts.Index) : Versions × Candidates :=
  let dispOf := Fresh.versionedOf p.decls .fast
  let vs : Versions := { dispOf, disps := dispOf.fold (fun s _ b => s.insert b) {} }
  (vs, p.decls.foldl (init := {}) fun m d => Id.run do
    let noinline := Inline.isNoinline facts.noinline d || (facts.source? d).any (·.noinline)
    if d.isSlow || (Par.kind? d).isSome then return m
    let size := d.body.nodeCount
    if size > threshold then return m
    let calls := sites d.body
    if noinline then
      unless vs.disps.contains d.name && !calls.isEmpty && calls.all (fun (g, tail) => tail &&
        (p.decl? g).any fun w => w.madeAs .fast == some d.name || w.madeAs .slow == some d.name) do return m
    let backedges := calls.count (d.name, true)
    let loop := backedges != 0
    if !loop && !vs.disps.contains d.name then return m
    let exits := d.body.rets.length != backedges
    return m.insert d.name { decl := d, size, family := family d, calls, loop, exits })

structure Plan where
  selected : HashMap Site Candidate := {}
  blocked : HashSet Lean.Name
  share : Nat := 0
  full : Bool := false
  terminal : Bool := true

def available? (cands : Candidates) (blocked : HashSet Lean.Name) (terminal : Bool) (site : Site) : Option Candidate :=
  cands[site.1]?.filter fun c => !blocked.contains c.family && (c.exits || (terminal && site.2))

def fits (cands : Candidates) : Nat → List (HashSet Lean.Name × Bool × Candidate) → Bool
  | _, [] => true
  | limit, (blocked, terminal, c) :: rest =>
    if _h : 0 < c.cost ∧ c.cost ≤ limit then
      let blocked := blocked.insert c.family
      let next := c.calls.filterMap fun site => (available? cands blocked terminal site).map (blocked, terminal && site.2, ·)
      fits cands (limit - c.cost) (next ++ rest)
    else false
termination_by limit _ => limit

def cutoff (limit : Nat) (costs : List Nat) : Nat := Id.run do
  if costs.sum ≤ limit then return limit
  let mut total := 0
  for cost in costs.mergeSort do
    total := total + cost
    if total > limit then return cost - 1
  return limit

def plan (cands : Candidates) (blocked : HashSet Lean.Name) (limit : Nat) (calls : List Site)
    (tails : Candidate → Bool) (full : Option Bool := none) (terminal := true) : Plan := Id.run do
  if limit == 0 then return { blocked, terminal }
  let eligible : List (Site × Candidate) := calls.filterMap fun site => do
    let c ← available? cands blocked terminal site
    guard (!site.2 || tails c)
    return (site, c)
  let full := match full with
    | some b => b
    | none => fits cands limit (eligible.map fun (e : Site × Candidate) => (blocked, terminal && e.1.2, e.2))
  if full then
    let used := eligible.foldl (fun n (e : Site × Candidate) => n + e.2.cost) 0
    return { selected := HashMap.ofList eligible, blocked, terminal, share := limit - used, full }
  let costs : HashMap Lean.Name Nat := eligible.foldl (fun m (site, c) =>
    m.insert site.1 (m.getD site.1 0 + c.cost)) {}
  let cap := cutoff limit costs.values
  let mut selected : HashMap Site Candidate := {}
  let mut used := 0
  let mut branches := 0
  for (site, c) in eligible do
    if costs[site.1]! > cap then continue
    selected := selected.insert site c
    used := used + c.cost
    if c.calls.any fun sub => (available? cands blocked (terminal && site.2) sub).any (·.family != c.family) then
      branches := branches + 1
  return { selected, blocked, terminal, share := if branches == 0 then 0 else (limit - used) / branches }

structure St where
  next : Var
  nextJ : JoinId
  log : Array String := #[]
  writes : Decl.Writes := {}
  shapes : Array (Var × ShapeFact) := #[]

abbrev M := StateM St

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }
instance : Supply .join St := { get := St.nextJ, set := fun s n => { s with nextJ := n } }

def bind (top : Bool) (x : Var) : M Var := if top then pure x else fresh

structure Env where
  top : Bool
  ren : HashMap Var Operand := {}
  jren : HashMap JoinId JoinId := {}
  kont : Operand → Code := .ret
  self : Option (Lean.Name × JoinId) := none
  caller : Lean.Name
  writes : Decl.Writes := {}
  shapes : List (Var × ShapeFact) := []
  tys : HashMap Var Place.TL := {}

mutual
def go (G : Place.Types) (cands : Candidates) (limit : Nat) (choice : Plan) (en0 : Env) (c : Code) : M Code :=
  Code.walkP (fun en _ fc => match fc with
  | .let x t ct (.call h ys) (k, fk) => do
    let ys := ys.map (Version.substOp en.ren)
    let tail := tailCall x k
    if tail && !en.top && (en.self.map (·.1)) == some h then
      return .jmp (en.self.get!.2) ys
    if _hlt : choice.share < limit then
      if let some cand := choice.selected[(h, tail)]? then
        let d := cand.decl
        modify fun s => { s with log := s.log.push s!"nest\t{en.caller}\t{h}\tinlined\tsize={cand.size}" }
        let r0 : Operand := match k with | .ret r => if r.var == x then r else .of x | _ => .of x
        let out (r : Operand) : Operand := { r with cast := r0.cast.or (if ct then some t.ty else r.cast) }
        let ts := G.targs false d.tvars (d.formals.map (·.tl.ty)) d.ret.ty (ys.map fun a => a.cast.or (en.tys[a.var]?.map (·.ty))) (if ct then .any else t.ty)
        if tail then return ← expand G cands choice en cand ts (d.body.instTy ts) ys (fun r => en.kont (out r))
        let x' ← bind en.top x
        let j ← freshJ
        let kb ← fk { en with ren := en.ren.insert x (.of x'), tys := en.tys.insert x' t }
        return .jp j [(x', t)] (.ofCounts [if t.lay.holds then 1 else 0]) kb (← expand G cands { choice with terminal := false } en cand ts (d.body.instTy ts) ys (fun r => .jmp j [out r]))
    let x' ← bind en.top x
    return .let x' t ct (.call h ys) (← fk { en with ren := en.ren.insert x (.of x'), tys := en.tys.insert x' t })
  | .let x t ct e (_, fk) => do
    let x' ← bind en.top x
    let rhs := Version.substExpr en.ren e
    if let some w := en.writes.at? x e then
      modify fun s => { s with writes := Version.substWrite en.ren x' rhs w s.writes }
    return .let x' t ct rhs (← fk { en with ren := en.ren.insert x (.of x'), tys := en.tys.insert x' t })
  | .jp j ps jc (_, fb) (_, fk) => do
    let j' ← if en.top then pure j else freshJ
    let ps' ← ps.mapM fun (p, t) => do return (p, ← bind en.top p, t)
    let enK := { en with jren := en.jren.insert j j' }
    let renB := ps'.foldl (fun m (p, p', _) => m.insert p (.of p')) en.ren
    return .jp j' (ps'.map fun (_, p', t) => (p', t)) (jc.mapVars fun y => (renB.getD y (.of y)).var) (← fb { enK with ren := renB, tys := ps'.foldl (fun m (_, p', t) => m.insert p' t) en.tys }) (← fk enK)
  | .jmp j xs => return .jmp (en.jren.getD j j) (xs.map (Version.substOp en.ren))
  | .cases x alts d => do
    unless en.top do modify fun s => { s with shapes := s.shapes ++ (en.shapes.filter (·.1 == x.var)).map fun (_, e) => ((Version.substOp en.ren x).var, e) }
    let alts' ← alts.mapM fun ta => return (ta.1, ← ta.2.2 en)
    return .cases (Version.substOp en.ren x) alts' (← d.mapM (·.2 en))
  | .ret x => return if en.top then .ret x else en.kont (Version.substOp en.ren x)
  | .unreachable => return .unreachable
  | .inc x n (_, k) => return .inc (Version.substOp en.ren (.of x)).var n (← k en)
  | .dec x (_, k) => return .dec (Version.substOp en.ren (.of x)).var (← k en)) en0 c
termination_by (limit, 0)

def expand (G : Place.Types) (cands : Candidates) (choice : Plan) (en : Env) (cand : Candidate) (ts : List Place.LTy) (body : Code) (ys : List Operand) (kont : Operand → Code) : M Code := do
  let nested := plan cands (choice.blocked.insert cand.family) choice.share cand.calls (fun _ => true) (some choice.full) choice.terminal
  let d := cand.decl
  if !cand.loop then
    let ren : HashMap Var Operand := (d.params.zip ys).foldl (fun m ((p, _), a) => m.insert p a) {}
    go G cands choice.share nested { top := false, ren, kont, caller := en.caller, writes := d.writes.instTy ts, shapes := Inline.sharedShapes d ts (ys.map fun a => a.cast.or (en.tys[a.var]?.map (·.ty))), tys := en.tys } body
  else
    let l ← freshJ
    let ps' ← d.params.mapM fun (p, t) => do return (p, ← bind false p, t.instTy ts)
    let ren : HashMap Var Operand := ps'.foldl (fun m (p, p', _) => m.insert p (.of p')) {}
    let b ← go G cands choice.share nested { top := false, ren, kont, self := some (d.name, l), caller := en.caller, writes := d.writes.instTy ts, shapes := d.shapes, tys := ps'.foldl (fun m (_, p', t) => m.insert p' t) en.tys } body
    return .jp l (ps'.map fun (_, p', t) => (p', t)) (.ofCounts (d.formals.map fun p => if p.tl.lay.holds && !p.borrowed then 1 else 0)) b (.jmp l ys)
termination_by (choice.share, 1)
end

def nestDecl (G : Place.Types) (vs : Versions) (cands : Candidates) (d : Decl) : Decl × Array String := Id.run do
  if d.isSlow then return (d, #[])
  let calls := match cands[d.name]? with
    | some c => c.calls
    | none => sites d.body
  let isLoop := calls.contains (d.name, true)
  let peel := !isLoop && !vs.disps.contains d.name && !d.madeWith .entry &&
    calls.any (fun (g, tail) => !tail && cands.contains g) && calls.any (fun (g, tail) => tail && cands.contains g)
  if !(isLoop || peel) then return (d, #[])
  let walk := isLoop && calls.any fun (g, tail) => (g == d.name && !tail) || vs.dispOf[d.name]? == some g
  let limit := Inline.growLimit true
  let choice := plan cands {family d} limit calls fun c => walk || (peel && c.loop)
  if choice.selected.isEmpty then return (d, #[])
  let (b, st) := (go G cands limit choice { top := true, caller := d.name, tys := d.params.foldl (fun m q => m.insert q.1 q.2) {} } d.body).run
    { next := Decl.firstVar d, nextJ := d.firstJoin, writes := d.writes }
  return ({ d with body := b, writes := if st.log.isEmpty then d.writes else st.writes.withoutSpare, shapes := d.shapes ++ st.shapes.toList }, st.log)

def program (p : Program) (facts : PassCache.Facts.Index := ({} : PassCache.Facts).index) :
    Program × Array String := Id.run do
  let (vs, cands) := candidates p facts
  let G := Place.Types.ofProgram p
  let mut out := #[]
  let mut log := #[]
  for d in p.decls do
    let (d, l) := nestDecl G vs cands d
    out := out.push d
    log := log ++ l
  return (p.withDecls out.toList, log)

end Hpl.Nest

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def nest : Pass Unit Unit phC phC :=
  withJpContracts {
    name := "nest"
    Params := PassCache.Facts.Index
    params c _ := c.facts.index
    enabled c := !c.flags.off .nest
    finish := .snapS
    run facts _ p := do return (.out (← logged (Nest.program p facts)), ()) }

end Hpl.Pipeline.Passes
