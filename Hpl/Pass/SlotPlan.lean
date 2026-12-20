module

import Hpl.Front.IRUtil
import Hpl.Front.Analysis
import Gear.Dedup
import Gear.Fix
public import Hpl.Front.IR.Decl
open Gear (dedup)
open Gear

public section

namespace Hpl.Slot

open Std (HashMap)

def leaves (t : Ty) (path : String := "") : List (Ty × String) :=
  match t with
  | .struct _ { fields := fs, .. } =>
    fs.attach.zipIdx.flatMap fun (⟨f, _⟩, i) => leaves f.2 (if path.isEmpty then s!"f{i}" else s!"{path}.f{i}")
  | t => [(t, path)]

def placedLeaves (d : Gear.Layout.Data) (adts : HashMap Ty.Key AdtInfo) (t : Ty) (off : Nat := 0) (path : String := "") : Option (List (Nat × Ty × String)) :=
  match t with
  | .struct _ { fields := fs, .. } => do
    let (_, _, p) ← t.placedOn? d adts
    let ls ← (fs.attach.zipIdx.zip p.offsets).mapM fun ((⟨f, _⟩, i), o) => placedLeaves d adts f.2 (off + o) (if path.isEmpty then s!"f{i}" else s!"{path}.f{i}")
    pure ls.flatten
  | t => some [(off, t, path)]

private def sameLayout (d : Gear.Layout.Data) (adts : HashMap Ty.Key AdtInfo) (a b : Ty) : Bool :=
  match placedLeaves d adts a, placedLeaves d adts b with
  | some x, some y => x.map (fun l => (l.1, l.2.1)) == y.map (fun l => (l.1, l.2.1))
  | _, _ => false

structure Plan where
  x : Var
  ty : Ty
  bind : HashMap Var Nat := {}
  comps : HashMap Var (List (Option Var)) := {}
  io : Lean.Name → Option (Nat × Ty)

def Plan.pass (p : Plan) (g : Lean.Name) (xs : List Var) : Option (Nat × Ty × Var) := do
  let (i, t) ← p.io g
  let s ← xs[i]?
  let cs ← p.comps[s]?
  if cs.zipIdx.any fun (c, k) => c.any (p.bind[·]? == some k) then some (i, t, s) else none

def _root_.Hpl.Decl.SlotPlan.pass (p : Decl.SlotPlan) (g : Lean.Name) (xs : List Var) : Option (Nat × Ty × Var) := do
  let (i, t) ← p.io.lookup g
  let s ← xs[i]?
  let cs ← p.comps.lookup s
  if cs.zipIdx.any fun (c, k) => c.any (p.bind.lookup · == some k) then some (i, t, s) else none

def Plan.fact (p : Plan) (gs : List Lean.Name) : Decl.SlotPlan :=
  { x := p.x, ty := p.ty, bind := p.bind.toList.mergeSort (·.1 ≤ ·.1), comps := p.comps.toList.mergeSort (·.1 ≤ ·.1),
    io := (dedup gs).filterMap fun g => (p.io g).map (g, ·) }

private structure Seed where
  comps : HashMap Var (List (Option Var)) := {}
  slot : HashMap Var Nat := {}
  cand : List (Var × Nat) := []
  edges : List (Var × Var) := []

private def leafCands (cs : List (Option Var)) : List (Var × Nat) := cs.zipIdx.filterMap fun (c, k) => c.map (·, k)

private def seed (tys : HashMap Var Ty) (jps : HashMap JoinId (List (Var × Place.TL))) (io : Lean.Name → Option (Nat × Ty))
    (c : Code) (s : Seed) : Seed := Code.para (γ := Seed → Seed) (fun _ fc s => match fc with
  | .let v t _ e k =>
    let n (t : Ty) := (leaves t).length
    let isS (t : Ty) := t matches .struct ..
    let s := match e with
      | .field i y =>
        let b := match tys[y.var]? with
          | some (.struct _ { fields := fs, .. }) => ((fs.take i).map (n ·.2)).sum
          | _ => 0
        let s := match s.slot[y.var]? with
          | some o => if isS t then { s with slot := s.slot.insert v (o + b) } else { s with cand := (v, o + b) :: s.cand }
          | none => s
        match s.comps[y.var]? with
          | some cs =>
            let sub := (cs.drop b).take (n t)
            if isS t then { s with comps := s.comps.insert v sub } else
              match sub with
              | [some c] => { s with edges := (v, c) :: s.edges }
              | _ => s
          | none => s
      | .mk ys => { s with comps := s.comps.insert v ((ys.map (·.var)).flatMap fun y =>
          match tys[y]? with
          | some yt => if isS yt then (s.comps[y]?).getD (List.replicate (n yt) none) else [some y]
          | none => [some y]) }
      | .var w => if isS t then s else { s with edges := (v, w.var) :: s.edges }
      | .call g xs =>
        match io g with
        | some (i, _) =>
          let s := match (xs[i]?).bind (s.comps[·.var]?) with
            | some cs => { s with cand := leafCands cs ++ s.cand }
            | none => s
          { s with slot := s.slot.insert v 0 }
        | none => s
      | .lit .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => s
    k s
  | .jp _ _ _ b k => b (k s)
  | .jmp j xs => { s with edges := (xs.zip (jps.getD j [])).filterMap (fun (a, (p, t)) => if t.lay matches .struct .. then none else some (p, a.var)) ++ s.edges }
  | .cases _ alts dflt => (dflt.map (· s)).getD s |> alts.foldl fun s pa => pa.2 s
  | .ret y => match s.comps[y.var]? with
    | some cs => { s with cand := leafCands cs ++ s.cand }
    | none => s
  | .inc _ _ k | .dec _ k => k s
  | .unreachable => s) c s

private abbrev Mem := Array (List Var)

private structure W where
  bad : List Var := []

private def meet (a b : Mem) : Mem := (a.zip b).map fun (x, y) => x.filter y.contains
private def kill (m : Mem) (ys : List Var) : Mem := m.map (·.filter (!ys.contains ·))
private def sameMem (a b : Mem) : Bool := (a.zip b).all fun (x, y) => x.length == y.length && x.all y.contains

private def use (p : Plan) (ys : List Var) (m : Mem) : StateT W Option Unit :=
  for y in ys do
    if let some kx := p.bind[y]? then
      unless m[kx]!.contains y do modify fun w => { w with bad := y :: w.bad }

private def walk (p : Plan) (self : Lean.Name) (jps : HashMap JoinId (List (Var × Place.TL))) : Analysis (Analysis.T (StateT W Option) Mem) Mem Mem Unit where
  node m _ fc := match fc with
    | .let v _ _ e (k0, k) => do
      use p (Expr.vars e) m
      match e with
      | .call g xs =>
        if (p.pass g (xs.map (·.var))).isSome || (g == self && k0 matches .ret _) then k (m.map fun _ => [])
        else k (kill m [v])
      | _ =>
        let m := kill m [v]
        k (match p.bind[v]? with
          | some kx => m.set! kx (v :: (match e.alias? with
            | some w => if p.bind[w]? == some kx then m[kx]! else []
            | none => []))
          | none => m)
    | .cases x alts dflt => do
      use p [x.var] m
      for pa in alts do pa.2.2 m
      if let some (_, c) := dflt then c m
    | .inc x _ (_, k) | .dec x (_, k) => do use p [x] m; k m
    | .ret _ | .unreachable | .jp .. | .jmp .. => pure ()
  jump m j xs jin := do
    use p (xs.map (·.var)) m
    let ps := jps.getD j []
    let m0 := kill m (ps.map (·.1))
    let m1 := (xs.zip ps).foldl (fun acc (a, (q, _)) => match p.bind[q]? with
      | some kx => acc.set! kx (q :: (if p.bind[a.var]? == some kx then m0[kx]! else []))
      | none => acc) m0
    return (some (match jin with | some o => meet o m1 | none => m1), ())
  jp m _ k b := do
    let (_, jin) ← k m none
    if let some e := jin then
      if (← Analysis.fix 64 false e some pure (fun x e' => pure (e'.getD x)) sameMem (fun _ => none) b).isNone then failure

private def check (p : Plan) (d : Decl) (jps : HashMap JoinId (List (Var × Place.TL))) : Option (List Var) :=
  (((walk p d.name jps).eval (Array.replicate (leaves p.ty).length []) d.body).run {}).map (·.2.bad)

private def calls (c : Code) : List (Lean.Name × List Var × Bool) := c.collect fun
  | .let _ _ _ (.call g xs) k => [(g, xs.map (·.var), k matches .ret _)]
  | _ => []

private def resets (c : Code) : List Var := c.collect fun
  | .let v _ _ (.reset ..) _ => [v]
  | _ => []

def holds (d : Decl) (pl : Decl.SlotPlan) : Bool :=
  let jps : HashMap JoinId (List (Var × Place.TL)) := HashMap.ofList d.body.joins
  check { x := pl.x, ty := pl.ty, bind := HashMap.ofList pl.bind, comps := HashMap.ofList pl.comps, io := fun g => pl.io.lookup g } d jps == some []

def plan (lay : Gear.Layout.Data) (adts : HashMap Ty.Key AdtInfo) (d : Decl) (x : Var) (locals : List (Var × Ty)) (io : Lean.Name → Option (Nat × Ty)) : Option Decl.SlotPlan := do
  let ty ← (Place.lays d.params).lookup x
  let lvs := leaves ty
  guard (lvs.all fun (t, _) => !(t matches .sum _))
  let tys : HashMap Var Ty := HashMap.ofList (Place.lays d.params ++ locals)
  let jl := d.body.joins
  let toks := resets d.body
  let jps : HashMap JoinId (List (Var × Place.TL)) := HashMap.ofList jl
  let io' (g : Lean.Name) := (io g).filter fun (_, tg) => sameLayout lay adts tg ty
  let s := seed tys jps io' d.body { slot := ({} : HashMap Var Nat).insert x 0 }
  let ok (v : Var) (k : Nat) := !d.params.any (·.1 == v) && !toks.contains v && tys[v]? == lvs[k]?.map (·.1)
  let b0 : HashMap Var Nat := s.cand.foldl (fun b (v, k) => if ok v k && !b.contains v then b.insert v k else b) {}
  let b := close ok s.edges b0 (s.edges.length + 1)
  let b := jl.foldl (fun b (_, ps) => (ps.foldl (fun (b, seen) (q, _) => match b[q]? with
    | some k => if seen.contains k then (b.erase q, seen) else (b, k :: seen)
    | none => (b, seen)) (b, ([] : List Nat))).1) b
  (← prune { x, ty, bind := b, comps := s.comps, io := io' } jps (b.size + 1)).fact ((calls d.body).map (·.1))
where
  close (ok : Var → Nat → Bool) (edges : List (Var × Var)) (b : HashMap Var Nat) (fuel : Nat) : HashMap Var Nat :=
    let round (b : HashMap Var Nat) : Fix.Step (HashMap Var Nat) :=
      let b' := edges.foldl (fun b (u, w) => match b[u]?, b[w]? with
        | some k, none => if ok w k then b.insert w k else b
        | none, some k => if ok u k then b.insert u k else b
        | _, _ => b) b
      if b'.size == b.size then .stop b else .next b'
    (Fix.iterate round fuel b).settled.1
  prune (p : Plan) (jps : HashMap JoinId (List (Var × Place.TL))) : Nat → Option Plan
    | 0 => none
    | fuel + 1 => do
      guard ((calls d.body).any fun (g, xs, tail) => !(g == d.name && tail) && (p.pass g xs).isSome)
      match ← check p d jps with
      | [] => some p
      | bad => prune { p with bind := bad.foldl (·.erase ·) p.bind } jps fuel

end Hpl.Slot
