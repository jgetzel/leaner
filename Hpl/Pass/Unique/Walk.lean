module

public import Hpl.Pass.UniqueTypes
public import Hpl.Pass.RC
public import Hpl.Front.Analysis

public section

namespace Hpl.Unique

open Std

def size (c : Code) : Nat := c.fold (fun n c => match c with
  | .let .. | .jp .. | .jmp .. | .ret _ | .cases .. => n + 1
  | .unreachable | .inc .. | .dec .. => n) 0

def nodes (n : Nat) (c : Code) : List (Nat × Code) := (c.fold (fun (acc, n) c => match c with
  | .let .. | .jp .. | .jmp .. | .ret _ | .cases .. => (acc.push (n, c), n + 1)
  | .unreachable | .inc .. | .dec .. => (acc, n)) ((#[] : Array (Nat × Code)), n)).1.toList

def lendsOf (m : HashMap Var (List Var)) (lent : List Bool) (ps : List Var) (args : List (List Var)) : HashMap Var (List Var) :=
  args.foldl (init := m) fun m ys => ((ps.zip lent).zip ys).foldl (init := m) fun m ((p, l), y) =>
    if l && !(m.getD p []).contains y then m.insert p (y :: m.getD p []) else m

def Ctx.ext? (c : Ctx) (f : Lean.Name) : Option ExtFn := c.extOf[f]?

def Ctx.index (p : Program) : HashMap Lean.Name Decl × HashMap Lean.Name ExtFn :=
  (p.declMap, p.extMap)

private structure LiveState where
  live : HashMap Nat LiveSet
  jumps : HashMap JoinId Nat := {}

private def liveMapAux (rc : RC.Ctx) (jps : HashMap JoinId LiveSet) (n : Nat) : Code → StateM LiveState (LiveSet × Nat)
  | .let x _ _ e k => do
    let (after, m) ← liveMapAux rc jps (n + 1) k
    modify fun s => { s with live := s.live.insert n after }
    let (o, b) := RC.uses rc e
    return ((after.erase x).insertMany (o ++ b), m)
  | .jp j ps _ body k => do
    let before := (← get).jumps.getD j 0
    let (lb, m) ← liveMapAux rc jps (n + 1) body
    let lb := ps.foldl (fun s (p, _) => s.erase p) lb
    modify fun s => { s with live := s.live.insert n lb }
    if (← get).jumps.getD j 0 != before then discard <| liveMapAux rc (jps.insert j lb) (n + 1) body
    liveMapAux rc (jps.insert j lb) m k
  | .jmp j xs => do
    modify fun s => { s with jumps := s.jumps.insert j (s.jumps.getD j 0 + 1) }
    return ((jps.getD j {}).insertMany ((xs.map (·.var)).filter rc.obj), n + 1)
  | .cases x alts dflt => do
    let mut m := n + 1
    let mut ls : Array LiveSet := #[]
    for a in alts do
      let (l, m') ← liveMapAux rc jps m a.2
      ls := ls.push l
      m := m'
    match dflt with
    | some a =>
      let (l, m') ← liveMapAux rc jps m a
      ls := ls.push l
      m := m'
    | none => pure ()
    let s := (ls.extract 0 alts.length).foldl (·.union ·) (if dflt.isSome then ls.back! else {})
    return (s.insertMany ([x.var].filter rc.obj), m)
  | .ret x => return (TreeSet.ofList ([x.var].filter rc.obj), n + 1)
  | .unreachable => return ({}, n)
  | .inc x _ k | .dec x k => return (fun (l, m) => (l.insert x, m)) (← liveMapAux rc jps n k)
termination_by c => sizeOf c

def liveMap (rc : RC.Ctx) (jps : HashMap JoinId LiveSet) (n : Nat) (c : Code) : StateM (HashMap Nat LiveSet) (LiveSet × Nat) :=
  fun live =>
    let (r, s) := (liveMapAux rc jps n c).run { live }
    (r, s.live)

def Base.ofDecl (p : Program) (d : Decl) (declOf : HashMap Lean.Name Decl) (extOf : HashMap Lean.Name ExtFn) : Base :=
  let objs := d.foldBinders (fun s x t => if t.lay.holds then s.insert x else s) ({} : VarSet)
  let rc : RC.Ctx := { objs, unowned := {}, masks := {}, consts := {} }
  { p, d, rc, declOf, extOf, liveAt := ((liveMap rc {} 1 d.body).run {}).2, names := namesOf d, keys := d.keyMap }

structure Walk.Spans where
  joins : HashMap Nat (Nat × Bool) := {}
  ends : HashMap Nat (Array Nat) := {}

private structure Walk.Scan (α : Type) extends Walk.Spans where
  acc : α
  next : Nat
  last : HashMap JoinId Nat := {}

@[inline] def Walk.scan {α : Type} (f : α → Code → α) (init : α) (n : Nat) (c : Code) : α × Walk.Spans :=
  let s := Code.walk (ρ := Scan α) (γ := Scan α) (fun s c fc =>
    let n := s.next
    let s := { s with acc := f s.acc c }
    match fc with
    | .let _ _ _ _ k => k { s with next := n + 1 }
    | .jp j _ _ b k =>
      let s := b { s with next := n + 1 }
      k { s with joins := s.joins.insert n (s.next, s.last[j]?.any (· > n)) }
    | .jmp j _ => { s with next := n + 1, last := s.last.insert j n }
    | .cases _ alts d =>
      let (s, ends) := alts.foldl (fun (s, ends) a =>
        let s := a.2 s
        (s, ends.push s.next)) ({ s with next := n + 1 }, (#[] : Array Nat))
      let merged := { s with ends := s.ends.insert n ends }
      match d with | some k => k merged | none => merged
    | .ret _ => { s with next := n + 1 }
    | .inc _ _ k | .dec _ k => k s
    | .unreachable => s) { acc := init, next := n } c
  (s.acc, s.toSpans)

structure Walk.Hooks (C S σ : Type) where
  letE : Nat → Var → Place.TL → Expr → LiveSet → Code → Walk.M C S σ Unit
  jpLive : Nat → List (Var × Place.TL) → Code → Walk.M C S σ VarSet
  jmpArg : Nat → Var → Bool → LiveSet → Option Var → Walk.M C S σ σ
  alt : Nat → Var → Option Nat → Code → Walk.M C S σ Unit → Walk.M C S σ Unit
  join : Nat → Analysis.Jp → Bool → VarSet → List (Nat × HashMap Var σ) → (inScope plain : Analysis.Run (Walk.M C S σ) Nat (Walk.Jumps σ) Unit) → Walk.M C S σ Unit
  ret : Nat → Var → Walk.M C S σ Unit
  inc : Nat → Var → Nat → Code → Walk.M C S σ Unit
  dec : Nat → Var → Walk.M C S σ Unit

section
variable {C S σ : Type} [Scoped C] [Holds S σ]

def Walk.resetSt (m : HashMap Var σ) : Walk.M C S σ Unit := modify (Holds.mapS fun s => { s with st := m })

def Walk.analysis (H : Walk.Hooks C S σ) (spans : Spans := {}) : Analysis (Walk.M C S σ) Nat (Walk.Jumps σ) Unit where
  node n _ fc := match fc with
    | .let x t _ e (k0, k) => do
      let b := Scoped.base (← read)
      H.letE n x t e (match b.liveAt[n]? with | some l => l | none => TreeSet.ofList (RC.live b.rc b.jlive k0).toList) k0
      k (n + 1)
    | .cases x alts d => do
      let m0 := (Holds.toS (← get)).st
      let ends := spans.ends.getD n #[]
      let (m, _) ← alts.foldlM (fun (m, i) (t, ca, a) => do
        Walk.resetSt m0
        H.alt n x.var (some t) ca (a m)
        return (ends[i]?.getD (m + size ca), i + 1)) (n + 1, 0)
      match d with
      | some (ca, a) =>
        Walk.resetSt m0
        H.alt n x.var none ca (a m)
      | none => pure ()
    | .inc x cnt (k0, k) => do
      H.inc n x cnt k0
      k n
    | .dec x (_, k) => do
      H.dec n x
      k n
    | .ret x => H.ret n x.var
    | .jp .. | .jmp .. | .unreachable => pure ()
  jump n j xs e := do
    let b := Scoped.base (← read)
    let xs := xs.map (·.var)
    let lb := b.jlive.getD j {}
    let (busy, again) := xs.foldl (init := (TreeSet.ofList lb.toList, ({} : VarSet))) fun (busy, again) x =>
      if busy.contains x then (busy, again.insert x) else (busy.insert x, again)
    let ps := b.jparams.getD j []
    let lent := (b.jborrow.getD j []).toArray
    let mut sts := #[]
    for ((x, (p, _)), i) in (xs.zip ps).zipIdx do
      let s ← H.jmpArg n x (again.contains x) busy (if lent[i]?.getD false then some p else none)
      if b.rc.objs.contains p then sts := sts.push (p, s)
    let m := sts.foldl (fun m (p, s) => m.insert p s) (Holds.toS (← get)).st
    return (some ((e.getD #[]).push (n, m)), ())
  jp n p k b := do
    let lent := p.ct.params.map (·.1 == 0)
    let jumps (c : Code) : List (List Var) := match c with
      | .jmp j ys => if j == p.j then [ys.map (·.var)] else []
      | _ => []
    withReader (Scoped.mapBase fun c => { c with lends := lendsOf c.lends lent (p.ps.map (·.1)) (p.body.collect jumps ++ p.k.collect jumps) }) do
    let lb ← H.jpLive n p.ps p.body
    let scope {α : Type} (r : Walk.M C S σ α) : Walk.M C S σ α := withReader (Scoped.mapBase fun c =>
      { c with jparams := c.jparams.insert p.j p.ps, jborrow := c.jborrow.insert p.j lent, jlive := c.jlive.insert p.j lb, jbody := c.jbody.insert p.j (p.body, n + 1) }) r
    let (next, loop) := match spans.joins[n]? with
      | some r => r
      | none => (n + 1 + size p.body, p.body.jumpsTo p.j)
    let (_, e) ← scope (k next none)
    H.join n p loop lb (e.getD #[]).toList (fun d e0 => scope (b d e0)) b

def Walk.run (H : Walk.Hooks C S σ) (n : Nat) (c : Code) : Walk.M C S σ Unit :=
  (Walk.analysis H (Walk.scan (fun _ _ => ()) () n c).2).run n c

end

end Hpl.Unique
