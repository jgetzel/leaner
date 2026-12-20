module

import Hpl.Front.CodeKit
import Gear.Fix
public import Hpl.Pass.PassM
public import Gear.Dedup
public import Hpl.Front.IRUtil
import Hpl.Front.Fresh
import Hpl.Pass.ClosureGuard
import Hpl.Pass.Inline
import Hpl.Pass.LayoutEnv
import Hpl.Pass.PlaceSub
import Hpl.Front.WalkP
import Hpl.Front.PrimSym
import Hpl.Pass.Place
open Gear

public section

namespace Hpl.Closure

open Std (HashMap)

structure St where
  next : Var
  nextJ : JoinId := 0
  log : Array Event := #[]
  changed : Bool := false
  lateInline : Bool := false
  flats : List FlatSig := []
  flatIdx : Std.HashSet Nat := {}
  flatSigs : HashMap (List Ty × Ty) Nat := {}

abbrev Cand := Lean.Name × String × Nat × Nat

def maxCands := 8

def maxFlow := 8 * maxCands

def Cand.isData (c : Cand) : Bool := c.2.1 == "#data"

structure CandSet where
  items : Array Cand := #[]
  seen : Std.HashSet Cand := {}
  fns : Nat := 0
  top : Bool := false

private def CandSet.covers (s : CandSet) (c : Cand) : Bool :=
  (s.top && !c.isData) || s.seen.contains c

def CandSet.push (s : CandSet) (c : Cand) : CandSet :=
  if s.covers c then s else
  let s := { s with items := s.items.push c, seen := s.seen.insert c, fns := if c.isData then s.fns else s.fns + 1 }
  if s.fns > maxFlow then
    let ds := s.items.filter Cand.isData
    { items := ds, seen := ds.foldl (·.insert ·) {}, fns := 0, top := true }
  else s

inductive FlowKey where
  | field (ty : Option Ty.Key) (i : Nat)
  | param (fn : Lean.Name) (i : Nat)
  | ret (fn : Lean.Name)
  | var (fn : Lean.Name) (x : Var)
  | site (fn : Lean.Name) (x : Var) (i : Nat)
  deriving BEq, Hashable, Inhabited

structure Flow where
  facts : HashMap FlowKey CandSet := {}
  dflt : HashMap Lean.Name Nat := {}
  data : Std.HashSet Lean.Name := {}

def Flow.get (fl : Flow) (k : FlowKey) : Array Cand := (fl.facts[k]?.map (·.items)).getD #[]

private def sites (cs : Array Cand) (i : Nat) : Array FlowKey :=
  cs.filterMap fun (g, s, x, _) => if s == "#site" then some (.site g x i) else none

private inductive Source where
  | seed (c : Cand)
  | copy (k : FlowKey)
  | project (k : FlowKey) (i : Nat)
  deriving Inhabited

private abbrev Pending := Std.TreeSet Nat compare

private structure Graph where
  edges : Array (FlowKey × Source) := #[]
  readers : HashMap FlowKey Pending := {}
  seeds : Pending := {}

private def watch (readers : HashMap FlowKey Pending) (k : FlowKey) (i : Nat) : HashMap FlowKey Pending :=
  readers.alter k fun rs => some ((rs.getD {}).insert i)

private def Graph.add (g : Graph) (dst : FlowKey) (src : Source) : Graph :=
  let i := g.edges.size
  let g := { g with edges := g.edges.push (dst, src) }
  match src with
  | .seed _ => { g with seeds := g.seeds.insert i }
  | .copy k | .project k _ => { g with readers := watch g.readers k i }

private def Graph.solve (g : Graph) (fl : Flow) : Flow :=
  let ⟨edges, readers, seeds⟩ := g
  let step (s : Flow × HashMap FlowKey Pending × Pending) := Id.run do
    let mut (fl, readers, dirty) := s
    let mut next : Pending := {}
    for _ in [:edges.size] do
      let some i := dirty.min? | break
      dirty := dirty.erase i
      let (dst, src) := edges[i]!
      let (cs, extra) := match src with
        | .seed c => (#[c], #[])
        | .copy k => (fl.get k, #[])
        | .project k field =>
          let ks := sites (fl.get k) field
          (ks.flatMap fl.get, ks)
      for site in extra do readers := watch readers site i
      if cs.isEmpty || cs.all (fl.facts.getD dst {}).covers then continue
      fl := { fl with facts := fl.facts.alter dst fun s => some (cs.foldl CandSet.push (s.getD {})) }
      for j in readers.getD dst {} do
        if i < j then dirty := dirty.insert j else next := next.insert j
    return Fix.Step.ofChanged (fl, readers, next) (!next.isEmpty)
  let bound := edges.size * seeds.size + 1
  (Fix.iterate step bound (fl, readers, seeds)).settled.1.1

def tyKey (ws : HashMap Var Ty) (x : Var) : Option Ty.Key :=
  match ws[x]? with
  | some (.struct n ..) | some (.adt n) | some (.sum n) => some n
  | none | some (.bool) | some (.u8) | some (.u16) | some (.u32) | some (.u64) | some (.usize) | some (.f64) | some (.f32) | some (.obj) | some (.int) | some (.arr _) | some (.u128) => none

private def Graph.decl (g : Graph) (exact : Bool) (fl : Flow) (d : Decl) : Graph :=
  let ws := if exact then {} else d.hints
  let v := FlowKey.var d.name
  let params (g : Graph) (fn : Lean.Name) (ys : List Operand) :=
    ys.zipIdx.foldl (fun g (y, i) => g.add (.param fn i) (.copy (v y.var))) g
  let g := d.formals.zipIdx.foldl (fun g (p, i) => g.add (v p.x) (.copy (.param d.name i))) g
  Code.walk (ρ := HashMap JoinId (List Var)) (γ := Graph → Graph) (fun jps _ fc g => match fc with
  | .let x _ _ e k =>
    let inputs (ys : List Operand) := ys.foldl (fun g y => g.add (v x) (.copy (v y.var))) g
    let g := match e with
      | .pap fn sym n fs => params (g.add (v x) (.seed (fn, sym, n, fs.length))) fn fs
      | .var y => g.add (v x) (.copy (v y.var))
      | .proj (.obj i) o =>
        g.add (v x) (if exact then .project (v o.var) i else .copy (.field (tyKey ws o) i))
      | .prim f ys => inputs (match fl.dflt[f]? with | some i => ys.eraseIdx i | none => ys)
      | .ctor _ _ _ _ fs | .reuse _ _ _ _ _ _ fs =>
        let g := if exact then g.add (v x) (.seed (d.name, "#site", x, 0)) else g
        fs.foldl (fun g (s, y) => match s with
          | .obj i => g.add (if exact then .site d.name x i else .field (tyKey ws x) i) (.copy (v y.var))
          | _ => g) g
      | .call fn ys =>
        let g := if fl.data.contains fn then g.add (v x) (.seed (fn, "#data", 0, 0)) else g
        params (g.add (v x) (.copy (.ret fn))) fn ys
      | .proj (.usize _) _ | .proj (.scalar ..) _ | .lit _ | .conv .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .wide .. => g
      | .op _ ys => inputs ys
    k jps g
  | .ret y => g.add (.ret d.name) (.copy (v y.var))
  | .jp j ps _ b k => k (jps.insert j (ps.map (·.1))) (b jps g)
  | .jmp j ys => ((jps.getD j []).zip ys).foldl (fun g (x, y) => g.add (v x) (.copy (v y.var))) g
  | .cases _ alts dflt => (alts.map (·.2) ++ dflt.toList).foldl (fun g a => a jps g) g
  | .inc _ _ k | .dec _ k => k jps g
  | .unreachable => g) {} d.body g

def hotData (fl : Flow) (fn : Lean.Name) (hot : Std.HashSet Lean.Name) (c : Code) : Std.HashSet Lean.Name := c.fold (fun hot c => match c with
  | .let _ _ _ e _ =>
    let use (ys : List Var) (hot : Std.HashSet Lean.Name) := ys.foldl (fun hot y => (fl.get (.var fn y)).foldl (fun hot pa => if pa.2.1 == "#data" then hot.insert pa.1 else hot) hot) hot
    match e with
      | .var _ | .call .. => hot
      | .prim f ys => match fl.dflt[f]? with
        | some i => use ((ys.eraseIdx i).map (·.var)) hot
        | none => use (ys.map (·.var)) hot
      | e@(.lit _) | e@(.ctor ..) | e@(.proj ..) | e@(.conv ..) | e@(.pap ..) | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.mk _) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..) | e@(.op ..) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) => use (Expr.vars e) hot
  | .cases y .. => (fl.get (.var fn y)).foldl (fun hot pa1 => if pa1.2.1 == "#data" then hot.insert pa1.1 else hot) hot
  | .jp .. | .inc .. | .dec .. | .jmp .. | .ret _ | .unreachable => hot) hot

def coldConsts (p : Program) (fl : Flow) : Std.HashSet Lean.Name :=
  let hot := p.decls.foldl (init := {}) fun hot d => hotData fl d.name hot d.body
  p.decls.foldl (init := {}) fun s d =>
    if fl.data.contains d.name && !hot.contains d.name then (match d.madeAs .data with | some b => s.insert b | none => s).insert d.name else s

def flowWith (exact : Bool) (p : Program) (cold : Std.HashSet Lean.Name) : Flow :=
  let fl0 : Flow := {
    dflt := p.exts.foldl (fun s e =>
      if e.standardOp? != some (.arr .arr .get!) then s else
      match e.params.findIdx? (!·.erased) with
      | some i => s.insert e.name i
      | none => s) {}
    data := p.decls.foldl (fun s d => if (d.madeAs .data).isSome && d.formals.isEmpty then s.insert d.name else s) {} }
  let bb := Fresh.byBase p.decls
  let ds := p.decls.filter fun d => !bb.contains (d.name, Made.refined) && !cold.contains d.name
  let graph := ds.foldl (fun g d => Graph.decl g exact fl0 d) {}
  graph.solve fl0

def flow (p : Program) (exact : Bool := false) : Flow :=
  let fl := flowWith exact p {}
  if fl.data.isEmpty then fl else
  let cold := coldConsts p fl
  if cold.isEmpty then fl else flowWith exact p cold

abbrev M := StateM St

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }
instance : Supply .join St := { get := St.nextJ, set := fun s n => { s with nextJ := n } }
def useFlat (sg : FlatSig) : M Unit := modify fun s =>
  if s.flatIdx.contains sg.idx then s else { s with flats := sg :: s.flats, flatIdx := s.flatIdx.insert sg.idx }

def fieldOf (defs : HashMap Var Expr) (c : Var) : Option (Slot × Operand) :=
  chase defs (fun _ e => match e with
    | .var y => .inl y
    | .proj s o => .inr (some (s, o))
    | .lit _ | .call .. | .prim .. | .ctor .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => .inr none) (fun _ => none) defs.size c

partial def candsOf (exact : Bool) (d : Decl) (ws : HashMap Var Ty) (fl : Flow) (defs : HashMap Var Expr) (c : Var) : List Cand :=
  let vars (x : Var) := fl.get (.var d.name x)
  let direct : List Cand := match defs[c]? with
    | some (.var y) => candsOf exact d ws fl defs y
    | some (.proj (.obj i) o) => (if exact then (sites (vars o) i).flatMap fl.get else fl.get (.field (tyKey ws o) i)).toList
    | none => match (d.formals.map (·.x)).idxOf? c with
      | some i => (fl.get (.param d.name i)).toList
      | none => []
    | some (.proj (.usize _) _) | some (.proj (.scalar ..) _) | some (.lit _) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk _) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => []
  (dedup ((vars c).toList ++ direct)).filter fun (_, s, _) => s != "#data" && s != "#site"

def known (defs : HashMap Var Expr) (c : Var) : Option Expr :=
  chase defs (fun _ e => match e with
    | .var y => .inl y
    | .proj s o => match defs[o.var]? with
      | some (.ctor _ _ _ _ fs) => match fs.find? (·.1 == s) with
        | some f => .inl f.2
        | none => .inr none
      | _ => .inr none
    | e@(.pap ..) => .inr (some e)
    | .lit _ | .call .. | .prim .. | .ctor .. | .conv .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => .inr none) (fun _ => none) defs.size c

private def fromBox (box : Var → Option Layout.BoxSource) (key : Ty.Lean) (e : Expr) : Expr := Id.run do
  let .conv c y := e | return e
  let some z := Layout.unboxSource? c key (box y.var) | return e
  return .var (y.subst fun _ => z)

private abbrev Bindings := Array (Var × Place.TL × Expr)

private def bindArg (pre : Bindings) (t : Place.TL) (lay : Ty) (e : Expr) : M (Bindings × Operand) := do
  if let .var x := e then return (pre, x)
  let u ← fresh
  return (pre.push (u, t.produced lay, e), Operand.of u)

private def callArgs (box : Var → Option Layout.BoxSource) (slots : List (Option (Var × Place.TL)))
    (xs : List Expr) : M (Bindings × List Operand) := do
  let mut pre := #[]
  let mut args := #[]
  for (e, s) in xs.zip slots do
    let some (_, t) := s | continue
    let (p, x) ← bindArg pre t .obj e
    let value := if t.lay == .obj then .var x else fromBox box t.key (.unbox t.lay x)
    let (p, y) ← bindArg p t t.lay value
    pre := p
    args := args.push y
  return (pre, args.toList)

def cloSlots (d : Decl) (n : Nat) : Option (List (Option (Var × Place.TL))) :=
  ClosureGuard.slots? d.voids n d.params

def heldLean (d : Decl) (nf : Nat) : Bool :=
  (d.params.take (nf - (d.voids.filter (· < nf)).length)).all fun (_, pt) => !(pt.want.any fun t => t matches .arr _ | .adt _)

private def fitsSlots (dw : HashMap Var Ty) (ret : Place.TL) (x : Var) (xs : List Var)
    (slots : List (Option (Var × Place.TL))) : Bool :=
  let ok (a b : Option Ty) := match a, b with
    | some a, some b => a == b
    | _, _ => true
  let notScalar (h : Option Ty) (t : Ty) := Ty.isScalar t && h.any fun h => !Ty.isScalar h && h != .obj && h != .int
  (xs.zip slots).all (fun (y, slot) => slot.all fun (_, pt) =>
    ok dw[y]? pt.want && !notScalar dw[y]? pt.lay) &&
    ok dw[x]? ret.want && !notScalar dw[x]? ret.lay

def fits (dw : HashMap Var Ty) (g : Decl) (nf : Nat) (x : Var) (xs : List Var) : Bool :=
  (cloSlots g (nf + xs.length)).any fun slots => fitsSlots dw g.ret x xs (slots.drop nf)

private structure GuardPlan where
  cand : Cand
  test : CloTarget
  slots : List (Option (Var × Place.TL))
  ret : Place.TL

private def GuardPlan.target (p : GuardPlan) (flat : Bool) : CloTarget :=
  if !flat then p.test else
  let g := p.test.tested
  .flat (flatEntryName g p.cand.2.2.2) g (p.test matches .entry ..)

def unboxUse (x : Var) (c : Code) : Option Ty := c.find? fun
  | .let _ t _ (.conv c y) _ => if c.kind t.key == .unbox && y.var == x && Ty.isScalar c.held then some c.held else none
  | _ => none

def flatSig (ps : List Ty) (r : Ty) : M Nat := modifyGet fun s =>
  match s.flatSigs[(ps, r)]? with
  | some i => (i, s)
  | none => (s.flatSigs.size, { s with flatSigs := s.flatSigs.insert (ps, r) s.flatSigs.size })

def litPrefix : Code → List (Var × Place.TL × Bool × Expr) × Code
  | .let x t ct (.lit l) k => let (ls, c) := litPrefix k; ((x, t, ct, .lit l) :: ls, c)
  | c@(.let _ _ _ (.var _) _) | c@(.let _ _ _ (.call ..) _) | c@(.let _ _ _ (.prim ..) _) | c@(.let _ _ _ (.ctor ..) _) | c@(.let _ _ _ (.proj ..) _)
  | c@(.let _ _ _ (.conv ..) _)
  | c@(.let _ _ _ (.pap ..) _) | c@(.let _ _ _ (.ap ..) _) | c@(.let _ _ _ (.arith ..) _)
  | c@(.let _ _ _ (.natCmp ..) _) | c@(.let _ _ _ (.mk _) _) | c@(.let _ _ _ (.field ..) _) | c@(.let _ _ _ (.vmk ..) _)
  | c@(.let _ _ _ (.vfield ..) _) | c@(.let _ _ _ (.op ..) _) | c@(.let _ _ _ (.reset ..) _) | c@(.let _ _ _ (.reuse ..) _)
  | c@(.let _ _ _ (.wide ..) _) | c@(.jp ..) | c@(.jmp ..) | c@(.cases ..) | c@(.ret _) | c@.unreachable | c@(.inc ..) | c@(.dec ..) => ([], c)

def headAp (ps : List (Var × Place.TL)) (b : Code) : Option (List (Var × Place.TL × Bool × Expr) × Nat × Var × Place.TL × Bool × Operand × List Operand × Code) :=
  let (ls, c) := litPrefix b
  match c with
  | .let x t ct (.ap f xs) k => (ps.findIdx? (·.1 == f.var)).map fun i => (ls, i, x, t, ct, f, xs, k)
  | .let _ _ _ (.lit _) _ | .let _ _ _ (.var _) _ | .let _ _ _ (.call ..) _ | .let _ _ _ (.prim ..) _ | .let _ _ _ (.ctor ..) _ | .let _ _ _ (.proj ..) _
  | .let _ _ _ (.conv ..) _
  | .let _ _ _ (.pap ..) _ | .let _ _ _ (.arith ..) _ | .let _ _ _ (.natCmp ..) _ | .let _ _ _ (.mk _) _ | .let _ _ _ (.field ..) _
  | .let _ _ _ (.vmk ..) _ | .let _ _ _ (.vfield ..) _ | .let _ _ _ (.op ..) _ | .let _ _ _ (.reset ..) _ | .let _ _ _ (.reuse ..) _
  | .let _ _ _ (.wide ..) _ | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => none

def apAtJumps (j : JoinId) (ps : List (Var × Place.TL)) (i : Nat) (keep : Bool) (t : Place.TL) (ct : Bool) (f : Operand) (xs : List Operand) (c : Code) : M Code :=
  Code.rewriteM (ρ := Unit) (Code.Hooks.toRewrite { jmp := fun _ j' ys => do
    if j' != j then return .jmp j' ys
    let sub (v : Var) : Operand := match ps.findIdx? (·.1 == v) with
      | some q => ys[q]?.getD (Operand.of v)
      | none => Operand.of v
    let r ← fresh
    return .let r (t.produced t.lay) ct (.ap (f.subst sub) (xs.map (·.subst sub))) (.jmp j (if keep then ys ++ [Operand.of r] else ys.set i (Operand.of r))) }) () c

def headAps (defs : HashMap Var Expr) (c : Code) : M Code :=
  Code.rewriteM (ρ := Unit) (Code.Hooks.toRewrite { jp := fun _ j ps jc b k => do
    let b ← b
    let k ← k
    let some (ls, i, x, t, ct, f, xs, rest) := headAp ps b | return .jp j ps jc b k
    let ins := (b.jumps ++ k.jumps).filter (·.1 == j)
    let resolved := ins.all fun (_, ys) => ys.length == ps.length && (ys[i]?.bind fun y => known defs y.var) matches some (.pap ..)
    unless jc == {} && !ins.isEmpty && resolved do return .jp j ps jc b k
    let keep := Version.mentions f.var rest
    let ps' := if keep then ps ++ [(x, t)] else ps.set i (x, t)
    let body ← apAtJumps j ps i keep t ct f xs rest
    let k ← apAtJumps j ps i keep t ct f xs k
    return ls.foldr (fun (y, ty, cy, e) c => .let y ty cy e c) (.jp j ps' jc body k) }) () c

def rw (datas : Ty.Datas) (fn : Lean.Name) (decls : HashMap Lean.Name Decl) (disjoint : Place.LTy → Place.LTy → Bool) (tys : HashMap Var Place.TL) (discover : Var → HashMap Var Expr → List Cand × List Cand) (inlined : Lean.Name → Bool) (flat : Bool) (defs : HashMap Var Expr) (c : Code) : M Code :=
  let fws : Option (HashMap Var Ty) := (decls[fn]?).map (·.wants)
  Code.walkP (ρ := HashMap Var Expr) (fun defs c fc => match fc with
  | .let x t ct e (k, fk) => do
    let boxOf (v : Var) := defs[v]?.bind fun e => Layout.boxSource? e ((tys[v]?).map (·.key) |>.getD Ty.Lean.anyTy)
    let e := fromBox boxOf t.key e
    let defs := defs.insert x e
    let .ap c xs := e | return .let x t ct e (← fk defs)
    let log (r : Outcome) := modify fun s =>
      let late := r matches .direct .. | .guarded ..
      { s with log := s.log.push (.site fn x r), changed := s.changed || late || (r matches .flat ..),
               lateInline := s.lateInline || late }
    match known defs c.var with
    | some (.pap g _ n fs) =>
      match decls[g]? with
      | some d =>
        if let (true, some slots) := (fs.length + xs.length == n, cloSlots d n) then
          let (pre, args) ← callArgs boxOf slots ((fs ++ xs).map Expr.var)
          let r ← fresh
          let back : Expr := if d.ret.lay == .obj then .var (Operand.of r) else .box d.ret.lay (Operand.of r)
          log (.direct g n)
          return Code.wrapPlainArr pre (.let r (d.ret.produced d.ret.lay) false (.call g args) (.let x t ct back (← fk (defs.insert x back))))
        else
          log (.kept (some g) (.arity n fs.length xs.length))
          return .let x t ct e (← fk defs)
      | none =>
        log (.kept (some g) .notCompiled)
        return .let x t ct e (← fk defs)
    | _ =>
      let (all, exact) := discover c.var defs
      let choose (cand : Cand) : Option GuardPlan := do
        let (g, sym, arity, captured) := cand
        guard (captured + xs.length == arity)
        let d ← decls[g]?
        guard (!disjoint d.ret.ty t.ty && (!d.refinedEntry || heldLean d captured))
        let actual ← tys[c.var]?
        guard (!disjoint (c.cast.getD actual.ty) .closure)
        let args ← xs.mapM fun y => tys[y.var]?
        let applied := some (args.map (·.key), t.key)
        let check (target : Decl) :=
          let lay (pt : Place.TL) := if pt.lay == .obj then pt.want.getD .obj else pt.lay
          let layouts := (target.formals.map (lay ·.tl), lay target.ret)
          ClosureGuard.residual? datas (·.2.key) target.params target.voids target.ret.key layouts arity captured actual.key applied
        let (slots, ts) ← check d
        let rest := slots.drop captured
        for y in xs, a in args, slot in rest do
          if let some (_, pt) := slot then guard (!disjoint (y.cast.getD a.ty) pt.ty)
        guard (fws.all fun dw => fitsSlots dw d.ret x (xs.map (·.var)) rest)
        if let some (b, k) := d.cloOf? then
          guard (k == captured)
          let base ← decls[b]?
          let (bs, us) ← check base
          guard (ClosureGuard.aligned (·.2.key) slots ts == ClosureGuard.aligned (·.2.key) bs us)
        let test : CloTarget := if d.refinedEntry then .entry (cloEntryName g captured) g sym arity else
          match d.cloOf? with
          | some (b, _) => .entry g b sym arity
          | none => .decl g sym arity
        let slots := if ts.isEmpty then slots else slots.map fun slot => slot.map fun (v, pt) => (v, pt.instKeys ts)
        return { cand, test, slots, ret := d.ret.instKeys ts }
      let cs := all.filterMap choose
      let pick (cap : Nat) : List GuardPlan :=
        if cs.length ≤ cap then cs else
        let ex := cs.filter fun p => exact.contains p.cand
        if ex.length ≤ cap then ex else []
      let flatOk := flat && xs.length ≤ 15
      let gs := pick maxCands
      if gs.isEmpty then
        log (.kept none (if cs.isEmpty then .unknown else .candidates cs.length maxCands))
        unless flatOk do return .let x t ct e (← fk defs)
      else if gs.length < cs.length then
        log (.kept none (.partialFlow (cs.length - gs.length) cs.length maxCands))
      let j ← freshJ
      let fld := (fieldOf defs c.var).bind fun (sl, a) => tys[c.var]?.map (sl, a, ·)
      let c' ← if fld.isSome then fresh else pure c.var
      let keep (g : Lean.Name) (nf : Nat) (k : Code) : M Code := do
        if nf == 0 || inlined g then return k
        return .let (← fresh) (.bool) false (.op (.clo .keep) [Operand.of c']) k
      let mut slowPre : List (Var × Place.TL × Expr) := []
      let mut slowArgs : List Operand := []
      for y in xs do
        if let some b := boxOf y.var then
          let y' ← fresh
          slowPre := slowPre ++ [(y', .stated b.key .obj, .conv b.conv b.arg)]; slowArgs := slowArgs ++ [{ y with var := y' }]
        else slowArgs := slowArgs ++ [y]
      let r0 ← fresh
      let mut body := Code.wrapPlain slowPre (.let r0 (t.produced .obj) ct (.ap { c with var := c' } slowArgs) (.jmp j [Operand.of r0]))
      let guards (sel : List GuardPlan) (flatDesc : Bool) (tail : Code) : M Code := do
        let mut body := tail
        for plan in sel.reverse do
          let (g, _, _, nf) := plan.cand
          let target := plan.target flatDesc
          let off := if flatDesc then 1 else 0
          let loads := (List.range nf).map fun i => Expr.op (.clo (.get (i + off))) [Operand.of c']
          let (pre, args) ← callArgs boxOf plan.slots (loads ++ xs.map Expr.var)
          let r ← fresh
          let fast ← if plan.ret.lay == .obj then pure (Code.let r (plan.ret.produced plan.ret.lay) false (.call g args) (← keep g nf (.jmp j [{ var := r, cast := if ct then some t.ty else none }]))) else do
            let r' ← fresh
            pure (Code.let r (plan.ret.produced plan.ret.lay) false (.call g args) (← keep g nf (.let r' (plan.ret.produced .obj) false (.box plan.ret.lay (Operand.of r)) (.jmp j [{ var := r', cast := if ct then some t.ty else none }]))))
          let b ← fresh
          body := .let b (.bool) false (.op (.clo (.test target nf)) [Operand.of c']) (.cases (Operand.of b) [(0, body), (1, Code.wrapPlainArr pre fast)] none)
          unless flatDesc do log (.guarded g nf xs.length)
        return body
      body ← guards gs false body
      if flatOk then
        let fw : HashMap Var Ty := fws.getD {}
        let hintOf (y : Var) : Ty := fw.getD y .obj
        let mut fargs : List Operand := []
        let mut fps := []
        for y in xs do
          if let some b := boxOf y.var then
            if b.conv.held.isScalar then fargs := fargs ++ [y.subst fun _ => b.arg]; fps := fps ++ [b.conv.held]; continue
          fargs := fargs ++ [y]; fps := fps ++ [hintOf y.var]
        let rt := match fw[x]? with
          | some h => h
          | none => (unboxUse x k).getD .obj
        let s ← flatSig fps rt
        useFlat ⟨s, fps, rt⟩
        let r ← fresh
        let fast ← if Ty.isScalar rt then do
            let r' ← fresh
            pure (Code.let r (.stated t.key rt) false (.op (.clo (.call ⟨s, fps, rt⟩)) ({ c with var := c' } :: fargs)) (.let r' (t.produced .obj) ct (.box rt (Operand.of r)) (.jmp j [Operand.of r'])))
          else pure (Code.let r (t.produced .obj) ct (.op (.clo (.call ⟨s, fps, rt⟩)) ({ c with var := c' } :: fargs)) (.jmp j [Operand.of r]))
        let fast ← guards (pick 2) true fast
        let b ← fresh
        body := .let b (.bool) false (.op (.clo (.test (.sig ⟨s, fps, rt⟩) 0)) [Operand.of c']) (.cases (Operand.of b) [(0, body), (1, fast)] none)
        log (.flat s xs.length)
      if let some (sl, o, tc) := fld then
        body := .let c' { key := tc.key, ty := tc.ty, lay := .obj } false (.proj sl o) body
      return .jp j [(x, t)] {} (← fk (defs.erase x)) body
  | .jp j ps jc (_, b) (_, k) => return .jp j ps jc (← b defs) (← k defs)
  | .cases x alts d => do
    let alts' ← alts.mapM fun pa1 => return (pa1.1, ← pa1.2.2 defs)
    return .cases x alts' (← d.mapM (·.2 defs))
  | .inc x n (_, k) => return .inc x n (← k defs)
  | .dec x (_, k) => return .dec x (← k defs)
  | .jmp .. | .ret _ | .unreachable => return c) defs c

structure Result where
  prog : Program
  log : Array Event
  lateInline : Bool

def program (p : Program) (noinline : Lean.Name → Bool) (guards : Bool := true) (inline : Bool := true) (flat : Bool := false) : Result := Id.run do
  let decls : HashMap Lean.Name Decl := p.declMap
  let G := Place.Types.ofProgram p
  let inl := if inline then Inline.candidates p noinline (clo := true) else {}
  let (fl, fx) : Flow × Flow := if guards then (flow p, flow p (exact := true)) else ({}, {})
  let init : St := { next := 0,
                     flatIdx := p.flats.foldl (fun s f => s.insert f.idx) {} }
  let (q, st, added) := (p.mapDeclsM (m := StateM (St × Array FlatSig)) fun d (st, added) =>
    let ws := d.hints
    let (b, st) := (do
      let b ← headAps d.body.defs d.body
      let tys : HashMap Var Place.TL := ({ d with body := b } : Decl).foldBinders (fun m x t => m.insert x t) {}
      rw p.datas d.name decls G.disjoint tys (fun c defs => (candsOf false d ws fl defs c, candsOf true d ws fx defs c)) inl.contains flat {} b).run
      { st with next := Decl.firstVar d, nextJ := d.firstJoin, changed := false, flats := [] }
    let d := if st.changed then
      let ks := b.keyMap d.params
      { d with body := (Code.dce (fun x e => (e matches .pap .. | .var _ | .proj ..) || e.conv?.any fun (c, _) => (c.kind (ks.getD x .anyTy)) matches .box | .unbox) b).1 } else d
    (d, st, st.flats.foldl Array.push added)).run (init, #[])
  return { prog := { q with flats := p.flats ++ added.toList }, log := st.log, lateInline := st.lateInline }

end Hpl.Closure

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure ClosureP where
  gates : Gates
  flat : Bool
  index : PassCache.Facts.Index

def closure : Pass Unit Bool {} {} where
  name := "closure"
  Params := ClosureP
  params c _ := { gates := gates [.guard, .inline, .flatclo] c, flat := c.unbox && !c.flags.off .flatclo, index := c.facts.index }
  finish := .snapS
  run prm _ p := do
    let off := prm.gates.off
    let r := Closure.program p (prm.index.forDecls p.decls).noinline (guards := !off .guard) (inline := !off .inline) (flat := prm.flat)
    events (.closure r.log)
    return (.out r.prog, r.lateInline)

end Hpl.Pipeline.Passes
