module

import Std.Data.HashMap.AdditionalOperations
import Gear.Fix
import Gear.Graph
public import Hpl.Spec.PassCache
public import Hpl.Pass.ConstEval.Event
import Hpl.Pass.Facts
import Hpl.Front.Fresh
import Hpl.Front.Import.RtEntry
import Hpl.Front.IRUtil
import Hpl.Pass.Unique
import Hpl.Front.WalkP
import Gear.Dedup
import Hpl.Front.DeclEq
import Hpl.Pass.Late
import Hpl.Spec.Fuse
import Hpl.Pass.Known
import Hpl.Pass.LiveParams
open Gear

public section

namespace Hpl.Extract
open Lean Std

structure Env where
  bits : Nat
  callee : Name → Bool
  constRead : Name → Bool
  iop : Name → Option String
  relaid : Ty → Bool := fun _ => false
  supplied : Decl → HashSet Var := fun _ => {}
  panics : Name → Bool := fun _ => true
  skippable : Expr → Bool := fun _ => false

private def computes : Expr → Bool
  | .lit _ | .var _ | .ctor .. | .proj .. | .pap .. | .arith .. | .natCmp ..
  | .mk _ | .field .. | .vmk .. | .vfield .. | .wide .. => true
  | .conv cv _ => (cv.mode matches .copy)
  | .op (.arr o _) _ => !o.writes
  | .call .. | .prim .. | .ap .. | .op .. | .reset .. | .reuse .. => false

private def closedExpr (env : Env) (cl : HashSet Var) (e : Expr) : Bool :=
  match e with
  | .call g xs | .prim g xs => (env.callee g || (xs.isEmpty && env.constRead g)) && xs.all (cl.contains ·.var)
  | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith ..
  | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. =>
    computes e && (Expr.vars e).all cl.contains

private def boxAllocates : Ty → Bool
  | .u64 | .usize | .f64 | .f32 => true
  | .bool | .u8 | .u16 | .u32 | .obj | .int | .struct .. | .arr .. | .adt .. | .sum .. | .u128 => false

private def allocates (env : Env) : Expr → Bool
  | .call g xs | .prim g xs => !xs.isEmpty || !env.constRead g
  | .ctor _ _ _ _ xs | .pap _ _ _ xs => !xs.isEmpty
  | .conv cv _ => match cv.layKind with
    | .box => boxAllocates cv.held
    | .natBox => true
    | .reshape => true
    | .unbox | .rebox | .natSmall | .retag => false
  | .lit .. | .var .. | .proj .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk ..
  | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => false
  | .op .. => true

private def works (env : Env) : Expr → Bool
  | .call g xs | .prim g xs => !xs.isEmpty || !env.constRead g
  | .op .. => true
  | e@(.ctor ..) | e@(.pap ..) | e@(.conv ..) | e@(.lit ..) | e@(.var ..) | e@(.proj ..)
  | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.mk ..) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..)
  | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) => allocates env e

private def heavy (env : Env) : Expr → Bool
  | .call g xs => !xs.isEmpty || !env.constRead g
  | .prim g xs => (!xs.isEmpty || !env.constRead g) && env.panics g
  | .op (.arr o _) _ => !o.total
  | .op (.clo (.call _)) _ => true
  | _ => catchall% false

private structure Scan where
  closed : HashSet Var := {}
  defs : Array (Var × Place.TL × Expr) := #[]
  uses : HashMap Var (List (Option Var)) := {}
  known : HashMap Var Expr := {}
  joins : Bool := false
  contracted : Bool := false
  alias : HashMap Var Var := {}
  jps : HashMap JoinId (List Var) := {}

private def resolve (s : Scan) : Expr → Option Expr
  | e@(.proj sl y) => match s.known[y.var]? with
    | some (.ctor _ _ _ _ fs) => (fs.find? (·.1 == sl)).map (Expr.var ·.2)
    | _ => some e
  | .vfield c i y => match s.known[y.var]? with
    | some (.vmk c' fs) => if c == c' then fs[i]?.map Expr.var else none
    | _ => none
  | e@(.lit ..) | e@(.var ..) | e@(.call ..) | e@(.prim ..) | e@(.ctor ..) | e@(.conv ..)
  | e@(.pap ..) | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.mk ..) | e@(.field ..)
  | e@(.vmk ..) | e@(.op ..) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) => some e

private def Scan.use (s : Scan) (y : Var) (by_ : Option Var) : Scan := { s with uses := s.uses.insert y (by_ :: s.uses.getD y []) }

private def scan (env : Env) (s : Scan) (c : Code) : Scan := c.fold (fun s c => match c with
  | .let x t _ e _ =>
    let r := resolve s e
    let cl := r.any (closedExpr env s.closed)
    let e := if cl then r.getD e else e
    let s := (Expr.vars e).foldl (fun s y => s.use y (if cl then some x else none)) s
    if cl then
      let closed := match e with
        | .call g _ => if env.panics g then s.closed else s.closed.insert x
        | _ => catchall% s.closed.insert x
      { s with closed, defs := s.defs.push (x, t, e),
               known := if e matches .ctor .. | .vmk .. then s.known.insert x e else s.known }
    else s
  | .jmp j xs =>
    let ps := s.jps.getD j []
    xs.zipIdx.foldl (fun s (y, i) => s.use y.var ((ps[i]?).filter s.alias.contains)) s
  | .cases x alts d => if (LiveParams.single alts d).isSome && s.closed.contains x.var then s else s.use x.var none
  | .ret x => s.use x.var none
  | .inc x _ _ | .dec x _ => s.use x none
  | .jp j ps jc _ _ =>
    let s := { s with joins := true, contracted := s.contracted || jc != {}, jps := s.jps.insert j (ps.map (·.1)) }
    ps.foldl (fun s (p, t) => match s.alias[p]? with
      | some y => { s with closed := s.closed.insert p, defs := s.defs.push (p, t, .var (Operand.of y)) }
      | none => s) s
  | .unreachable => s) s

private def jumps (c : Code) : HashMap JoinId (List (List Var)) := c.fold (fun m c => match c with
  | .jmp j xs => m.insert j (xs.map (·.var) :: m.getD j [])
  | _ => catchall% m) {}

private def entries (c : Code) : List (JoinId × List Var) :=
  let recursive := c.recursiveJps
  c.fold (fun a c => match c with
  | .jp j ps jc _ _ => if jc == {} && !recursive.contains j then (j, ps.map (·.1)) :: a else a
  | _ => catchall% a) []

private def aliases (cl : HashSet Var) (es : List (JoinId × List Var)) (js : HashMap JoinId (List (List Var))) : HashMap Var Var :=
  es.foldl (init := {}) fun m (j, ps) => match js.getD j [] with
    | [] => m
    | site :: rest =>
      if site.length != ps.length || rest.any (·.length != ps.length) then m else
      (ps.zip site).zipIdx.foldl (init := m) fun m ((p, y), i) =>
        if cl.contains y && rest.all (·[i]? == some y) then m.insert p y else m

private def Scan.topo (s : Scan) : Scan := Id.run do
  let idx : HashMap Var Nat := s.defs.zipIdx.foldl (fun m ((x, _, _), i) => m.insert x i) {}
  let mut seen : HashSet Var := {}
  let mut opened : HashSet Var := {}
  let mut out : Array (Var × Place.TL × Expr) := #[]
  for i in [:s.defs.size] do
    let mut stack : List (Nat × Bool) := [(i, false)]
    while true do
      let (k, done) :: rest := stack | break
      stack := rest
      let some (x, t, e) := s.defs[k]? | continue
      if seen.contains x then continue
      if done then
        seen := seen.insert x
        out := out.push (x, t, e)
      else if !opened.contains x then
        opened := opened.insert x
        stack := ((Expr.vars e).filterMap (idx[·]?)).map (·, false) ++ (k, true) :: stack
  return { s with defs := out }

private def scanAll (env : Env) (c : Code) : Scan := Id.run do
  let mut s := scan env {} c
  if !s.joins then return s
  let es := entries c
  if es.isEmpty then return s
  let js := jumps c
  for _ in [:es.length] do
    let a := aliases s.closed es js
    if a.size == s.alias.size then break
    s := scan env { alias := a } c
  return if s.alias.isEmpty then s else s.topo

private def prune (dead : Var → Expr → Bool) (s : Scan) (d : Decl) : Decl :=
  if !s.joins && s.closed.isEmpty then d else
  (LiveParams.prune? dead d s.closed).getD d

private def sites (j : JoinId) (c : Code) : List (List Var) := c.collect fun
  | .jmp j' xs => if j == j' then [xs.map (·.var)] else []
  | _ => []

private def substOf (ps : List (Var × Place.TL)) (xs : List Var) : HashMap Var Var :=
  (ps.zip xs).foldl (fun m ((p, _), x) => m.insert p x) {}

private def addAtSites (j : JoinId) (o : Var) (t : Place.TL) (e : Expr) (ps : List (Var × Place.TL)) (c : Code) : StateM (Nat × Array (Var × Var)) Code :=
  Code.rewriteM (Code.Hooks.toRewrite { jmp := fun _ j' xs => do
    if j != j' then return .jmp j' xs
    let y ← modifyGet fun s => (s.1, (s.1 + 1, s.2.push (s.1, o)))
    return .let y t false (Version.renameExpr (substOf ps (xs.map (·.var))) e) (.jmp j (xs ++ [Operand.of y])) }) () c

private def pushable (env : Env) (cl : HashSet Var) (ps : List (Var × Place.TL)) (k : Code) (j : JoinId) (t : Place.TL) (e : Expr) : Bool :=
  let vs := Expr.vars e
  t.lay == .obj && allocates env e && vs.any (fun v => ps.any (·.1 == v)) &&
    vs.all (fun v => ps.any (·.1 == v) || cl.contains v) &&
    (let ss := sites j k
     !ss.isEmpty && ss.all fun xs => xs.length == ps.length && closedExpr env cl (Version.renameExpr (substOf ps xs) e))

private def pushJp (env : Env) (cl sup : HashSet Var) (j : JoinId) (ps : List (Var × Place.TL)) (k : Code) (loop : Bool) (c : Code) : StateM (Nat × Array (Var × Var)) Code :=
  Code.walkP (ρ := List (Var × Place.TL) × Code) (fun r c fc => match fc with
    | .let y t m e (b', fb) => do
      let (ps, k) := r
      if !loop && !sup.contains y && pushable env cl ps k j t e then
        let k ← addAtSites j y t e ps k
        fb (ps ++ [(y, t)], k)
      else return .jp j ps {} (.let y t m e b') k
    | _ => catchall% pure (.jp j r.1 {} c r.2)) (ps, k) c

private def selfJumps (c : Code) : Array Bool :=
  (Code.walk (ρ := Array Bool × HashMap JoinId Nat) (γ := Array Bool × HashMap JoinId Nat) (fun s _ fc => match fc with
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k s
    | .jp j _ _ body k =>
      let n := s.2.getD j 0
      let i := s.1.size
      let s := body (s.1.push false, s.2)
      k (if s.2.getD j 0 == n then s else (s.1.set! i true, s.2))
    | .cases _ alts d =>
      let s := alts.foldl (fun s a => a.2 s) s
      match d with | some a => a s | none => s
    | .jmp j _ => (s.1, s.2.insert j (s.2.getD j 0 + 1))
    | .ret _ | .unreachable => s) (#[], {}) c).1

private def push (env : Env) (cl sup : HashSet Var) (c : Code) : StateM (Nat × Array (Var × Var)) Code :=
  let loops := selfJumps c
  (Code.rewriteM (m := StateT Nat (StateM (Nat × Array (Var × Var)))) (Code.Hooks.toRewrite { jp := fun _ j ps _ b k => do
    let i ← modifyGet fun i => (i, i + 1)
    let b ← b
    let k ← k
    pushJp env cl sup j ps k (loops.getD i false) b }) () c).run' 0

private structure St where
  taken : HashSet Name
  byKey : HashMap String Name := {}
  keyOf : HashMap Name String := {}
  once1 : HashSet (Name × Var) := {}
  scalar : HashSet Name := {}
  onces : Array Decl := #[]
  log : Array (Name × Var × Name) := #[]
  prior : HashMap Name Decl := {}
  clash : Array Name := #[]
  sites : Nat := 0

private def chainOf (defs : HashMap Var (Place.TL × Expr)) (stop : Var → Option Name) (x : Var) : List (Var × Place.TL × Expr) := Id.run do
  let mut seen : HashSet Var := {}
  let mut todo := [x]
  let mut out : Array (Var × Place.TL × Expr) := #[]
  while true do
    let y :: rest := todo | break
    todo := rest
    if seen.contains y then continue
    seen := seen.insert y
    let some (t, e) := defs[y]? | continue
    match stop y, y == x with
    | some n, false => out := out.push (y, t, .call n [])
    | _, _ =>
      out := out.push (y, t, e)
      todo := Expr.vars e ++ todo
  let byVar : HashMap Var (Var × Place.TL × Expr) := out.foldl (fun m r => m.insert r.1 r) {}
  let mut done : HashSet Var := {}
  let mut res : Array (Var × Place.TL × Expr) := #[]
  let mut stack : List (Var × Bool) := [(x, false)]
  while true do
    let (y, ready) :: rest := stack | break
    stack := rest
    if done.contains y then continue
    let some r := byVar[y]? | continue
    if ready then
      done := done.insert y
      res := res.push r
    else
      stack := (Expr.vars r.2.2).map (·, false) ++ (y, true) :: stack
  return res.toList

private def matched (c : Code) : HashMap Var Nat :=
  Code.walkP (ρ := HashMap Var Nat) (γ := HashMap Var Nat) (fun m _ fc => match fc with
    | .let x _ _ e (_, k) => match e with
      | .proj _ y => match m[y.var]? with
        | some i => (k m).insert x i
        | none => k m
      | _ => catchall% k m
    | .inc _ _ (_, k) | .dec _ (_, k) => k m
    | .jp _ _ _ (_, fb) (_, fk) => (fb m).fold (·.insert ·) (fk m)
    | .cases x alts d =>
      let r := alts.foldl (fun r a => (a.2.2 (m.insert x.var a.1)).fold (·.insert ·) r) {}
      match d with | some (_, f) => (f m).fold (·.insert ·) r | none => r
    | .jmp .. | .ret _ | .unreachable => {}) {} c

private def onceBody (tags : HashMap Var Nat) (chain : List (Var × Place.TL × Expr)) (x : Var) : Code :=
  let ren : HashMap Var Var := chain.foldl (fun m (y, _, _) => m.insert y (m.size + 1)) {}
  chain.foldr (fun (y, t, e) c =>
    let l := Code.let (ren.getD y y) { t with facts := t.facts.semantic } false (Version.renameExpr ren e) c
    match e, tags[y]? with
    | .proj _ z, some i => .cases (z.map fun v => ren.getD v v) [(i, l)] none
    | _, _ => l) (.ret (Operand.of (ren.getD x x)))

private def keyParts (keyOf : HashMap Name String) (c : Code) : Code × List String :=
  Code.walk (ρ := Unit) (γ := Code × List String) (fun _ c fc => match fc with
    | .let x t m e k =>
      let (k, ks) := k ()
      match e with
      | .call n [] => match keyOf[n]? with
        | some s => (.let x t m (.call .anonymous []) k, s :: ks)
        | none => (.let x t m e k, ks)
      | _ => (.let x t m e k, ks)
    | _ => (c, [])) () c

private def onceFor (root : Name) (ret : Place.TL) (body : Code) : StateM St Name := do
  let (b, ks) := keyParts (← get).keyOf body
  let key := ks.foldl (fun a s => a ++ s!"\n{s.length}:{s}") s!"{root}\n{reprStr b}"
  if let some n := (← get).byKey[key]? then return n
  let s ← get
  let tag := Made.closed (hash key)
  let name := tag.name root
  if s.taken.contains name then
    let same := (s.prior[name]?).all fun d => d.ret.beq ret && Code.beqWith (· == ·) Place.TL.beq d.body body
    set { s with byKey := s.byKey.insert key name, keyOf := s.keyOf.insert name key, clash := if same then s.clash else s.clash.push name }
    return name
  set { s with taken := s.taken.insert name, byKey := s.byKey.insert key name, keyOf := s.keyOf.insert name key,
               onces := s.onces.push ({ name, formals := [], ret, body, internal := true, once := true, made := [(root, tag)] }) }
  return name

private def statics (env : Env) (defs : Array (Var × Place.TL × Expr)) : HashSet Var := Id.run do
  let mut lits : HashMap Var UInt64 := {}
  let mut vals : HashMap Var SVal := {}
  let mut iw : HashMap Var Int := {}
  let mut out : HashSet Var := {}
  for (x, t, e) in defs do
    let (e', v) := RC.staticExpr lits vals iw t.key e
    if let some w := RC.intWord env.iop vals iw e then
      iw := iw.insert x w
      if -2 ^ 31 ≤ w && w < 2 ^ 31 then out := out.insert x
    if let some b := RC.litBits e then lits := lits.insert x b
    if let some v := v then vals := vals.insert x v
    if e' matches .lit (.static _) | .lit (.boxed ..) then out := out.insert x
  return out

private def topVars (c : Code) (s : HashSet Var) : HashSet Var :=
  let recursive := c.recursiveJps
  Code.walkP (ρ := HashSet Var) (γ := HashSet Var) (fun s _ fc => match fc with
    | .let x _ _ _ (_, k) => k (s.insert x)
    | .inc _ _ (_, k) | .dec _ (_, k) => k s
    | .jp j _ _ (_, fb) (_, fk) => fk (if recursive.contains j then s else fb s)
    | .cases _ alts d => let s := alts.foldl (fun s a => a.2.2 s) s; (d.map (·.2 s)).getD s
    | .jmp .. | .ret _ | .unreachable => s) s c

private def tagged (bits : Nat) (keys : HashMap Var Ty.Lean) (x : Var) (e : Expr) : Bool :=
  (Check.Facts.natOf { bits } (e.conv?.map fun (c, _) => c.kind (keys.getD x .anyTy)) e).isSome

private structure Choice where
  d : Decl
  body : Code
  s : Scan
  defs : HashMap Var (Place.TL × Expr)
  out : HashSet Var
  top : HashSet Var
  hasFold : Bool
  cps : Array (Var × Var)
  heavy : HashSet Var
  folded : HashSet Var

private def settle (f : Var → Option Expr) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => match f x with
    | some e' => .let x t false e' k
    | none => .let x t ct e k }) () c

private def choose (env : Env) (skip : HashSet (Name × Var)) (fold : HashMap Var Lit) (entry judged : Bool)
    (d : Decl) (s0 : Scan) (supplied : Thunk (HashSet Var)) (nopush : HashSet Var) : Choice := Id.run do
  let (body, cps) := if !s0.joins then (d.body, #[]) else
    let (b, _, cs) := (push env s0.closed (nopush.fold (·.insert ·) supplied.get) d.body).run (Decl.firstVar d, #[])
    (b, cs)
  let untouched := cps.isEmpty && !s0.contracted
  let d := if untouched then d else { d with body }
  let ws := d.wants
  let hasFold := !fold.isEmpty
  let body := if hasFold then Known.simp (settle (fun x => (fold[x]?).map .lit) d.body) else d.body
  let folded : HashSet Var := if !hasFold then {} else
    let pre := if untouched then s0 else scanAll env d.body
    let preDefs : HashMap Var (Place.TL × Expr) := pre.defs.foldl (fun m (x, t, e) => m.insert x (t, e)) {}
    fold.fold (init := {}) fun acc x _ => (chainOf preDefs (fun _ => none) x).foldl (·.insert ·.1) acc
  let s := if untouched && !hasFold then s0 else scanAll env body
  let defs : HashMap Var (Place.TL × Expr) := s.defs.foldl (fun m (x, t, e) => m.insert x (t, e)) {}
  let mut need : HashMap Var Bool := {}
  let mut out : HashSet Var := {}
  let st := statics env s.defs
  let keys := body.keyMap d.params
  let rl : HashSet Var := s.defs.foldl (init := {}) fun rl (x, t, e) =>
    if ws[x]?.any env.relaid || (t.lay == .obj && (Expr.vars e).any rl.contains) then rl.insert x else rl
  let besides := body.usedBesidesRet
  let sup := if untouched && !hasFold then supplied else Thunk.mk fun _ => env.supplied { d with body }
  let top := if entry then topVars body {} else {}
  let wk : HashSet Var := s.defs.foldl (init := {}) fun w (x, _, e) => if works env e || (Expr.vars e).any w.contains then w.insert x else w
  let hv : HashSet Var := s.defs.foldl (init := {}) fun w (x, _, e) => if heavy env e || (Expr.vars e).any w.contains then w.insert x else w
  for (x, t, e) in s.defs.reverse do
    let us := s.uses.getD x []
    let n := us.any fun | none => true | some y => !out.contains y && need.getD y true
    let shared := ((dedup (us.filterMap id)).filter out.contains).length ≥ 2
    need := need.insert x n
    let cell := t.lay == .obj && allocates env e && !(e.conv?.any (·.1.layKind == .box)) || t.lay.isScalar && wk.contains x
    if (n || shared) && cell && !rl.contains x && !st.contains x && !skip.contains (d.name, x) && (judged || !top.contains x && !(tagged env.bits keys x e)) &&
        !(ws[x]?.isSome && besides.contains x) && !s.alias.contains x && !sup.get.contains x then
      out := out.insert x
  return { d, body, s, defs, out, top, hasFold, cps, heavy := hv, folded }

private def unpushed (c : Choice) : HashSet Var :=
  if c.cps.isEmpty then {} else
  let inOnce : HashSet Var := c.out.fold (init := {}) fun a x => (chainOf c.defs (fun _ => none) x).foldl (·.insert ·.1) a
  let kept : HashSet Var := c.cps.foldl (init := {}) fun a (n, o) => if inOnce.contains n then a.insert o else a
  c.cps.foldl (init := {}) fun a (_, o) => if kept.contains o then a else a.insert o

private def decl (env : Env) (skip : HashSet (Name × Var)) (fold : HashMap Var Lit) (entry judged : Bool) (d : Decl) : StateM St Decl := do
  let s0 := scanAll env d.body
  let supplied := Thunk.mk fun _ => env.supplied d
  let c0 := choose env {} {} entry judged d s0 supplied {}
  modify fun s => { s with sites := s.sites + (Code.binders c0.body).length }
  let un := unpushed c0
  let c := if un.isEmpty && fold.isEmpty && !c0.out.any (fun x => skip.contains (d.name, x)) then c0 else
    choose env skip fold entry judged d s0 supplied un
  let dead (s : Scan) (chained : HashSet Var) (x : Var) (e : Expr) : Bool := s.closed.contains x && (chained.contains x || env.skippable e)
  if c.out.isEmpty then return if c.hasFold then prune (dead c.s c.folded) c.s { c.d with body := c.body } else prune (dead s0 {}) s0 d
  let mut to : HashMap Var Name := {}
  let mut chained : HashSet Var := c.folded
  let tags := matched c.body
  let keys := c.body.keyMap c.d.params
  for (x, t, e) in c.s.defs do
    unless c.out.contains x do continue
    let chain := chainOf c.defs (to[·]?) x
    chained := chain.foldl (·.insert ·.1) chained
    let n ← onceFor c.d.origin { key := t.key, ty := t.ty, lay := if t.lay.isScalar then t.lay else .obj } (onceBody tags chain x)
    to := to.insert x n
    modify fun s => { s with log := s.log.push (d.name, x, n), once1 := if c.top.contains x then s.once1.insert (d.name, x) else s.once1, scalar := if tagged env.bits keys x e || t.lay.isScalar && !c.heavy.contains x then s.scalar.insert n else s.scalar }
  let body := settle (fun x => (to[x]?).map (Expr.call · [])) c.body
  return Decl.keepWants (prune (dead c.s chained) c.s { c.d with body }) fun x _ => !to.contains x

def quietFact (f : PassCache.NameFact) : Bool := f.noEffect && f.noPanic

structure Quiet where
  facts : PassCache.Facts.Index
  extOk : PassCache.NameFact → Bool
  defined : HashSet Name
  ok : HashSet Name
  consts : HashSet Name

private def Quiet.analyze (facts : PassCache.Facts.Index) (p : Program) (extOk : PassCache.NameFact → Bool)
    (panics : List Name) : Quiet × HashSet Name :=
  let byName : HashMap Name Decl := p.declMap
  let consts : HashSet Name := p.exts.foldl (init := {}) fun s e => if e.kind matches .const .. | .static .. then s.insert e.name else s
  let rootOk (d : Decl) := (facts.source? d).any fun f => !f.present || f.noEffect
  let roots : HashSet Name := p.decls.foldl (fun s d => if rootOk d then s.insert d.name else s) {}
  let deps := byName.filterMap fun n d => do
    guard (roots.contains n)
    (Version.lets {} d.body).foldM (init := []) fun deps _ e => match e with
      | .call g _ | .prim g _ =>
        if byName.contains g || panics.contains g then some (g :: deps)
        else if consts.contains g || (facts.find? g).any extOk then some deps else none
      | .ap .. => none
      | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .arith ..
      | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .op (.lb _) _ | .reset .. | .reuse .. | .wide .. => some deps
      | .op .. => catchall% none
  let quiet := Graph.greatestClosed (panics.foldl (fun m g => m.insert g []) deps)
  let reports := Graph.reachBack deps panics
  let carriesBuilder (t : Place.TL) :=
    t.key.heads.any (fun h => Ty.Lean.const h == .lbFrameTy) ||
      Ty.any {} { adt := false, sum := false } (· matches .struct .lb ..) t.lay
  let ok := quiet.filter fun n => (byName[n]?).any fun d =>
    (!reports.contains n || (facts.source? d).any (fun f => f.noEffect && !f.div && !f.init)) &&
      !carriesBuilder d.ret && !d.formals.any (carriesBuilder ·.tl)
  ({ facts, extOk, defined := byName.fold (init := {}) fun s n _ => s.insert n, ok, consts }, reports)

def Quiet.of (facts : PassCache.Facts.Index) (p : Program) (extOk : PassCache.NameFact → Bool := quietFact) : Quiet :=
  (Quiet.analyze facts p extOk []).1

def Quiet.callee (q : Quiet) (g : Name) : Bool := if q.defined.contains g then q.ok.contains g else (q.facts.find? g).any q.extOk

def Quiet.constRead (q : Quiet) (g : Name) : Bool := q.consts.contains g

def Quiet.pure (q : Quiet) (g : Name) : Bool := q.callee g || q.constRead g

private def recoverablePanics : List String :=
  [Rt.Row.panicFn, .panicFnBorrowed, .arrayGetPanic, .arraySetPanic].filterMap (·.entry.leanSym)

def envOf (bits : Nat) (facts : PassCache.Facts.Index) (p : Program) (supplied : Decl → HashSet Var) (extOk : PassCache.NameFact → Bool := (·.noEffect)) : Env := Id.run do
  let byName : HashMap Name Decl := p.declMap
  let panics := p.exts.filterMap fun e => do
    let .standard sym := e.kind | none
    guard (!e.foreign && e.voids.isEmpty && !byName.contains e.name && recoverablePanics.contains sym)
    return e.name
  let (q, reports) := Quiet.analyze facts p extOk panics
  let iops := RC.iopsOf p
  let exts := p.extMap
  let tp := Fuse.totalPrims p.exts facts.total
  let silent := Late.silents tp exts byName facts.declMayDiverge
  return {
    bits
    callee := fun g => !panics.contains g && q.callee g
    constRead := fun g => q.constRead g || (q.ok.contains g && byName[g]?.any (·.computedOnce))
    iop := (iops[·]?)
    panics := fun g => reports.contains g || !byName.contains g && !(facts.find? g).any (·.noPanic)
    skippable := fun e => match e with
      | .call g xs => (xs.isEmpty && q.constRead g) || silent.contains g
      | .prim g xs => (xs.isEmpty && q.constRead g) || Late.silentExpr tp exts e
      | .op (.arr o _) _ => Late.silentAOp o
      | _ => catchall% Late.silentExpr tp exts e
    relaid := let held := Ty.heldStructs p.adtMap; (·.holdsStructIn held p.unboxed)
    supplied }

private structure Flow where
  defs : HashMap Var (List (Var × Bool) × List Var) := {}
  callOf : HashMap Var Name := {}
  rets : List Var := []
  calls : Array (Name × List Var) := #[]
  jps : HashMap JoinId (List Var) := {}
  jmps : Array (JoinId × List Var) := #[]
  bare : HashSet Var := {}

private def Flow.bareOf (a : Flow) (xs : List (Var × Place.TL)) : Flow :=
  { a with bare := xs.foldl (fun s (x, t) => if t.lay.holds then s else s.insert x) a.bare }

private def flowOf (ops : Expr → List (Var × Bool) × List Var) (a : Flow) (c : Code) : Flow := c.fold (fun a c => match c with
  | .let x t _ e _ =>
    let a := Flow.bareOf { a with defs := a.defs.insert x (ops e) } [(x, t)]
    match e with | .call g ys => { a with callOf := a.callOf.insert x g, calls := a.calls.push (g, ys.map (·.var)) } | _ => a
  | .jp j ps _ _ _ => Flow.bareOf { a with jps := a.jps.insert j (ps.map (·.1)) } ps
  | .jmp j xs => { a with jmps := a.jmps.push (j, xs.map (·.var)) }
  | .ret x => { a with rets := x.var :: a.rets }
  | .cases .. | .unreachable | .inc .. | .dec .. => a) a

def demanded (p : Program) (sinks : List (Name × List Nat)) (modes : Bool) (inferred : HashMap Name (List (Var × Bool))) : HashSet (Name × Var) := Id.run do
  let ds : HashMap Name Decl := p.declMap
  let exts : HashMap Name ExtFn := p.extMap
  let extOps (en? : Option Unique.Entry) (rs? : Option (List Unique.Own)) (ys : List Var) : List (Var × Bool) × List Var :=
    let sh := match en? with
      | some en =>
        if en.res == .iff || en.res == .oob then
          ((rs?.getD []).zip ys).filterMap fun (r, y) => if r == .target then some (y, false) else none
        else if en.res == .fresh || en.res == .excl || en.res == .shared then []
        else ys.map (·, true)
      | none => ys.map (·, true)
    (sh, ys)
  let ops (e : Expr) : List (Var × Bool) × List Var :=
    let vs := Expr.vars e
    match e with
    | .call g os | .prim g os => if ds.contains g then ([], []) else extOps (exts[g]? >>= Unique.entry?) (exts[g]?.map Unique.roles) (os.map (·.var))
    | .var y => ([(y.var, false)], [y.var])
    | .ctor .. | .mk .. | .vmk .. => ([], vs)
    | .lit .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith ..
    | .natCmp .. | .field .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => (vs.map (·, true), vs)
    | .op o os => extOps (Unique.opEntry? o) (Unique.opRoles o) (os.map (·.var))
  let fl : HashMap Name Flow := p.decls.foldl (init := {}) fun m d =>
    let a := flowOf ops (({} : Flow).bareOf d.params) d.body
    m.insert d.name (a.jmps.foldl (init := a) fun a (j, xs) =>
      ((a.jps.getD j []).zip xs).foldl (fun a (q, x) =>
        let (s, dp) := a.defs.getD q ([], [])
        { a with defs := a.defs.insert q ((x, false) :: s, x :: dp) }) a)
  let ends (g : Name) : List Nat := match ds[g]? with
    | some gd => sinks.foldl (fun acc (s, offs) => if g == s || gd.made.any (·.1 == s) then acc ++ offs else acc) []
    | none => []
  let mut sites : HashMap Name (Array (Name × List Var)) := {}
  let mut work : Array (Name × Var × Bool) := #[]
  for d in p.decls do
    let a := fl.getD d.name {}
    for (_, e) in Version.lets {} d.body do
      let (en?, rs?, ys) := match e with
        | .call g ys | .prim g ys => (exts[g]? >>= Unique.entry?, exts[g]?.map Unique.roles, ys.map Operand.var)
        | .var .. | .ctor .. | .mk .. | .vmk .. | .lit .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith ..
        | .natCmp .. | .field .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => (none, none, [])
        | .op o ys => (Unique.opEntry? o, Unique.opRoles o, ys.map Operand.var)
      if let some rs := rs? then
        if en?.any (fun en => en.res == .iff || en.res == .oob) then
          for (r, y) in rs.zip ys do
            if r == .target then work := work.push (d.name, y, false)
    for (x, deep) in inferred.getD d.name [] do
      work := work.push (d.name, x, deep)
    if modes && (d.rmode.unique || d.rmode.comps.any id) then work := work ++ a.rets.toArray.map (d.name, ·, d.rmode.comps.any id)
    for (g, ys) in a.calls do
      sites := sites.insert g ((sites.getD g #[]).push (d.name, ys))
      for o in ends g do
        if let some y := ys[ys.length - 1 - o]? then work := work.push (d.name, y, true)
      if let some gd := (if modes then ds[g]? else none) then
        for p in gd.formals, y in ys do
          let some m := p.mode | continue
          if m.unique || m.comps.any id then work := work.push (d.name, y, m.comps.any id)
  let mut seen : HashMap (Name × Var) Bool := {}
  while !work.isEmpty do
    let some (f, y, deep) := work.back? | break
    work := work.pop
    if seen[(f, y)]?.any (deep ≤ ·) then continue
    seen := seen.insert (f, y) deep
    let a := fl.getD f {}
    if a.bare.contains y then continue
    let (sh, dp) := a.defs.getD y ([], [])
    work := work ++ (if deep then dp.map (f, ·, true) else sh.map fun (z, b) => (f, z, b)).toArray
    if let some g := a.callOf[y]? then
      work := work ++ ((fl.getD g {}).rets.map (g, ·, deep)).toArray
    if let some fd := ds[f]? then
      if let some i := fd.formals.findIdx? (·.x == y) then
        for (c, ys) in sites.getD f #[] do
          if let some z := ys[i]? then work := work.push (c, z, deep)
  return seen.fold (fun s k _ => s.insert k) {}

abbrev Judge := Array Decl → Array Decl → HashMap Name ConstEval.Verdict

private def plan (env : Env) (taken : HashSet Name) (skipDecl : Name → Bool) (skip : HashSet (Name × Var))
    (fold : HashMap Name (HashMap Var Lit)) (judged : Bool) (p : Program) : List Decl × St :=
  let called := p.entry?.any fun e => p.decls.any fun d => d.body.calls.any (·.1 == e)
  let go : StateM St (List Decl) := p.decls.foldlM (init := []) fun acc d => do
    if d.computedOnce || skipDecl d.name then return d :: acc
    let k := (← get).onces.size
    let d ← decl env skip (fold.getD d.name {}) (p.entry? == some d.name && !called) judged d
    return ((← get).onces.extract k).toList.reverse ++ d :: acc
  let (ds, s) := go.run { taken, prior := p.decls.foldl (fun m d => if d.once then m.insert d.name d else m) {} }
  (ds.reverse, s)

private def logOf (s : St) : Array String := s.log.map (fun (f, x, n) => s!"extract\t{f}\tx_{x}\t{n}")
private structure Rounds where
  skip : HashSet (Name × Var)
  memo : HashMap String ConstEval.Verdict := {}
  fold : HashMap Name (HashMap Var Lit) := {}
  folded : Array ConstEval.Event := #[]
  sites : Nat := 0
  out : Option (Program × Array String × Array ConstEval.Event × HashSet Name × Array Name) := none

private def judgeRound (env : Env) (taken checked : HashSet Name) (judge : Judge) (p : Program) (r : Rounds) : Rounds := Id.run do
  if r.out.isSome then return r
  let (ds, s) := plan env taken (fun _ => false) r.skip r.fold true p
  let key (n : Name) := s.keyOf.getD n ""
  let fresh := s.onces.filter fun o => !r.memo.contains (key o.name)
  let v := judge s.onces fresh
  let memo := fresh.foldl (fun memo o => memo.insert (key o.name) (v.getD o.name {})) r.memo
  let verdict (n : Name) : ConstEval.Verdict := memo.getD (key n) {}
  let event (o : Decl) : Option ConstEval.Event :=
    (verdict o.name).attempt.map fun attempt => { name := o.name, attempt }
  let repeated : HashSet Name := s.log.foldl (fun acc (f, x, n) => if s.once1.contains (f, x) then acc else acc.insert n) {}
  let drop : HashSet Name := s.onces.foldl (fun acc o =>
    let v := verdict o.name
    if v.drop || (v.baked.isNone && !repeated.contains o.name) || (s.scalar.contains o.name && v.literal.isNone) then
      acc.insert o.name
    else acc) {}
  let rejected := s.log.filter fun (f, _, n) =>
    drop.contains n || checked.contains f && (verdict n).baked.isNone && (p.decl? n).all (·.baked.isNone)
  if rejected.isEmpty then
    let kept : HashMap Name (Option Baked) := s.onces.foldl (fun m o => m.insert o.name (verdict o.name).baked) {}
    let ds := ds.map fun d => match kept[d.name]? with
      | some b => { d with baked := b }
      | none => d
    let events := r.folded ++ s.onces.filterMap event
    return { r with memo, sites := s.sites, out := some (p.withDecls ds, logOf s, events, s.onces.foldl (·.insert ·.name) {}, s.clash) }
  let imm : HashMap Name Lit := s.onces.foldl (fun m o => match (verdict o.name).literal with | some n => m.insert o.name n | none => m) {}
  return { r with
    memo
    sites := s.sites
    folded := r.folded ++ s.onces.filterMap fun o => if imm.contains o.name then event o else none
    fold := s.log.foldl (fun acc (f, x, n) => match imm[n]? with
      | some v => acc.alter f fun vs => some ((vs.getD {}).insert x v)
      | none => acc) r.fold
    skip := rejected.foldl (fun acc (f, x, _) => acc.insert (f, x)) r.skip }

def program (bits : Nat) (facts : PassCache.Facts.Index) (p : Program) (judge? : Option Judge := none) (sinks : List (Name × List Nat) := []) (modes : Bool := true)
    (inferred : HashMap Name (List (Var × Bool)) := {}) (supplied : Decl → HashSet Var := fun _ => {}) :
    Program × Array String × Array ConstEval.Event × HashSet Name × Array Name :=
  let env := envOf bits facts p supplied
  let skip := demanded p sinks modes inferred
  let taken := Fresh.used p
  let copies := p.extMap.filterMap fun _ e => e.copy.filter p.declMap.contains
  let checked := Unique.checkedFns p fun body => body.collect fun
    | .let _ _ _ (.call g _) _ => [g]
    | .let _ _ _ (.prim g _) _ => copies[g]?.toList
    | _ => catchall% []
  match judge? with
  | none => let (ds, s) := plan env taken checked.contains skip {} false p; (p.withDecls ds, logOf s, #[], {}, s.clash)
  | some judge =>
    let unjudged (r : Rounds) := let (ds, s) := plan env taken checked.contains r.skip r.fold true p; (p.withDecls ds, logOf s, #[], {}, s.clash)
    let step := judgeRound env taken checked judge p
    let r := Fix.shrink (fun r => if r.out.isSome then 0 else 1 + (r.sites + skip.size - r.skip.size)) step (step { skip })
    match r.out with
    | some o => o
    | none => unjudged r

end Hpl.Extract
