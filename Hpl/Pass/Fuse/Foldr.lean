module

public import Hpl.Pass.Acc
import Hpl.Front.Prim
import Hpl.Spec.Fuse
public import Hpl.Pass.Fuse.Pred
import Hpl.Pass.Fuse.Clean
import Gear.Dedup
open Gear

public section

namespace Hpl.Fuse.Foldr

open Std (HashMap HashSet)

structure Back where
  asP : Nat
  iP : Nat
  stopP : Nat
  bP : Nat
  x : Var
  lets : List (Var × Place.TL × Expr)
  y : Var
  o : Acc.Action

private def tail : Code → Option (List (Var × Place.TL × Expr) × Lean.Name × List Operand)
  | .let x t _ e k => match e, k with
    | .call g ys, .ret r => if r.var == x then some ([], g, ys) else none
    | _, _ => (tail k).map fun (ls, g, ys) => ((x, t, e) :: ls, g, ys)
  | _ => none

def back? (acts : List Acc.Action) (tp : HashSet Lean.Name) (d : Decl) : Option Back := do
  let .let c _ _ (.prim eqf [i, stop]) (.cases c' alts none) := d.body | none
  guard (c'.var == c && Prim.numOp? .usize eqf == some .decEq && alts.length == 2)
  let .ret b ← alts.lookup 1 | none
  let body ← alts.lookup 0
  let (ls, g, ys) ← tail body
  guard (g == d.name && ys.length == d.formals.length)
  let ps := d.formals.map (·.x)
  let iP ← ps.idxOf? i.var
  let stopP ← ps.idxOf? stop.var
  let bP ← ps.idxOf? b.var
  let defs : HashMap Var Expr := ls.foldl (fun m (x, _, e) => m.insert x e) {}
  let i' := (← ys[iP]?).var
  let .prim subf [i0, one] ← defs[i']? | none
  guard (Prim.numOp? .usize subf == some .sub && i0.var == i.var)
  guard (defs[one.var]? matches some (.lit (.int .usize 1)))
  let (x, (_, as, j)) ← ls.findSome? fun (x, _, e) => (isUget e).map (x, ·)
  guard (j == i')
  let asP ← ps.idxOf? as
  guard ([iP, stopP, bP, asP].eraseDups.length == 4)
  guard ((ys[stopP]?).map (·.var) == some stop.var)
  for q in List.range ps.length do
    unless q == iP || q == bP do guard ((ys[q]?).map (·.var) == ps[q]?)
  let b' := (← ys[bP]?).var
  let .prim mul [p, q] ← defs[b']? | none
  let o ← acts.find? fun o => o.mul == mul
  guard (o.monoid.lay == (← d.params[bP]?).2.lay)
  let y ← if q.var == b.var && p.var != b.var then some p.var else if o.comm && p.var == b.var && q.var != b.var then some q.var else none
  let step := ls.filter fun (v, _, _) => v != one.var && v != i' && v != x && v != b'
  let extras := (ps.zipIdx.filter fun (_, q) => q != asP && q != iP && q != stopP && q != bP).map (·.1)
  let bound := x :: step.map (·.1) ++ extras
  for (_, _, e) in step do
    guard (totalExpr tp e)
    guard ((Expr.vars e).all bound.contains)
  guard (bound.contains y)
  return { asP, iP, stopP, bP, x, lets := step, y, o }

def fwd (d : Decl) (bk : Back) (lty : Place.TL) (elem : Ty.Lean) (name : Lean.Name) : Decl :=
  let b0 := Decl.firstVar d
  let (l, acc, h, t, acc', r) := (b0, b0 + 1, b0 + 2, b0 + 3, b0 + 4, b0 + 5)
  let extras := (d.formals.zipIdx).filter (fun (_, q) => q != bk.asP && q != bk.iP && q != bk.stopP && q != bk.bP) |>.map (·.1)
  let accTL := bk.o.monoid
  let hd : Place.TL := .stated elem .obj
  let cons := Code.let h hd false (.proj (.obj 0) (Operand.of l)) <|
    .let t lty false (.proj (.obj 1) (Operand.of l)) <|
    .let bk.x hd false (.var (Operand.of h)) <|
    bk.lets.foldr (fun (v, tl, e) k => .let v tl false e k) <|
    .let acc' accTL false (.prim bk.o.mul [Operand.of acc, Operand.of bk.y]) <|
    .let r (d.ret.produced d.ret.lay) false (.call name ([Operand.of t, Operand.of acc'] ++ extras.map (Operand.of ·.x))) (.ret (Operand.of r))
  { d with name, made := (d.name, .forwardList) :: d.made, formals := [{ x := l, tl := lty }, { x := acc, tl := accTL }] ++ extras, shapes := [],
           body := .cases (Operand.of l) [(0, .ret (Operand.of acc)), (1, cons)] none }

structure Gen where
  asP : Nat
  iP : Nat
  stopP : Nat
  bP : Nat
  i' : Var
  as : Var
  bad : List Var

def gen? (d : Decl) : Option Gen := do
  let .let c _ _ (.prim eqf [i, stop]) (.cases c' alts none) := d.body | none
  guard (c'.var == c && Prim.numOp? .usize eqf == some .decEq && alts.length == 2)
  let .ret b ← alts.lookup 1 | none
  let body ← alts.lookup 0
  let ps := d.formals.map (·.x)
  let iP ← ps.idxOf? i.var
  let stopP ← ps.idxOf? stop.var
  let bP ← ps.idxOf? b.var
  let defs := Version.lets {} body
  let i' ← defs.toList.findSome? fun (v, e) => match e with
    | .prim f [a, o] => if Prim.numOp? .usize f == some .sub && a.var == i.var && defs[o.var]? matches some (.lit (.int .usize 1)) then some v else none
    | _ => none
  let as ← defs.toList.findSome? fun (_, e) => (isUget e).bind fun (_, a, j) => if j == i' then some a else none
  let asP ← ps.idxOf? as
  guard ([iP, stopP, bP, asP].eraseDups.length == 4)
  return { asP, iP, stopP, bP, i', as, bad := [as, i.var, stop.var, i'] }

private def stepOf (self : Lean.Name) (ps : List Var) (g : Gen) (h : Var) (c : Code) : Option Code := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let v t ct e (k0, k) => do
    let bad (e : Expr) := (Expr.vars e).any g.bad.contains
    if v == g.i' then return ← k ()
    if let some (_, a, j) := isUget e then
      if a == g.as && j == g.i' then
        guard (t.lay == .obj)
        return .let v t ct (.var (Operand.of h)) (← k ())
    if let .call f ys := e then
      if f == self then
        let .ret r := k0 | none
        guard (r.var == v && ys.length == ps.length)
        for (y, q) in ys.zipIdx do
          if q == g.asP then guard (y.var == g.as)
          else if q == g.iP then guard (y.var == g.i')
          else if q != g.bP then guard (some y.var == ps[q]?)
        let b' ← ys[g.bP]?
        guard (!g.bad.contains b'.var)
        return .ret b'
    guard (!bad e)
    return .let v t ct e (← k ())
  | .jp j qs jc (_, b) (_, k) => return .jp j qs jc (← b ()) (← k ())
  | .jmp j ys => do guard (!ys.any (g.bad.contains ·.var)); return .jmp j ys
  | .cases s alts dflt => do
    guard (!g.bad.contains s.var)
    return .cases s (← alts.mapM fun (n, _, a) => return (n, ← a ())) (← dflt.mapM (·.2 ()))
  | .unreachable => some .unreachable
  | .ret _ | .inc .. | .dec .. => none) () c

structure Site where
  lits : List (Var × Place.TL × Lit)
  tn : Lean.Name
  lty : Place.TL
  elem : Ty.Lean
  aty : Place.TL
  empty : Expr
  cap : Option Var
  size : Expr
  arr : Var
  off : Expr
  sz : Var

def bounded (d : Decl) (g : Gen) (s : Site) (name : Lean.Name) : Option Decl := do
  let v0 := Decl.firstVar d
  let (l, init, h, t, z, c, r1, n0, e, a, sz, i, r2) :=
    (v0, v0 + 1, v0 + 2, v0 + 3, v0 + 4, v0 + 5, v0 + 6, v0 + 7, v0 + 8, v0 + 9, v0 + 10, v0 + 11, v0 + 12)
  let jn := Code.maxJoin d.body + 1
  let .let done _ _ _ (.cases _ alts _) := d.body | none
  let body ← alts.lookup 0
  let ps := d.formals.map (·.x)
  let step ← stepOf d.name ps g h body
  let step := if Version.mentions done step then Code.let done .bool false (.lit (.bool false)) step else step
  let (b, bTL) ← d.params[g.bP]?
  let extras := (d.formals.zipIdx).filter (fun (_, q) => q != g.asP && q != g.iP && q != g.stopP && q != g.bP) |>.map (·.1)
  let usz : Place.TL := .usize
  let natTL : Place.TL := Place.TL.nat
  let fargs := (List.range ps.length).map fun q =>
    if q == g.asP then Operand.of a else if q == g.iP then Operand.of i else if q == g.stopP then Operand.of z
    else if q == g.bP then Operand.of init else Operand.of (ps[q]?.getD 0)
  guard (s.lits.all (fun (_, _, l) => l matches .int .. | .nat .. | .erased))
  let lits := s.lits.zipIdx.map fun ((v, tl, lt), k) => (v, v0 + 13 + k, tl, lt)
  let ren : HashMap Var Operand := lits.foldl (fun m (v, w, _, _) => m.insert v (Operand.of w)) {}
  let fb := lits.foldr (fun (_, w, tl, lt) k => Code.let w tl false (.lit lt) k) <|
    .let n0 natTL false (.lit (.nat 0)) <|
    .let e (.stated s.aty.key .obj) false (Version.substExpr (match s.cap with | some cv => ren.insert cv (Operand.of n0) | none => ren) s.empty) <|
    .let a (.stated s.aty.key .obj) false (.call s.tn [Operand.of t, Operand.of e]) <|
    .let sz natTL false (Version.substExpr (ren.insert s.arr (Operand.of a)) s.size) <|
    .let i usz false (Version.substExpr (ren.insert s.sz (Operand.of sz)) s.off) <|
    .let r2 bTL false (.call d.name fargs) (.jmp jn [Operand.of r2])
  let rec_ := Code.let r1 bTL false (.call name ([Operand.of t, Operand.of init] ++ extras.map (Operand.of ·.x))) (.jmp jn [Operand.of r1])
  let cons := Code.let h (.stated s.elem .obj) false (.proj (.obj 0) (Operand.of l)) <|
    .let t s.lty false (.proj (.obj 1) (Operand.of l)) <|
    .jp jn [(b, bTL)] {} step <|
    .let c (.bool) false (.op (.fuse .stackLow) []) <|
    .cases (Operand.of c) [(1, .let z usz false (.lit (.int .usize 0)) fb), (0, rec_)] none
  let body := Code.cases (Operand.of l) [(0, .ret (Operand.of init)), (1, cons)] none
  return { name, made := (d.name, .bounded) :: d.made, tvars := d.tvars, formals := [{ x := l, tl := s.lty }, { x := init, tl := bTL }] ++ extras, retHead := d.retHead, ret := d.ret, body, internal := d.internal }

private def projOf (e : Option Expr) (k : Nat) (xs : Var) : Bool :=
  match e with
  | some (.proj (.obj j) z) => j == k && z.var == xs
  | _ => false

private def pushLoop? (d : Decl) : Option (Place.TL × Place.TL) := do
  let [(xs, lty), (acc, aty)] := d.params | none
  let .cases xs' alts none := d.body | none
  guard (xs'.var == xs && alts.length == 2)
  let .ret a ← alts.lookup 0 | none
  guard (a.var == acc)
  let cons ← alts.lookup 1
  let (ls, g, ys) ← tail cons
  guard (g == d.name)
  let defs : HashMap Var Expr := ls.foldl (fun m (x, _, e) => m.insert x e) {}
  let [t, acc'] := ys.map (·.var) | none
  let (_, a', v) ← isPush (← defs[acc']?)
  guard (a' == acc)
  guard (projOf defs[v]? 0 xs && projOf defs[t]? 1 xs)
  for (x, _, e) in ls do
    unless x == t || x == acc' || x == v do
      unless e matches .lit _ do none
  return (lty, aty)

structure St where
  used : HashSet Lean.Name
  made : HashMap Lean.Name Lean.Name := {}
  madeB : HashMap (Lean.Name × Lean.Name) Lean.Name := {}
  out : Array Decl := #[]
  log : Array Event := #[]
  next : Var

abbrev M := StateM St

def lookN (defs : HashMap Var (Place.TL × Expr)) : Nat → Var → Option Expr
  | 0, _ => none
  | n + 1, x => match defs[x]? with
    | some (_, .var y) => lookN defs n y.var
    | some (_, e) => some e
    | none => none

def look (defs : HashMap Var (Place.TL × Expr)) (x : Var) : Option Expr := lookN defs (defs.size + 1) x

def litOf (defs : HashMap Var (Place.TL × Expr)) (v : Var) : Option (Var × Place.TL × Lit) := do
  let .lit lt ← look defs v | none
  let (t, _) ← defs[v]?
  return (v, { ty := t.ty, lay := t.lay, key := t.key }, lt)

private def fresh : M Var := modifyGet fun s => (s.next, { s with next := s.next + 1 })

def tryGuard (acts : List Acc.Action) (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (caller : Lean.Name) (defs : HashMap Var (Place.TL × Expr)) (s : Operand) (alts : List (Nat × Code)) (dflt : Option Code) : M (Option Code) := do
  let some (.prim ltf [z, sz]) := look defs s.var | return none
  unless Prim.numOp? .nat ltf == some .decLt && dflt.isNone && alts.length == 2 do return none
  unless look defs z.var matches some (.lit (.nat 0)) do return none
  let some (_, a, false) := (look defs sz.var).bind isSize | return none
  let some (.call tn [l, e]) := look defs a | return none
  let some td := decls[tn]? | return none
  let some (lty, aty) := pushLoop? td | return none
  let some (xs, _) := td.params.head? | return none
  let some elem := headKey? lty.key xs td.body | return none
  unless ((look defs e.var).bind isEmpty).isSome do return none
  let some (.ret b0) := alts.lookup 0 | return none
  let some body := alts.lookup 1 | return none
  let some (ls, fn, ys) := tail body | return none
  unless ls.all (fun (_, _, e) => totalExpr tp e) do return none
  let some fd := decls[fn]? | return none
  let some (bP, asP, stopP, iP) := (back? acts tp fd).map (fun bk => (bk.bP, bk.asP, bk.stopP, bk.iP)) <|> (gen? fd).map (fun g => (g.bP, g.asP, g.stopP, g.iP)) | return none
  let defs' := ls.foldl (fun m (x, t, e) => m.insert x (t, e)) defs
  unless (ys[asP]?).map (·.var) == some a do return none
  unless (ys[bP]?).map (·.var) == some b0.var do return none
  unless ((ys[stopP]?).bind (look defs' ·.var)) matches some (.lit (.int .usize 0)) do return none
  let some (offE@(.prim off [sz'])) := (ys[iP]?).bind (look defs' ·.var) | return none
  unless Prim.convOp? off == some (.nat, .usize) && sz'.var == sz.var do return none
  let extras := ((ys.zipIdx).filter fun (_, q) => q != asP && q != iP && q != stopP && q != bP).map (·.1)
  let some (_, rTL) := fd.params[bP]? | return none
  if let some bk := back? acts tp fd then
    let gn ← match (← get).made[fn]? with
      | some g => pure g
      | none => do
        let g := Fresh.pick (← get).used (Made.forwardList.name fn)
        modify fun st => { st with used := st.used.insert g, made := st.made.insert fn g, out := st.out.push (fwd fd bk lty elem g) }
        pure g
    let (one, u, r) := (← fresh, ← fresh, ← fresh)
    let msg := Event.forward caller fn tn bk.o.mul
    modify fun st => { st with log := st.log.push msg }
    return some (ls.foldr (fun (v, tl, e) k => .let v tl false e k) <|
      .let one bk.o.monoid false (.lit bk.o.one) <|
      .let u rTL false (.call gn ([l, Operand.of one] ++ extras)) <|
      .let r rTL false (.prim bk.o.mul [Operand.of u, b0]) (.ret (Operand.of r)))
  let some g := gen? fd | return none
  let some emptyE := look defs e.var | return none
  let some sizeE := look defs sz.var | return none
  let caps := (Expr.vars emptyE).filter fun v => (litOf defs v).isNone
  unless caps.length ≤ 1 do return none
  let some lits := (dedup ((Expr.vars emptyE).filter (!caps.contains ·) ++ (Expr.vars sizeE).filter (· != a) ++ (Expr.vars offE).filter (· != sz.var))).mapM (litOf defs) | return none
  let site : Site := { lits, tn, lty, elem, aty, empty := emptyE, cap := caps.head?, size := sizeE, arr := a, off := offE, sz := sz.var }
  let gn ← match (← get).madeB[(fn, tn)]? with
    | some gn => pure (some gn)
    | none => do
      let gn := Fresh.pick (← get).used (Made.bounded.name fn)
      match bounded fd g site gn with
      | some gd =>
        modify fun st => { st with used := st.used.insert gn, madeB := st.madeB.insert (fn, tn) gn, out := st.out.push gd }
        pure (some gn)
      | none => pure none
  let some gn := gn | return none
  let r ← fresh
  let msg := Event.bounded caller fn tn
  modify fun st => { st with log := st.log.push msg }
  return some (ls.foldr (fun (v, tl, e) k => .let v tl false e k) <|
    .let r rTL false (.call gn ([l, b0] ++ extras)) (.ret (Operand.of r)))

def rw (acts : List Acc.Action) (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (caller : Lean.Name) (defs : HashMap Var (Place.TL × Expr)) (c : Code) : M Code :=
  Code.rewriteM
    { scope := { letK := fun defs x t e => defs.insert x (t, e) }
      node := fun defs c f => match c with
        | .cases s alts dflt => do
          match ← tryGuard acts tp decls caller defs s alts dflt with
          | some c' => return c'
          | none => Code.F.embed <$> f.seq
        | _ => catchall% (Code.F.embed <$> f.seq) } defs c

def walkOk (tp : HashSet Lean.Name) (self : Lean.Name) (pP : Nat) (xs : Var) (tails : HashSet Var) : Code → Bool
  | .let x _ _ e k => match e with
    | .proj (.obj 1) y => walkOk tp self pP xs (if y.var == xs then tails.insert x else tails) k
    | .call g ys => g == self && (ys[pP]?).any (tails.contains ·.var) && walkOk tp self pP xs tails k
    | e => catchall% (totalExpr tp e && walkOk tp self pP xs tails k)
  | .ret _ => true
  | _ => catchall% false

def walks (tp : HashSet Lean.Name) (d : Decl) : Bool :=
  match d.body with
  | .cases xs alts none =>
    match d.formals.findIdx? (·.x == xs.var) with
    | some pP => alts.all fun (_, c) => walkOk tp d.name pP xs.var {} c
    | none => false
  | _ => false

def step (acts : List Acc.Action) (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (dead : Expr → Bool) (acc : Array Decl × St) (d : Decl) : Array Decl × St :=
  let (b, st) := (rw acts tp decls d.name {} d.body).run { acc.2 with next := Decl.firstVar d }
  (acc.1.push (if st.log.size == acc.2.log.size then d else tidy tp { d with body := (Code.dce (fun _ e => dead e) b).1 }), st)

def dead (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (total : Lean.Name → Bool) (e : Expr) : Bool :=
  totalExpr tp e || (match e with | .call g _ => total g || (decls[g]?).any (walks tp) | _ => false)

def program (word : Nat) (exts : List ExtFn) (total : Lean.Name → Bool) (p : Program) : Program × Array Event :=
  let acts := Acc.late word
  let tp := totalPrims (p.addExtDefaults exts).exts total
  let decls := p.declMap
  let (out, st) := p.decls.foldl (step acts tp decls (dead tp decls total)) (#[], { used := Fresh.used p, next := 0 })
  (p.withDecls (out.toList ++ st.out.toList), st.log)

end Hpl.Fuse.Foldr
