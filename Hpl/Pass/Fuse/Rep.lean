module

public import Hpl.Pass.Fuse.Pred
public import Hpl.Spec.Place
import Hpl.Pass.LiveParams
import Hpl.Front.PrimSym
import Hpl.Base.InlineLimit
import Hpl.Pass.PlaceSub
import Hpl.Spec.Fuse
import Hpl.Pass.Fuse.Clean
import Hpl.Pass.Fuse.Walk
import Hpl.Front.WalkP
import Gear.Fresh
open Gear

public section

namespace Hpl.Fuse

open Std (HashMap HashSet)
def sizeTest (c : Code) : Option ((Code → Code) × Operand × Operand × Operand × Code) := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let x t ct (.lit .erased) (_, k) => (k ()).map fun (pre, a, i, r, k') => ((fun c => .let x t ct (.lit .erased) (pre c)), a, i, r, k')
  | .let s _ _ (.prim `Array.size [_, a]) (.let t _ _ (.prim `Nat.decLt [i, s']) (.cases t' alts none), _) =>
    match alts.lookup 0, alts.lookup 1 with
    | some (.ret r), some k =>
      if s == s'.var && t == t'.var && !Version.mentions s k && !Version.mentions t k then some (id, a, i, r, k) else none
    | _, _ => none
  | _ => catchall% none) () c

def addArg (f f' : Lean.Name) (n : Var) (c : Code) : Code := Code.walkP (ρ := Unit) (fun _ c fc => match fc with
  | .let x t ct e (_, k) => match e with
    | .call g ys => if g == f then .let x t ct (.call f' (ys ++ [Operand.of n])) (k ()) else .let x t ct (.call g ys) (k ())
    | _ => .let x t ct e (k ())
  | .jp j ps jc (_, b) (_, k) => .jp j ps jc (b ()) (k ())
  | .cases x alts d => .cases x (alts.map fun p => (p.1, p.2.2 ())) (match d with | some (_, c) => some (c ()) | none => none)
  | .inc x m (_, k) => .inc x m (k ())
  | .dec x (_, k) => .dec x (k ())
  | .jmp .. | .ret _ | .unreachable => c) () c

def sameArgs (f : Lean.Name) (aP bP : Nat) (a b : Var) (c : Code) : Bool := !Code.any (fun c => match c with
  | .let _ _ _ (.call g ys) _ => g == f && !((ys[aP]?).map (·.var) == some a && (ys[bP]?).map (·.var) == some b)
  | _ => catchall% false) c

def hoistSizes (ln : Lean.Name) (d : Decl) : Option (Decl × Decl) := do
  let (pre1, a, i, r, k1) ← sizeTest d.body
  let (pre2, b, i2, r2, k2) ← sizeTest k1
  let ps := d.formals.map (·.x)
  let aP ← ps.idxOf? a.var
  let bP ← ps.idxOf? b.var
  guard (i.var == i2.var && r.var == r2.var && a.var != b.var)
  guard (sameArgs d.name aP bP a.var b.var d.body)
  let base := Decl.firstVar d
  let (s1, s2, t, n, r', t', e) := (base, base + 1, base + 2, base + 3, base + 4, base + 5, base + 6)
  let j := d.firstJoin
  let lbody := pre1 (.let t' (.cmp) false (.prim `Nat.decLt [i, Operand.of n]) (.cases (Operand.of t') [(0, .ret r), (1, pre2 (addArg d.name ln n k2))] none))
  let wbody := .jp j [(n, Place.TL.nat)] {} (.let r' (d.ret.produced d.ret.lay) false (.call ln ((ps ++ [n]).map Operand.of)) (.ret (Operand.of r')))
    (.let e (.erased) false (.lit .erased) (.let s1 Place.TL.nat false (.prim `Array.size [Operand.of e, a]) (.let s2 Place.TL.nat false (.prim `Array.size [Operand.of e, b])
      (.let t (.cmp) false (.prim `Nat.decLt [Operand.of s1, Operand.of s2]) (.cases (Operand.of t) [(1, .jmp j [Operand.of s1]), (0, .jmp j [Operand.of s2])] none)))))
  let loop := { d with name := ln, formals := d.formals ++ [{ x := n, tl := .natParam, borrowed := true }], body := lbody }
  let wrap := { d with body := wbody }
  return (wrap, loop)

structure FSt where
  decls : HashMap Lean.Name Decl
  exts : HashMap Lean.Name ExtFn := {}
  added : Array Decl := #[]
  binders : HashMap Var Place.TL := {}
  nextF : Nat := 0
  log : Array Event := #[]
  drop : HashSet Var := {}
  nextV : Var := 0
  total : HashSet Lean.Name := {}
  tp : HashSet Lean.Name := {}
  lb : Bool := false
  native : Bool := true
  cnt : Bool := false
  rng : Bool := false
  sized : Array Lean.Name := #[]
  used : HashSet Lean.Name := {}
  types : Place.Types := { data := [] }
  rep : Bool := false
  callerTys : HashMap Var Place.TL := {}
  callerJps : Thunk (HashMap JoinId (List (Var × Place.TL))) := Thunk.pure {}

abbrev FM := StateM FSt

def viaPieces (decls : HashMap Lean.Name Decl) (used : HashSet Lean.Name) (pd : Decl) (c : Cons) (sfx : Made) :
    Nat → List (Lean.Name × Nat × Decl) × HashSet Lean.Name
  | 0 => ([], used)
  | depth + 1 =>
    (Version.lets {} pd.body).fold (init := ([], used)) fun (vs, u) _ e => match e with
      | .call q _ => if q == pd.name || vs.any (·.1 == q) then (vs, u) else
        match decls[q]? with
        | some qd =>
          let qn := Fresh.pick u (sfx.name q)
          let (inner, u') := viaPieces decls (u.insert qn) qd c sfx depth
          let via : HashMap Lean.Name (Lean.Name × Nat) := inner.foldl (fun m (q, i, qd') => m.insert q (qd'.name, i)) {}
          let called (d : Decl) := (Version.lets {} d.body).fold (init := ({} : HashSet Lean.Name)) fun s _ e => match e with | .call g _ => s.insert g | _ => s
          ((List.range qd.params.length).findSome? fun i =>
            match fuse qd [] {} {} c qn 0 via (some i) with | .ok (qd', _) => some (q, i, { qd' with made := (q, sfx) :: qd.made }) | .error _ => none).elim (vs, u)
            (fun v => (v :: (inner.filter fun (_, _, d) => (called v.2.2).contains d.name) ++ vs, u'.insert qn))
        | none => (vs, u)
      | _ => (vs, u)

private def reread (y x : Var) : Expr → Expr
  | .prim f xs => .prim f (xs.map fun v => if v.var == y then { v with var := x } else v)
  | e => e

def FSt.consumerInstance? (fs : FSt) (d : Decl) (result : Var) (xs : List Operand) : Option Decl := do
  let direct := d.params.any (·.2.key.openVar)
  let (ps, r) ← if direct then some d.keySig else do
    let (n, .lib) :: _ := d.made | none
    let e ← fs.exts[n]?
    guard (e.copy == some d.name)
    e.keys
  guard (ps.length == d.formals.length && ps.any Ty.Lean.openVar)
  let args ← xs.mapM fun x => do
    guard x.cast.isNone
    return (← fs.binders[x.var]?).key
  let expected := (← fs.binders[result]?).key
  let ts ← Ty.Lean.substitution? ps r (args.map some) none true
  let atKey (t : Place.TL) (k : Ty.Lean) : Option Place.TL := do
    if !k.openVar then return t
    let key := k.inst ts
    guard (key.explicit && !key.openVar && !key.anyHead && t.key != .erasedTy)
    return t.withKey (← (t.key.inst ts).mergeEvidence? key)
  let formals ← ((d.formals.zip ps).zip args).mapM fun ((p, k), a) => do
    let u ← atKey p.tl k
    guard ((u.key.mergeEvidence? a).isSome)
    return { p with tl := u }
  let ret ← atKey d.ret r
  guard ((ret.key.mergeEvidence? expected).isSome)
  return { d with formals, ret, body := if direct then d.body.instKeys ts else d.body }

private def onlyInput (defs : HashMap Var Expr) (uses : HashMap Var Nat) (y st : Var) (direct : Bool) : Bool :=
  if direct then uses.getD y 0 == 1 else
  uses.getD st 0 == 1 && uses.getD y 0 == 2 && match defs[st]? with
    | some e@(.prim _ _) => match isSize e with
      | some (_, a, true) => a == y
      | _ => match e with
        | .prim g [s] => Prim.convOp? g == some (.nat, .usize) && uses.getD s.var 0 == 1 && match defs[s.var]?.bind isSize with
          | some (_, a, false) => a == y
          | _ => false
        | _ => false
    | _ => false

private def pushed (defs : HashMap Var Expr) (uses : HashMap Var Nat) (fam : Nat) :
    Nat → Var → List Operand → Option (List Operand)
  | 0, _, _ => none
  | fuel + 1, x, vs => do
    let e ← defs[x]?
    if isEmpty e == some fam then return vs
    let (f, a, _) ← isPush e
    guard (f == fam && (uses.getD a 0 == 1 || defs[a]?.bind isEmpty == some fam))
    pushed defs uses fam fuel a ((← emitVal false e) :: vs)

private def emitAll (c : Cons) : List Operand → List Var → M Code
  | [], st => fin c st
  | v :: vs, st => emitOp c st v (emitAll c vs)

private def linearResult : Code → Option (List (Var × Place.TL × Bool × Expr) × Expr)
  | .let _ _ _ (.call ..) _ => none
  | .let x t ct e k => do
    let (ls, v) ← linearResult k
    return ((x, t, ct, e) :: ls, v)
  | .ret v => some ([], .var v)
  | _ => catchall% none

private def foldPushes (fs : FSt) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (r : Var)
    (cd : Decl) (xs : List Operand) (p : Nat) (y : Var) (fam : Nat) :
    Option (Nat × List (Var × Place.TL × Bool × Expr) × Expr) := do
  guard (xs.length == cd.formals.length && xs.all (·.cast.isNone))
  let vs ← pushed defs uses fam Inline.loopMax y []
  guard (vs.length * cd.body.nodeCount ≤ Inline.loopMax)
  let t ← fs.binders[r]?
  let ks ← cd.keyArgs? fs.binders xs t.key
  let ts := fs.types.targs false cd.tvars (cd.formals.map (·.tl.ty)) cd.ret.ty (xs.map fun a => fs.binders[a.var]?.map (·.ty)) t.ty
  let cd := { cd with body := (cd.body.instTy ts).instKeys ks }
  let .ok c := consumer? fs.tp fs.total true cd p | none
  guard (c.reads.all (· == fam) && isLit0 defs (← xs[c.iP]?).var)
  let stop := (← xs[c.stopP]?).var
  guard (onlyInput defs uses y stop (c.stopP == p))
  guard (c.stopP == p || defs[stop]?.any (totalExpr fs.tp))
  let st ← c.state.mapM fun q => xs[q]?.map (·.var)
  let .ok (body, out) := (emitAll c vs st).run { next := fs.nextV, nextJ := 0 } | none
  let (ls, v) ← linearResult (clean fs.tp (inlineJps body))
  return (out.next, ls, v)

def tryFuse (caller : Lean.Name) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (r : Var) (cd : Decl) (xs : List Operand)
    (opened : HashMap Var (Lean.Name × List Operand)) : FM (Option (List (Var × Place.TL × Bool × Expr) × Expr)) := do
  let fs ← get
  let g := cd.name
  for (y0, asP) in xs.zipIdx do
    let y := y0.var
    if let some e@(.prim op _) := defs[y]? then
      if let some (fam, _, _) := isPush e then
        if let some (nextV, pre, e) := foldPushes fs defs uses r cd xs asP y fam then
          let msg := Event.atSite caller r op (some g) (.fused none)
          modify fun s => { s with nextV, log := s.log.push msg, drop := s.drop.insert y }
          return some (pre, e)
    let some (pn, pargs) := opened[y]? | continue
    let some pd0 := fs.decls[pn]? | continue
    let up := upEntry? pd0 (pargs.map (·.var))
    let pd := match up with | some dc => { upOf fs.tp pd0 dc (Made.up.name pn) with made := (pn, .up) :: pd0.made } | none => pd0
    let pargs := match up with | some dc => pargs.set dc.cP (Operand.of fs.nextV) | none => pargs
    let res : Except Why (Decl × List Operand × List (Var × Place.TL × Bool × Expr) × List Decl) := Id.run do
      let c ← match consumer? fs.tp fs.total (fs.total.contains pn) cd asP with
        | .ok c => pure c
        | .error e => return .error e
      unless (xs[c.iP]?).any (isLit0 defs ·.var) do return .error (.text "the consumer does not start at 0")
      let some st := (xs[c.stopP]?).map (·.var) | return .error (.text "arguments")
      let c := { c with d := c.d.addAnnotations (c.state.filterMap fun q => do
        let (p, _) ← c.d.params[q]?
        let t ← (xs[q]?).bind (argHint? defs fs.binders)
        pure (p, t)) }
      let ofN := match up, defs[st]? with
        | some dc, some (.prim g [s]) => Prim.convOp? g == some (.nat, .usize) && (pargs[dc.nP]?).map (·.var) == some s.var
        | _, _ => false
      unless onlyInput defs uses y st (c.stopP == c.asP || ofN) do return .error (.text "the array is used otherwise than as the consumer's input and bound")
      if (pd.params ++ cd.params).any (·.2.lay == lbTy) then return .error .builder
      let sfx := Made.fusion .fuse fs.nextF
      let f := Fresh.pick fs.used (sfx.name pn)
      let withMade (fd : Decl) : Decl := { fd with made := (pn, sfx) :: pd0.made }
      let (vias, _) := if c.openAt.isSome then viaPieces fs.decls (fs.used.insert f) pd c sfx 3 else ([], fs.used)
      let via : HashMap Lean.Name (Lean.Name × Nat) := vias.foldl (fun m (q, i, qd') => m.insert q (qd'.name, i)) {}
      let pieces (fd : Decl) : List Decl :=
        let calls (d : Decl) := (Version.lets {} d.body).fold (init := ([] : List Lean.Name)) fun s _ e => match e with | .call q _ => q :: s | _ => s
        let all := vias.map (·.2.2)
        let rec go : Nat → List Lean.Name → List Decl → List Decl
          | 0, _, acc => acc
          | n + 1, todo, acc =>
            let new := all.filter fun d => todo.contains d.name && !acc.any (·.name == d.name)
            if new.isEmpty then acc else go n (new.flatMap calls) (acc ++ new)
        go (all.length + 1) (calls fd) []
      match fuse pd pargs defs fs.binders c f (via := via) with
      | .ok (fd0, pa) =>
        let fd := withMade fd0
        return .ok (fd, pa ++ c.state.filterMap (xs[·]?), [], pieces fd)
      | .error e =>
        if c.stopP == c.asP then return .error e
        let some k := c.openAt | return .error (.fromArray e (.text "the consumer's end is not its state alone, or it ends early"))
        unless fs.total.contains pn do return .error (.fromArray e (.text "the producer is not total"))
        let starts := (List.range pargs.length).filter fun q => up.all (·.cP != q) && (pargs[q]?.bind (defs[·.var]?)).all fun e => (isEmpty e).isNone
        let tried : Except Why (Nat × Decl × List Operand) := starts.foldl (init := .error e) fun r q => match r with
          | .ok _ => r
          | .error _ => (fuse pd pargs defs fs.binders c f (accAt := some q) (via := via)).map fun (fd, pa) => (q, withMade fd, pa)
        let (q, fd, pa) ← match tried with
          | .ok v => pure v
          | .error e' => return .error (.fromArray e e')
        let some x := pargs[q]? | return .error e
        let v0 := if up.isSome then fs.nextV + 1 else fs.nextV
        let (s0, s1, s2) := (v0, v0 + 1, v0 + 2)
        let bound : Option (List (Var × Place.TL × Bool × Expr) × Var) := match defs[st]? with
          | some e@(.prim _ _) => match isSize e with
            | some (_, _, true) => some ([(s0, .usize, false, reread y x.var e)], s0)
            | _ => match e with
              | .prim g [s] => if Prim.convOp? g != some (.nat, .usize) then none else (defs[s.var]?).map fun e' => ([(s0, Place.TL.nat, false, reread y x.var e'), (s1, .usize, false, .prim g [Operand.of s0])], s1)
              | _ => none
          | _ => none
        let some (ls, stop) := bound | return .error e
        let xs' := (xs.set asP x).set c.stopP (Operand.of stop)
        return .ok (fd, pa ++ (c.state.filterMap (xs[·]?)).set k (Operand.of s2), ls ++ [(s2, cd.ret, false, .call g xs')], pieces fd)
    let log (o : Outcome) := modify fun st => { st with log := st.log.push (.atSite caller r pn (some g) o) }
    match res with
    | .ok (fd, args, pre, ps) =>
      let some (fd, args) := LiveParams.fused (fun _ => totalExpr fs.tp) fd args | continue
      log (.fused (some fd.name) up.isSome)
      let ds := ps ++ [fd]
      modify fun (s : FSt) => { s with drop := s.drop.insert y, added := s.added ++ ds.toArray, decls := ds.foldl (fun m d => m.insert d.name d) s.decls, nextF := s.nextF + 1,
                                       used := ds.foldl (fun u d => u.insert d.name) s.used, sized := s.sized.push fd.name, rng := s.rng || up.isSome,
                                       nextV := s.nextV + (if up.isSome then 1 else 0) + 3 * (min pre.length 1) }
      return some ((if up.isSome then [(fs.nextV, Place.TL.nat, false, .lit (.nat 0))] else []) ++ pre, .call fd.name args)
    | .error e => log (if e.isBlank then .unpaired else .kept e)
  return none

def throughEntry (w : Lean.Name) (next : Var) (ren : HashMap Var Operand) (pre : List (Var × Place.TL × Bool × Expr)) :
    Code → Option (List (Var × Place.TL × Bool × Expr) × Lean.Name × List Operand)
  | .let x t ct (.lit l) k => throughEntry w next (ren.insert x (Operand.of (next + pre.length))) (pre ++ [(next + pre.length, t, ct, .lit l)]) k
  | .let x t ct (.ctor c 0 0 0 []) k => throughEntry w next (ren.insert x (Operand.of (next + pre.length))) (pre ++ [(next + pre.length, t, ct, .ctor c 0 0 0 [])]) k
  | .let r _ _ (.call q ys) (.ret r') => if r == r'.var && q != w then some (pre, q, ys.map fun y => match ren[y.var]? with | some a => y.subst fun _ => a | none => y) else none
  | _ => catchall% none

structure RevC where
  nP : Nat
  accP : Nat
  pre : List (Var × Place.TL × Expr)
  test : Var
  lets : List (Var × Place.TL × Expr)
  dec : Var
  ys : List Operand
  r : Var
  rTy : Place.TL
  el : Var

private def revCounter? (tp tot : HashSet Lean.Name) (d : Decl) : Option (Except Why RevC) :=
  (Counter.shape? (· == d.name) d).map fun sh => do
    let some (n, _) := d.params[sh.nP]? | throw <| .text "no such parameter"
    let some (acc, _) := d.params[sh.accP]? | throw <| .text "no such parameter"
    let cell := sh.cell
    let ls := sh.lets.filter (·.1 != cell)
    let some dec := (sh.ys[sh.nP]?).map (·.var) | throw <| .text "no such parameter"
    let one (o : Var) := ls.any fun (y, _, f) => y == o && f matches .lit (.nat 1)
    unless ls.any (fun (x, _, e) => x == dec && match e with | .prim g [n', o] => Prim.numOp? .nat g == some NumOp.sub && n'.var == n && one o.var | _ => false) do
      throw <| .text "rule R: the counter is not stepped down by 1"
    unless (List.range sh.ys.length).all (fun q => q == sh.nP || q == sh.accP || (sh.ys[q]?).map (·.var) == (d.formals[q]?).map (·.x)) do
      throw <| .text "rule R: the backward counter changes another parameter"
    let eff (e : Expr) := !totalExpr tp e && !(match e with | .call g' _ => tot.contains g' | _ => false)
    if (sh.pre ++ ls).any (eff ·.2.2) then throw <| .text "rule R: the backward counter's step may have an effect, which would run in the other order"
    if sh.el == acc || sh.el == cell || (sh.pre ++ ls).any (fun (_, _, e) => (Expr.vars e).any fun y => y == acc || y == cell) then
      throw <| .text "rule R: the backward counter reads its list"
    if sh.pre.any (fun (x, _, e) => x != sh.test && (Expr.vars e).contains n) then
      throw <| .text "rule R: the backward counter reads its counter before its test"
    return { nP := sh.nP, accP := sh.accP, pre := sh.pre, test := sh.test, lets := ls, dec, ys := sh.ys, r := sh.r, rTy := sh.rTy, el := sh.el }

private def fwdOf (d : Decl) (rc : RevC) (name : Lean.Name) : Decl :=
  let b0 := Decl.firstVar d
  let (bnd, i, one, nl, cell) := (b0, b0 + 1, b0 + 2, b0 + 3, b0 + 4)
  let n := (d.formals[rc.nP]?.map (·.x)).getD 0
  let acc := (d.formals[rc.accP]?.map (·.x)).getD 0
  let ls := rc.lets.map fun (x, t, e) => if x == rc.dec then (x, t, Expr.var (Operand.of i)) else (x, t, e)
  let pre := rc.pre.map fun (x, t, e) => if x == rc.test then (x, t, Expr.prim `Nat.decEq [Operand.of i, Operand.of bnd]) else (x, t, e)
  let ms := letMarks {} d.body
  let step := Code.let one Place.TL.nat false (.lit (.nat 1)) <| .let n Place.TL.nat false (.prim `Nat.add [Operand.of i, Operand.of one]) <|
    ls.foldr (fun (x, t, e) k => .let x t (ms.getD x false) e k) (.let rc.r rc.rTy (ms.getD rc.r false) (.call name ((rc.ys.set rc.nP (Operand.of bnd)).set rc.accP (Operand.of n))) <|
      .let cell (rc.rTy.produced .obj) false (.ctor 1 2 0 0 [(.obj 0, Operand.of rc.el), (.obj 1, Operand.of rc.r)]) (.ret (Operand.of cell)))
  let body := pre.foldr (fun (x, t, e) k => .let x t (ms.getD x false) e k) (.cases (Operand.of rc.test) [(1, .let nl (rc.rTy.produced .obj) false (.ctor 0 0 0 0 []) (.ret (Operand.of nl))), (0, step)] none)
  let formals := (d.formals.modify rc.nP ({ · with x := bnd, tl := .natParam })).set rc.accP { x := i, tl := .natParam }
  Decl.keepWants { d with name, made := (d.name, .forward) :: d.made, formals, body } fun x _ => x != acc

def ruleR (tp tot : HashSet Lean.Name) (defs : HashMap Var Expr) (next : Var) (pre : List (Var × Place.TL × Bool × Expr)) (pd : Decl)
    (pargs : List Operand) : Option (Except Why (RevC × List (Var × Place.TL × Bool × Expr) × Decl × List Operand)) :=
  (revCounter? tp tot pd).map fun r => do
    let rc ← r
    let some a := pargs[rc.accP]? | throw <| .text "no such parameter"
    unless ((pre.lookup a.var).map (·.2.2) <|> defs[a.var]?) matches some (.ctor 0 0 0 0 []) do
      throw <| .text "rule R: the backward counter starts from a list that is not empty"
    let z := next + pre.length
    return (rc, pre ++ [(z, Place.TL.nat, false, .lit (.nat 0))], fwdOf pd rc (Made.forward.name pd.name), pargs.set rc.accP (Operand.of z))

def introduced : List Lean.Name := Prim.namesOf [.arr .floats .size, .num .nat .decEq, .num .nat .decLt, .num .nat .sub, .num .nat .add, .arr .arr .push, .num .usize .add,
  .conv .usize .nat, .arr .arr .set!, .arr .arr .set, .arr .arr .shrink, .conv .nat .usize, .arr .arr .size, .str .byteSize, .str .getFast, .str .nextFast]

def repWalk (g r : Lean.Name) (xs v k' : Var) (pP : Nat) (tails : HashSet Var) (c : Code) : Except Why Code :=
  Code.walkP (ρ := HashSet Var) (γ := Except Why Code) (fun tails _ fc => match fc with
  | .let x t ct e (k, kw) =>
    match e with
    | .proj (.obj 0) y =>
      if y == xs then return .let x t ct (.var (Operand.of v)) (← kw tails)
      else if tails.contains y then throw <| .listMismatch "the list loop reads the tail's head"
      else return .let x t ct e (← kw tails)
    | .proj (.obj 1) y => if y == xs then kw (tails.insert x) else throw <| .listMismatch "the list loop reads another list"
    | .call g' ys =>
      if g' == g then
        match k with
        | .ret x' =>
          if x'.var == x && (ys[pP]?).any (tails.contains ·.var) && !(ys.eraseIdx pP).any (fun y => y.var == xs || tails.contains y.var) then
            return .let x t ct (.call r (ys.eraseIdx pP ++ [Operand.of k', Operand.of v])) (.ret x')
          else throw <| .listMismatch "the list loop's self call does not pass the tail"
        | _ => throw <| .listMismatch "non-tail self call in the list loop"
      else if ys.any (fun y => y == xs || tails.contains y) then throw <| .listMismatch "the list loop uses the list otherwise"
      else do
        let k1 ← kw tails
        if isRet k1 && !isRet k then throw <| .listMismatch "the list loop reads the list after its last call" else return .let x t ct e k1
    | .lit _ | .var _ | .prim .. | .ctor .. | .proj (.obj _) _ | .proj (.usize _) _ | .proj (.scalar ..) _ | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. =>
      if (Expr.vars e).any (fun y => y == xs || tails.contains y) then throw <| .listMismatch "the list loop uses the list otherwise"
      else return .let x t ct e (← kw tails)
  | .jp j ps jc (_, b) (_, k) => return .jp j ps jc (← b tails) (← k tails)
  | .jmp j ys => if ys.any (fun y => y == xs || tails.contains y) then throw <| .listMismatch "the list loop passes the list to a join point" else return .jmp j ys
  | .cases x alts d =>
    if x == xs || tails.contains x then throw <| .listMismatch "the list loop branches on the list"
    else do
      let alts' ← listA (fun p => (p.1, ·) <$> p.2.2 tails) alts
      match d with
      | some (_, c) => return .cases x alts' (some (← c tails))
      | none => return .cases x alts' none
  | .ret x => if x == xs || tails.contains x then throw <| .listMismatch "the list loop returns the list" else return .ret x
  | .unreachable => return .unreachable
  | .inc .. | .dec .. => throw <| .text "reference counts") tails c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] repWalk

end

def repLoop (d : Decl) (pP : Nat) (r : Lean.Name) : Except Why Decl := do
  let some (xs, xt) := d.params[pP]? | throw <| .text "no such parameter"
  let .cases xs' alts none := d.body | throw <| .listMismatch "not a list loop"
  unless xs' == xs && alts.length == 2 do throw <| .listMismatch "not a list loop"
  let some nil := alts.lookup 0 | throw <| .listMismatch "not a list loop"
  let some cons := alts.lookup 1 | throw <| .listMismatch "not a list loop"
  if Version.mentions xs nil then throw <| .listMismatch "the list loop's end uses the list"
  let b0 := Decl.firstVar d
  let (k, v, z, c, one, k') := (b0, b0 + 1, b0 + 2, b0 + 3, b0 + 4, b0 + 5)
  let some key := headKey? xt.key xs cons | throw <| .text "cannot derive the list element type"
  let cons' ← repWalk d.name r xs v k' pP {} cons
  let body := Code.let z Place.TL.nat false (.lit (.nat 0)) <| .let c (.bool) false (.prim `Nat.decEq [Operand.of k, Operand.of z]) <|
    .cases (Operand.of c) [(1, nil), (0, .let one Place.TL.nat false (.lit (.nat 1)) <| .let k' Place.TL.nat false (.prim `Nat.sub [Operand.of k, Operand.of one]) cons')] none
  return Decl.keepWants { d with name := r, formals := d.formals.eraseIdx pP ++ [{ x := k, tl := .natParam }, { x := v, tl := .stated key .obj, borrowed := true }], body } fun x _ => x != xs

end Hpl.Fuse
