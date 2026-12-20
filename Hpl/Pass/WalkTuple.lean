module

import Std.Data.HashMap.AdditionalOperations
import Hpl.Front.Again
import Gear.Graph
public import Hpl.Pass.CSimpLogical
public import Hpl.Pass.Unique.Roots
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
public import Hpl.Front.Fresh
import Hpl.Pass.Fuse.Emit
import Hpl.Front.CodeKit
import Hpl.Pass.Inline
import Hpl.Pass.Late
import Hpl.Pass.OpenPrim
import Hpl.Pass.RCDefs
import Hpl.Spec.Fuse
import Hpl.Front.Par
import Hpl.Front.WalkP
import Gear.Dedup
import Hpl.Front.IRKey
open Gear

public section

namespace Hpl.WalkTuple

open Std (HashMap HashSet)

deriving instance BEq for Lit
deriving instance BEq for Expr

private def indexPanic (exts : HashMap Lean.Name ExtFn) : Expr → Bool
  | .prim f _ => match exts[f]? with
    | some x => x.kind matches .standard _ && x.aop? == some .get!
    | none => false
  | _ => false

private structure Cx where
  tp : HashSet Lean.Name
  exts : HashMap Lean.Name ExtFn
  quiet : HashSet Lean.Name
  cons : HashMap Lean.Name Fuse.Cons
  inv : HashMap Lean.Name (List Nat)

private def quietExpr (tp : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (q : Lean.Name → Bool) : Expr → Bool
  | .call g _ => q g
  | e => Late.silentExpr tp exts e || indexPanic exts e

private def quietFns (tp : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (decls : HashMap Lean.Name Decl) (div : Decl → Bool) :
    HashSet Lean.Name :=
  Graph.greatestClosed <| decls.filterMap fun _ d =>
    if div d || !Fuse.allLets (quietExpr tp exts (fun _ => true)) d.body then none else some d.body.callees

private def testAlts : Code → Option (List (Nat × Code))
  | .let e _ _ _ (.cases e' alts none) => if e == e'.var then some alts else none
  | .let _ _ _ _ (.let e _ _ _ (.cases e' alts none)) => if e == e'.var then some alts else none
  | .let _ _ _ _ (.cases _ _ (some _)) | .let _ _ _ _ (.let _ _ _ _ (.cases _ _ (some _))) | .let _ _ _ _ (.let _ _ _ _ (.let ..)) | .let _ _ _ _ (.let _ _ _ _ (.jp ..)) | .let _ _ _ _ (.let _ _ _ _ (.jmp ..)) | .let _ _ _ _ (.let _ _ _ _ (.ret _)) | .let _ _ _ _ (.let _ _ _ _ (.unreachable)) | .let _ _ _ _ (.let _ _ _ _ (.inc ..)) | .let _ _ _ _ (.let _ _ _ _ (.dec ..)) | .let _ _ _ _ (.jp ..) | .let _ _ _ _ (.jmp ..) | .let _ _ _ _ (.ret _) | .let _ _ _ _ (.unreachable) | .let _ _ _ _ (.inc ..) | .let _ _ _ _ (.dec ..) | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => none

private def withAlts (f : Nat → Option Code) : Code → Option Code
  | .let e t ct x (.cases e' alts none) => do
    guard (e == e'.var)
    pure (.let e t ct x (.cases e' (← alts.mapM fun (g, _) => do pure (g, ← f g)) none))
  | .let s st sct sx (.let e t ct x (.cases e' alts none)) => do
    guard (e == e'.var)
    pure (.let s st sct sx (.let e t ct x (.cases e' (← alts.mapM fun (g, _) => do pure (g, ← f g)) none)))
  | .let _ _ _ _ (.cases _ _ (some _)) | .let _ _ _ _ (.let _ _ _ _ (.cases _ _ (some _))) | .let _ _ _ _ (.let _ _ _ _ (.let ..)) | .let _ _ _ _ (.let _ _ _ _ (.jp ..)) | .let _ _ _ _ (.let _ _ _ _ (.jmp ..)) | .let _ _ _ _ (.let _ _ _ _ (.ret _)) | .let _ _ _ _ (.let _ _ _ _ (.unreachable)) | .let _ _ _ _ (.let _ _ _ _ (.inc ..)) | .let _ _ _ _ (.let _ _ _ _ (.dec ..)) | .let _ _ _ _ (.jp ..) | .let _ _ _ _ (.jmp ..) | .let _ _ _ _ (.ret _) | .let _ _ _ _ (.unreachable) | .let _ _ _ _ (.inc ..) | .let _ _ _ _ (.dec ..) | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => none

private def selfTo (f : Lean.Name) (P : List Nat) (nj : JoinId) (c : Code) : Option Code :=
  Code.walkP (ρ := Unit) (γ := Option Code) (fun _ _ fc => match fc with
  | .let r t ct e (k0, fk) => match e, k0 with
    | .call g xs, .ret r' => if g == f then (if r == r'.var then some (.jmp nj (P.map (xs.getD · 0))) else none) else none
    | .call g _, _ => if g == f then none else (fk ()).map (.let r t ct e ·)
    | _, _ => (fk ()).map (.let r t ct e ·)
  | .jp j qs jc (_, b) (_, k) => do pure (.jp j qs jc (← b ()) (← k ()))
  | .cases x alts d => do
    let alts' ← alts.mapM fun (g, (_, a)) => do pure (g, ← a ())
    let d' ← match d with
      | some (_, a) => some <$> a ()
      | none => pure none
    pure (.cases x alts' d')
  | .jmp j xs => some (.jmp j xs)
  | .unreachable => some .unreachable
  | .ret _ | .inc .. | .dec .. => none) () c

private def retTo (rj : JoinId) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite { ret := fun _ x => .jmp rj [x] }) () c

private def shareReads (isRead : Expr → Bool) (v : Var) (c : Code) : Code :=
  Code.rewriteLets (fun _ e => if isRead e then some (.var (Operand.of v)) else none) c

private def checkedReads (c : Code) : List (Expr × Place.TL × Bool) := c.collect fun
  | .let _ t ct e@(.prim g _) _ => if OpenPrim.opens.any (·.checked == g) then [(e, t, ct)] else []
  | _ => []

private def tupleLoop (cx : Cx) (c : Fuse.Cons) (k : Nat) (S : List Nat) (name : Lean.Name) : Except String Decl := do
  let exts := cx.exts
  let d := c.d
  let n := d.formals.length
  let varying := d.params.zipIdx.filter (fun (_, i) => !S.contains i)
  let P := varying.map (·.2)
  let varyingTypes := varying.map (·.1.2)
  let ps := d.formals.map (·.x)
  let some (_, _, stepTag, finTag) := c.test | throw "no entry test"
  unless d.ret.lay == .obj do throw "the result is not an object"
  let (jps, rest) := Fuse.peelJps d.body
  let (pre, t) := Fuse.peelClosed cx.tp rest
  let some alts := testAlts t | throw "no entry test"
  let some step := alts.lookup stepTag | throw "no step"
  let some fin := alts.lookup finTag | throw "no result"
  if !(fin.argVarsTo d.name).isEmpty then throw "the result calls the loop"
  let defs := Version.lets {} d.body
  let some xs0 := (d.body.argVarsTo d.name).head? | throw "no self call"
  let some (.prim op [_, o]) := (xs0[c.iP]?).bind (defs[·]?) | throw "the counter's increment is not a primitive"
  let some (.lit one) := defs[o.var]? | throw "the counter's increment is not by a literal"
  let wrap (b : Code) : Code := jps.foldr (fun (j, qs, jc, jb) acc => .jp j qs jc jb acc) b
  let some (asV, _) := d.params[c.asP]? | throw "missing array parameter"
  let some (iV, iTy) := d.params[c.iP]? | throw "missing index parameter"
  let shared : List Var := S.filterMap fun p => if p == c.iP then none else ps[p]?
  let elemExpr? (e : Var) : Option Expr := match defs[e]? with
    | some ue@(.prim _ _) => match Fuse.isUget ue with
      | some (_, a', i') => if a' == asV && i' == iV then some ue else none
      | none => none
    | _ => none
  let readOf (e : Expr) : Option (Bounds.Access × Var × Var × List Operand) := match e with
    | .prim g xs => do
      let op' ← OpenPrim.opens.find? (fun o => o.checked == g && o.arity == xs.length)
      let a ← (xs[op'.owner]?).map (·.var)
      let ix ← (xs[op'.index]?).map (·.var)
      guard (shared.contains a && (elemExpr? ix).isSome)
      pure (op', a, ix, xs)
    | _ => none
  let reads := (checkedReads (wrap step)).filterMap fun (e, ty) => (readOf e).map (·, ty)
  let some lt := Prim.nameOf? (.num .nat .decLt) | throw "no less-than primitive"
  let share? : Option (Bounds.Access × Var × Var × List Operand × Place.TL × Bool) :=
    match reads.head? with
    | some ((op', a, ix, xs), ty) =>
      if [op'.proven, op'.sizeFn, lt].all exts.contains then some (op', a, ix, xs, ty) else none
    | none => none
  let isShared (e : Expr) : Bool := match share?, readOf e with
    | some (op', a, _, _, _, _), some (op'', a', _, _) => op'.checked == op''.checked && a == a'
    | _, _ => false
  let go : Inline.M (List (List (Nat × Var)) × List Code × List Code × List Code × List (List Var) × List (List Var) × List JoinId × List JoinId × List JoinId × List Var × List Var) := do
    let cps ← (List.range (k - 1)).mapM fun _ => P.mapM fun p => do pure (p, ← fresh)
    let pvars : List (List (Nat × Var)) := (P.map fun p => (p, ps.getD p 0)) :: cps
    let ren (j : Nat) : HashMap Var Operand := ((pvars.getD j []).foldl (fun m (p, x) => m.insert (ps.getD p 0) (.of x)) {})
    let fv ← (List.range 12).mapM fun _ => fresh
    let sv := fv.getD 0 0
    let steps ← (List.range k).mapM fun j => Inline.copy d.shapes (ren j) {} .ret (wrap step)
    let steps1 ← if share?.isSome then (List.range k).mapM fun j => Inline.copy d.shapes (ren j) {} .ret (shareReads isShared sv (wrap step)) else pure []
    let fins ← (List.range k).mapM fun j => if j == 0 then pure fin else Inline.copy d.shapes (ren j) {} .ret fin
    let nps ← (List.range k).mapM fun _ => P.mapM fun _ => fresh
    let nps1 ← (List.range k).mapM fun _ => P.mapM fun _ => fresh
    let nj ← (List.range k).mapM fun _ => freshJ
    let nj1 ← (List.range k).mapM fun _ => freshJ
    let rj ← (List.range k).mapM fun _ => freshJ
    let rs ← (List.range k).mapM fun _ => fresh
    pure (pvars, steps, steps1, fins, nps, nps1, nj, nj1, rj, rs, fv)
  let ((pvars, steps, steps1, fins, nps, nps1, nj, nj1, rj, rs, fv), st) := go.run { next := Decl.firstVar d, nextJ := d.firstJoin }
  let f (i : Nat) : Var := fv.getD i 0
  let (sv, er, e0, szV, bV, cell) := (f 0, f 7, f 8, f 9, f 10, f 11)
  let jumps (ss' : List Code) (njs : List JoinId) : Except String (List Code) := (ss'.zip njs).mapM fun (s, j) => match selfTo d.name P j s with
    | some s' => pure s'
    | none => throw "a step returns other than by the self tail call (an early exit) or counts references"
  let prm (np : List (List Var)) (j : Nat) : List (Var × Place.TL) := (np.getD j []).zip varyingTypes
  let chain (ss' : List Code) (np : List (List Var)) (njs : List JoinId) (i' oneV r : Var) : Code :=
    let argAt (p : Nat) : Var :=
      if p == c.iP then i' else if S.contains p then ps.getD p 0
      else ((P.zip (np.getD 0 [])).lookup p).getD 0
    let args := (List.range n).map argAt ++ (List.range (k - 1)).flatMap fun j => np.getD (j + 1) []
    let tailCall : Code := .let oneV iTy false (.lit one) (.let i' iTy false (.prim op [Operand.of iV, Operand.of oneV])
      (.let r (.stated (.product (List.replicate k d.ret.key)) .obj) false (.call name (args.map Operand.of)) (.ret (Operand.of r))))
    let body0 := (List.range (k - 1)).reverse.foldl (fun acc j => .jp (njs.getD (j + 1) 0) (prm np (j + 1)) {} acc (ss'.getD (j + 1) .unreachable)) tailCall
    .jp (njs.getD 0 0) (prm np 0) {} body0 (ss'.getD 0 .unreachable)
  let steps' ← jumps steps nj
  let chain0 := chain steps' nps nj (f 1) (f 2) (f 3)
  let stepBranch ← match share? with
    | none => pure chain0
    | some (access, a, ix, xs, ty, ct) => do
      let steps1' ← jumps steps1 nj1
      let chain1 := chain steps1' nps1 nj1 (f 4) (f 5) (f 6)
      let some ue := elemExpr? ix | throw "no element read"
      let some (it, ict) := d.body.find? (fun
        | .let x t ct _ _ => if x == ix then some (t, ct) else none
        | _ => none) | throw "missing binding for the shared index"
      let erased (y : Operand) : Option Operand := match defs[y.var]? with
        | some (.lit .erased) => some { y with var := er }
        | _ => none
      let some ue' := (match ue with
        | .prim g ys => (ys.mapM fun (y : Operand) => if y.var == asV || y.var == iV then some y else erased y).map (Expr.prim g ·)
        | _ => none) | throw "the element read has other arguments"
      let some se := exts[access.sizeFn]? | throw "no size"
      let szArgs := se.params.map fun (q : ExtParam) => if q.erased then Operand.of er else Operand.of a
      let some rd := access.keep.mapM (fun q => if q == access.owner then xs[q]? else if q == access.index then (xs[q]?).map fun o => { o with var := e0 } else (xs[q]?).bind erased)
        | throw "the read has other arguments"
      pure (.let er (.erased) false (.lit .erased) (.let e0 it ict ue' (.let szV Place.TL.nat false (.prim access.sizeFn szArgs) (.let bV (.cmp) false (.prim lt [Operand.of e0, Operand.of szV])
        (.cases (Operand.of bV) [(0, chain0), (1, .let sv ty ct (access.withProof rd er) chain1)] none)))))
  let fins' := (fins.zip rj).map fun (f, j) => retTo j f
  let mk : Code := .let cell (.stated (.product (List.replicate k d.ret.key)) .obj) false (.ctor 0 k 0 0 (rs.zipIdx.map fun (x, i) => (.obj i, Operand.of x))) (.ret (Operand.of cell))
  let fbody0 := (List.range (k - 1)).reverse.foldl (fun acc j => .jp (rj.getD (j + 1) 0) [(rs.getD (j + 1) 0, d.ret)] {} acc (fins'.getD (j + 1) .unreachable)) mk
  let finBranch : Code := .jp (rj.getD 0 0) [(rs.getD 0 0, d.ret)] {} fbody0 (fins'.getD 0 .unreachable)
  let some t' := withAlts (fun g => if g == stepTag then some stepBranch else if g == finTag then some finBranch else none) t
    | throw "the entry test has other branches"
  let copies := (pvars.drop 1).flatMap fun cp => cp.map fun (i, x) => { d.formals[i]! with x }
  return { d with
    name, formals := d.formals ++ copies,
    body := Code.wrapLets pre t', ret := .stated (.product (List.replicate k d.ret.key)) .obj, rmode := {}, xrmode := {}, made := (d.name, .walk k) :: d.made,
    shapes := d.shapes ++ st.shapes.toList }

private inductive Item where
  | let (x : Var) (t : Place.TL) (ct : Bool) (e : Expr)
  | blk (j : JoinId) (y : Var) (t : Place.TL) (f : Code)
  deriving Inhabited

private def exitsTo (j : JoinId) (inner : List JoinId) (c : Code) : Bool :=
  Code.walk (ρ := List JoinId) (γ := Bool) (fun inn _ fc => match fc with
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k inn
  | .jp j' _ _ b k => b (j' :: inn) && k (j' :: inn)
  | .jmp j' xs => (j' == j && xs.length == 1) || inn.contains j'
  | .cases _ alts d => alts.all (·.2 inn) && d.all (· inn)
  | .ret _ => false
  | .unreachable => true) inner c

private def items (c : Code) : List Item × Code :=
  Code.walkP (ρ := Unit) (γ := List Item × Code) (fun _ c fc => match fc with
  | .let x t ct e (_, k) => let (is, r) := k (); (.let x t ct e :: is, r)
  | .jp j [(y, t)] _ (b, fb) (k, _) =>
    if exitsTo j [] k && !b.jumpsTo j then let (is, r) := fb (); (.blk j y t k :: is, r) else ([], c)
  | _ => catchall% ([], c)) () c

private def build : List Item → Code → Code
  | [], r => r
  | .let x t ct e :: is, r => .let x t ct e (build is r)
  | .blk j y t f :: is, r => .jp j [(y, t)] {} (build is r) f

private def Item.binds : Item → List Var
  | .let x _ _ _ => [x]
  | .blk _ y _ _ => [y]

private def usedIn (c : Code) : List Var := c.collect fun
  | .let _ _ _ e _ => Expr.vars e
  | .cases x .. => [x.var]
  | .inc x .. | .dec x .. => [x]
  | .jmp _ xs => xs.map (·.var)
  | .ret x => [x.var]
  | .jp .. | .unreachable => []

private def freeIn (c : Code) : List Var := let b := (Code.binders c).map (·.1); (usedIn c).filter (!b.contains ·)

private def shareable (tp : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (t : Ty) (e : Expr) : Bool :=
  match e with
  | .lit .erased | .lit (.nat _) => true
  | .prim f _ =>
    Late.silentExpr tp exts e && (t.isScalar || (f.getPrefix == `Nat) || match (exts[f]?).bind (·.aop?) with
      | some .size | some .usize | some .get | some .uget => true
      | _ => false)
  | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.str _) | .lit (.boxed ..) | .lit (.static _) | .var .. | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => t.isScalar && Late.silentExpr tp exts e

private structure St where
  next : Var
  used : HashSet Lean.Name
  made : Array ((Lean.Name × List Nat × Nat) × Decl) := #[]
  tupled : Nat := 0
  log : Array String := #[]

private instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }

private abbrev M := StateT St (Except String)

private def loopFor (cx : Cx) (c : Fuse.Cons) (k : Nat) (S : List Nat) : M (Option Lean.Name) := do
  let st ← get
  if let some (_, d) := st.made.find? (·.1 == (c.d.name, S, k)) then return some d.name
  let nm := Fresh.pick st.used ((Made.walk k).name c.d.name)
  match tupleLoop cx c k S nm with
  | .ok d =>
    modify fun s => { s with used := s.used.insert nm, made := s.made.push ((c.d.name, S, k), d) }
    return some nm
  | .error why =>
    modify fun s => { s with log := s.log.push s!"walks\t{c.d.name}\tloop\tkept\t{why}" }
    return none

private def merge (cx : Cx) (exits : List JoinId) (j0 : JoinId) (cs : List Code) (rens : List (HashMap Var Var)) : M Code :=
  match cs with
  | [] => throw "no copies"
  | c0 :: rest => Code.walkM (m := M) (ρ := List Code × List (HashMap Var Var)) (β := Code) (fun env c0 fc => do
    let (rest, rens) := env
    let cs := c0 :: rest
    match fc with
    | .let x0 t0 ct0 _ fk =>
      let ls ← cs.mapM fun c => match c with
        | .let x t ct e k => pure (x, t, ct, e, k)
        | _ => throw "the copies differ (a let against other code)"
      let es := (ls.zip rens).map fun ((_, _, _, e, _), r) => Version.renameExpr r e
      let ks := (ls.map (·.2.2.2.2)).tail
      let e0 := es.headD (.lit .erased)
      if ls.all (·.2.1.lay == t0.lay) && es.all (fun e => e.plain == e0.plain) && shareable cx.tp cx.exts t0.lay e0 then
        let rens' := (ls.zip rens).map fun ((x, _, _, _, _), r) => r.insert x x0
        return .let x0 t0 ct0 e0 (← fk (ks, rens'))
      let calls := es.filterMap fun e => match e with
        | .call g xs => some (g, xs)
        | _ => none
      if let some (g, xs0) := calls.head? then
        if calls.length == es.length && calls.all (·.1 == g) then
          if let some c := cx.cons[g]? then
            let argss := calls.map (·.2)
            let n := c.d.formals.length
            let agree (p : Nat) : Bool := argss.all fun as => (as[p]?).map (·.var) == (xs0[p]?).map (·.var)
            if argss.all (·.length == n) && [c.asP, c.iP, c.stopP].all agree then
              let inv := cx.inv.getD g []
              let S := (List.range n).filter fun p => p == c.asP || p == c.iP || p == c.stopP || (agree p && inv.contains p)
              if let some nm ← loopFor cx c ls.length S then
                let P := (List.range n).filter (!S.contains ·)
                let args := xs0 ++ (argss.drop 1).flatMap fun as => P.map (as.getD · 0)
                let tt ← fresh
                modify fun s => { s with tupled := s.tupled + 1 }
                let rest ← fk (ks, rens)
                let projs := ls.zipIdx.foldr (fun ((x, t, _, _, _), i) acc => .let x t false (.proj (.obj i) (Operand.of tt)) acc) rest
                return .let tt (.stated (.product (ls.map fun (_, t, _, _, _) => t.key)) .obj) false (.call nm args) projs
      let rest ← fk (ks, rens)
      return (ls.zip es).foldr (fun ((x, t, ct, _, _), e) acc => .let x t ct e acc) rest
    | .cases _ alts0 d0 =>
      let xs ← cs.mapM fun c => match c with
        | .cases x alts d => pure (x, alts, d)
        | _ => throw "the copies differ (a branch against other code)"
      let xr := (xs.zip rens).map fun ((x, _, _), r) => x.map fun v => r.getD v v
      let x0 := xr.headD 0
      unless xr.all (·.var == x0.var) do throw "the copies branch on different values"
      let tags := alts0.map (·.1)
      unless xs.all (fun (_, alts, d) => alts.map (·.1) == tags && d.isSome == d0.isSome) do throw "the copies' branches differ"
      let alts' ← alts0.zipIdx.mapM fun ((g, a0), i) => do
        return (g, ← a0 ((xs.map fun (_, alts, _) => (alts.getD i (0, .unreachable)).2).tail, rens))
      let d' ← match d0 with
        | some a0 => some <$> a0 ((xs.map fun (_, _, d) => d.getD .unreachable).tail, rens)
        | none => pure none
      return .cases x0 alts' d'
    | .jmp .. =>
      let vs ← (cs.zip (exits.zip rens)).mapM fun (c, (j, r)) => match c with
        | .jmp j' [v] => if j' == j then pure (v.map fun y => r.getD y y) else throw "a copy jumps elsewhere than its end"
        | _ => throw "the copies differ (a jump against other code)"
      return .jmp j0 vs
    | .unreachable => if cs.all (· matches .unreachable) then return .unreachable else throw "the copies differ (unreachable)"
    | .jp .. | .ret _ | .inc .. | .dec .. => throw "a copy has a join point, a return or a count") (rest, rens) c0

private def mergeAt (cx : Cx) (is : Array Item) (term : Code) (grp up : List Nat) (st : St) : Except String (Code × St) := do
  let blks : List (JoinId × Var × Place.TL × Code) := grp.filterMap fun b => match is[b]? with
    | some (Item.blk j y t f) => some (j, y, t, f)
    | _ => none
  let some (ja, _, _, _) := blks.head? | throw "no block"
  let (fstar, st') ← (merge cx (blks.map (·.1)) ja (blks.map (·.2.2.2)) (blks.map fun _ => {})).run { st with tupled := 0 }
  if st'.tupled == 0 then throw "no call of the walk is shared"
  let a := grp.headD 0
  let after := (is.toList.zipIdx.filter fun (_, i) => i > a && !grp.contains i && !up.contains i).map (·.1)
  let ups := up.filterMap (is[·]?)
  let code := build (is.toList.take a ++ ups) (.jp ja (blks.map fun (_, y, t, _) => (y, t)) {} (build after term) fstar)
  return (code, { st' with tupled := st.tupled + st'.tupled })

private def tryGroup (cx : Cx) (fn : Lean.Name) (is : Array Item) (term : Code) (st : St) : Option (Code × St × String) := Id.run do
  let qe := quietExpr cx.tp cx.exts cx.quiet.contains
  let qc := Fuse.allLets qe
  for a in [0:is.size] do
    let some (Item.blk _ _ _ fa) := is[a]? | continue
    let walks := fa.callees.filter cx.cons.contains
    if walks.isEmpty || !qc fa then continue
    let mut grp : List Nat := [a]
    let mut up : List Nat := []
    let mut bound : List (Var × Nat) := []
    let mut ok := true
    for b in [a + 1:is.size] do
      let it := is[b]!
      if let .blk _ _ _ fb := it then
        if ok && fb.callees.any walks.contains && qc fb then
          let mut need := (freeIn fb).filterMap fun x => (bound.lookup x)
          let mut up' := up
          let mut fine := true
          while fine && !need.isEmpty do
            let i := need.headD 0
            need := need.drop 1
            if up'.contains i then continue
            match is[i]? with
            | some (.let _ t _ e) =>
              if Ty.isScalar t.lay || (e matches .lit _) then
                if Late.silentExpr cx.tp cx.exts e then
                  up' := up' ++ [i]
                  need := need ++ (Expr.vars e).filterMap (bound.lookup ·)
                else fine := false
              else fine := false
            | _ => fine := false
          if fine then
            let up'' := up'.mergeSort (· ≤ ·)
            if let .ok _ := mergeAt cx is term [a, b] up'' st then
              grp := grp ++ [b]; up := up''
      if !grp.contains b && !up.contains b then
        ok := ok && match it with
          | .let _ _ _ e => qe e
          | .blk _ _ _ f => qc f
      bound := bound ++ it.binds.map (·, b)
    if grp.length < 2 then continue
    if let .ok (code, st') := mergeAt cx is term grp up st then
      return some (code, st', s!"walks\t{fn}\t{String.intercalate "," ((dedup walks).map toString)}\ttupled\t{grp.length}")
  return none

private def tupleM (cons : HashMap Lean.Name Fuse.Cons) : Code.Measure := .collect fun
  | .let _ _ _ e _ => match e with
    | .call g _ => if cons.contains g then [g] else []
    | _ => catchall% []
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => []

private def process (cx : Cx) (fn : Lean.Name) (st : St) (c : Code) : Code × St :=
  let step (head : Bool) (c : Code) (rec : Bool → Code.Measure.Below (tupleM cx.cons) c → StateM St Code) : StateM St Code := do
    if head then
      let (is, term) := items c
      if let some (c', st', lg) := tryGroup cx fn is.toArray term (← get) then
        if h : (tupleM cx.cons).key c' < (tupleM cx.cons).key c then
          set { st' with log := st'.log.push lg }
          return ← rec true ⟨c', .left _ _ h⟩
        modify fun s => { s with log := s.log.push s!"walks\t{fn}\tkept\ta merge did not lower the walk calls" }
    match c, rec with
    | .let x t ct e k, rec => return .let x t ct e (← rec false ⟨k, (tupleM cx.cons).child (by simp [Code.out, Code.F.children])⟩)
    | .jp j [(y, t)] jc b k, rec =>
      if exitsTo j [] k && !b.jumpsTo j then
        let f ← rec true ⟨k, (tupleM cx.cons).child (by simp [Code.out, Code.F.children])⟩
        return .jp j [(y, t)] {} (← rec false ⟨b, (tupleM cx.cons).child (by simp [Code.out, Code.F.children])⟩) f
      else (tupleM cx.cons).descend {} true (.jp j [(y, t)] jc b k) rec
    | c, rec => catchall% (tupleM cx.cons).descend {} true c rec
  (Code.rewriteAgain (tupleM cx.cons) step true c).run st


def program (ix : PassCache.Facts.Index) (modes : Bool) (p : Program) (skip : Lean.Name → Bool) (more : List ExtFn := []) : Program × Array String :=
  let div := ix.declMayDiverge
  let total := ix.total
  Id.run do
    let decls : HashMap Lean.Name Decl := p.declMap
    let exts : HashMap Lean.Name ExtFn := p.extMap
    let tp := Fuse.totalPrims p.exts total
    let q := quietFns tp exts decls div
    let cons : HashMap Lean.Name Fuse.Cons := p.decls.foldl (init := {}) fun m d =>
      if d.ret.lay != .obj || d.keepsCode modes || skip d.name || !q.contains d.name then m else
      match (List.range d.formals.length).findSome? fun ap => (Fuse.consumer? tp q true d ap).toOption with
      | some c => m.insert d.name c
      | none => m
    if cons.isEmpty then return (p, #[])
    let inv : HashMap Lean.Name (List Nat) := cons.fold (init := {}) fun m n c =>
      let ps := c.d.formals.map (·.x)
      let calls := c.d.body.argVarsTo n
      m.insert n ((List.range ps.length).filter fun i => calls.all fun xs => xs[i]? == ps[i]?)
    let extended := p.addExtDefaults (more.filter fun e => OpenPrim.introduced.contains e.name)
    let cx : Cx := { tp, exts := extended.extMap, quiet := q, cons, inv }
    let mut st : St := { next := 0, used := Fresh.used p }
    let mut out : Array Decl := #[]
    for d in p.decls do
      if d.keepsBody || skip d.name then
        out := out.push d; continue
      let t0 := st.tupled
      let (body, st') := process cx d.name { st with next := Decl.firstVar d } d.body
      st := st'
      out := out.push (if st.tupled == t0 then d else { d with body })
    if st.made.isEmpty then return (p.withDecls out.toList, st.log)
    return (extended.withDecls (out.toList ++ (st.made.map (·.2)).toList), st.log)

end Hpl.WalkTuple

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure WalksP where
  index : PassCache.Facts.Index
  gates : Gates
  vexts : List ExtFn
  csimpAlternatives : List (Name × Name)
  csimpCopies : List (Name × Name)
  csimpMade : List (Name × Name)
  csimpLoops : Array Name
  csimpSkip : List Name

private def selectLogical (p : Program) (prm : WalksP) (hide : Fresh.Hide) : Program × Array String := Id.run do
  if prm.csimpAlternatives.isEmpty then return (p, #[])
  let loops := NameSet.ofList (prm.csimpLoops.toList.map hide.name)
  let pairs := prm.csimpAlternatives.map fun (original, copy) => (hide.name original, hide.name copy)
  let isLoop (d : Decl) := loops.contains d.name ||
    (loops.contains d.origin && !d.made.any fun (_, m) => m matches .fusion ..)
  let graph := p.declMap.map fun _ d => Fresh.codeNames d.body
  let pending := Graph.reachBack graph ((p.decls.filter isLoop).map (·.name))
  let mut replacements : Std.HashMap Name Decl := {}
  let mut logs := #[]
  for (fn, copy) in pairs do
    let some d := p.decl? fn | continue
    let some alt := p.decl? copy | continue
    if pending.contains copy then
      logs := logs.push s!"csimp\t{fn}\tkept\t`{fn}` still calls a logical loop after Fuse"
      continue
    let candidate := { alt with name := fn, internal := d.internal, cold := d.cold, fused := d.fused, facts := none }
    let interface := { d with shapes := alt.shapes, facts := none }
    unless alt.internal && !d.keepsBody && d.made.isEmpty && interface.beqBy (fun _ _ => true) candidate do
      logs := logs.push s!"csimp\t{fn}\tkept\tincompatible caller contract"
      continue
    replacements := replacements.insert fn candidate
    logs := logs.push s!"csimp\t{fn}\tlogical\tevery use fused"
  let alternatives := Graph.reach graph (pairs.map Prod.snd ++ loops.toList)
  let q := p.mapDecls fun d => replacements.getD d.name d
  let roots := q.decls.filterMap fun d =>
    if d.internal && !d.entry && !d.computedOnce && alternatives.contains d.name then none else some d.name
  let live := Graph.reach (q.declMap.map fun _ d => Fresh.codeNames d.body)
    (roots ++ q.callbacks.map (·.fn) ++ q.entry?.toList)
  return (q.withDecls (q.decls.filter fun d => live.contains d.name), logs)

def walks : Pass Fresh.Hide Unit {} {} :=
  let ks : List Knob := [.walks, .unique]
  { name := "walks"
    Params := WalksP
    params c _ := { index := c.facts.index, gates := gates ks c, vexts := c.pre.vexts, csimpAlternatives := c.pre.csimpAlternatives, csimpCopies := c.pre.csimpCopies, csimpMade := c.pre.csimpMade, csimpLoops := c.pre.csimpLoops, csimpSkip := c.pre.csimpSkip }
    finish := .snapS
    run := fun prm i fused => do
      let fused ← logged (selectLogical fused prm i)
      let made := Std.HashMap.ofList prm.csimpMade
      unless made.isEmpty do
        let act := prm.csimpCopies.filter fun (h, _) => (prm.csimpCopies.lookup h).isSome && !prm.csimpSkip.contains h
        let owner : Std.HashMap Name Name := act.foldl (fun m (h, _) => m.insert h h) (made.fold (fun m n h => if act.any (·.1 == h) then m.insert n h else m) {})
        let un := Fresh.renAll i.unname fused
        let bad := CSimpLogical.unfused un prm.csimpLoops owner
        unless bad.isEmpty do
          let why (c f : Name) := s!"`{c}` still calls `{f}` after Fuse"
          let (mine, others) := (bad.toList.filterMap fun (h, c, f) => h.map (·, c, f)).partition fun (h, c, _) => c == h
          let back := if mine.isEmpty && others.isEmpty then
              bad.toList.flatMap fun (_, c, f) => match CSimpLogical.ownerOf owner f with
                | some h => [(h, why c f ++ s!" (a function no second lowering made calls a loop `{h}`'s lowering made)")]
                | none => act.map fun (h, _) => (h, why c f ++ " (a function no second lowering made; every one goes back)")
            else (mine ++ others).map fun (h, c, f) => (h, why c f)
          throw (.retry (back.foldl (fun a (h, w) => if a.any (·.1 == h) then a else a.push (h, w)) #[]))
      let q ← if prm.gates.off .walks then logged (fused, #[]) else
        logged (WalkTuple.program prm.index (!prm.gates.off .unique) fused (Unique.checkedFns fused).contains prm.vexts)
      return (.out q, ()) }

end Hpl.Pipeline.Passes
