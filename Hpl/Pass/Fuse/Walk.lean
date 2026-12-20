module

import Gear.Graph
import Hpl.Spec.Fuse
public import Hpl.Pass.Fuse.Emit
import Hpl.Pass.Fuse.Clean
import Hpl.Pass.LiveParams
import Hpl.Pass.RCDefs
import Hpl.Front.PrimSym
open Gear

public section

namespace Hpl.Fuse

open Std (HashMap HashSet)
private def usetVal : Expr → Option Operand
  | .prim f xs => (fams.find? (·.uset.1 == f)).bind fun m => xs[m.uset.2.2.2]?
  | _ => none

def lbCons («open» : Bool) : Cons :=
  let list : Place.TL := .stated (.listOf .anyTy) .obj
  let fin : Code := if «open» then .ret 0 else .let 7 list false (.op (.lb .done) [0]) (.ret 7)
  let step : Code := .let 2 (.stated .anyTy .obj) false (.proj (.obj 0) 1) <| .let 3 list false (.proj (.obj 1) 1) <| .let 5 (.lbFrame) false (.op (.lb .snoc) [0, 2]) <|
    .let 6 (.lbFrame) false (.call `_hpl_lb [5, 3]) (.ret 6)
  { d := { name := `_hpl_lb, formals := [{ x := 0, tl := .lbFrame }, { x := 1, tl := list }], ret := if «open» then .lbFrame else list, body := .cases 1 [(0, fin), (1, step)] none },
    asP := 1, iP := 1, stopP := 1, jps := [], step, fin, reads := [], list := true }

def lbConsLink (hint : Place.Hint) : Cons :=
  let list : Place.TL := .stated (.listOf .anyTy) .obj
  let cell : Place.TL := list.annotate hint
  let fin : Code := .let 8 cell false (.ctor 0 0 0 0 []) <| .let 7 cell false (.op (.lb .fin) [0, 8]) (.ret 7)
  let step : Code := .let 2 (.stated .anyTy .obj) false (.proj (.obj 0) 1) <| .let 3 list false (.proj (.obj 1) 1) <| .let 9 list false (.op (.lb .hole) []) <|
    .let 10 cell false (.ctor 1 2 0 0 [(.obj 0, 2), (.obj 1, 9)]) <| .let 11 (.usize) false (.lit (.int .usize 1)) <|
    .let 5 (.lbFrame) false (.op (.lb .link) [0, 10, 11]) <| .let 6 list false (.call `_hpl_lb [5, 3]) (.ret 6)
  { d := { name := `_hpl_lb, formals := [{ x := 0, tl := .lbFrame }, { x := 1, tl := list }], ret := cell, body := .cases 1 [(0, fin), (1, step)] none },
    asP := 1, iP := 1, stopP := 1, jps := [], step, fin, reads := [], list := true }

private def walkedList (d : Decl) : Option Var :=
  let ls := Version.lets {} d.body
  let calls := ls.fold (init := []) fun l _ e => match e with | .call g xs => if g == d.name then xs :: l else l | _ => l
  if calls.isEmpty then none else
  d.params.zipIdx.findSome? fun ((p, t), i) =>
    if (t.lay matches .obj) && calls.all (fun xs => match xs[i]? >>= (ls[·.var]?) with
      | some (.proj (.obj 1) y) => y.var == p
      | _ => false) then some p else none

private def renameSelf (f g : Lean.Name) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => match e with
    | .call h xs => .let x t ct (.call (if h == f then g else h) xs) k
    | _ => catchall% .let x t ct e k }) () c

def lbShared (fd : Decl) (ent shr : Lean.Name) : Option (Decl × Decl) := do
  let p ← walkedList fd
  if fd.wants.contains p then none
  let n := Decl.firstVar fd
  let args := fd.formals.map (·.x)
  let call (g : Lean.Name) (r : Var) : Code := .let r (fd.ret.produced fd.ret.lay) false (.call g (args.map Operand.of)) (.ret (Operand.of r))
  let body : Code := .cases (Operand.of p) [(1, .let n (.bool) false (.op (.excl .test) [Operand.of p]) (.cases (Operand.of n) [(1, call fd.name (n + 1))] (some (call shr (n + 2)))))]
    (some (call fd.name (n + 3)))
  some ({ fd with name := ent, body, shapes := [] },
        { fd with name := shr, formals := fd.formals.map (fun a => { a with lent := a.lent || a.x == p }), body := renameSelf fd.name shr fd.body })

def jpParams (c : Code) (m : HashMap JoinId (List Var)) : HashMap JoinId (List Var) :=
  Code.walk (ρ := Unit) (γ := HashMap JoinId (List Var) → HashMap JoinId (List Var)) (fun _ _ fc m => match fc with
    | .jp j ps _ b k => k () (b () (m.insert j (ps.map (·.1))))
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k () m
    | .cases _ alts d => alts.foldl (fun m p => p.2 () m) (match d with | some c => c () m | none => m)
    | .jmp .. | .ret _ | .unreachable => m) () c m

def chainRound (pushes : List (Var × Var)) (js : List (JoinId × List Var)) (ps : HashMap JoinId (List Var))
    (r : HashSet Var × HashMap JoinId Nat × Bool) : HashSet Var × HashMap JoinId Nat × Bool :=
  let r := pushes.foldl (fun r p => if r.1.contains p.2 && !r.1.contains p.1 then (r.1.insert p.1, r.2.1, true) else r) r
  js.foldl (fun r jx => jx.2.zipIdx.foldl (fun r yp =>
    if r.1.contains yp.1 then
      match (ps.getD jx.1 [])[yp.2]? with
      | some q => if !r.1.contains q then (r.1.insert q, r.2.1.insert jx.1 yp.2, true) else r
      | none => r
    else r) r) r


def pushChain (rev : Bool) (acc : Var) (body : Code) (via : HashMap Lean.Name (Lean.Name × Nat) := {}) : Option (HashSet Var × HashMap JoinId Nat) :=
  let ps := jpParams body {}
  let js := body.jumpVars
  let pushes := (Version.lets {} body).fold (init := []) fun l x e => match emitOf rev e with
    | some (_, a, _) => (x, a) :: l
    | none => match e with
      | .call q ys => match (via[q]?).bind fun (_, i) => (ys[i]?).map (·.var) with | some a => (x, a) :: l | none => l
      | _ => l
  match Fix.iterate (fun r => let r' := chainRound pushes js ps (r.1, r.2, false); Fix.Step.ofChanged (r'.1, r'.2.1) r'.2.2)
      (pushes.length + ps.fold (fun n _ l => n + l.length) 0 + 2) (({} : HashSet Var).insert acc, {}) with
  | .converged r => some r
  | .fuelOut _ => none

def idxOnly (self : Lean.Name) (as i : Var) (iP : Nat) (incs : List Var) (c : Code) : Bool := !c.any fun
  | .let x _ _ e _ =>
    let bad (y : Var) := y == i || incs.contains y
    !(incs.contains x || match isUget e with
      | some (_, a, j) => if a == as then j == i else !(Expr.vars e).any bad
      | none => match e with
        | .call g xs => if g == self then (xs[iP]?).any (incs.contains ·.var) && xs.zipIdx.all fun (y, p) => p == iP || !bad y.var
            else !xs.any (bad ·.var)
        | .prim op [a, b] => (a == i && (Prim.numOp? .usize op matches some .decEq | some .decLt) && !bad b) || (!bad a && !bad b)
        | .lit _ | .var _ | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => !(Expr.vars e).any bad)
  | .jp .. | .unreachable => false
  | .jmp _ xs => xs.any fun y => y == i || incs.contains y
  | .cases x _ _ | .ret x => !(x != i && !incs.contains x)
  | .inc x _ _ | .dec x _ => !(x != i && !incs.contains x)

private def noEarlyRet (self : Lean.Name) (c : Code) : Bool := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let x _ _ (.call g _) (.ret r, _) => g == self && r == x
  | .let _ _ _ _ (_, k) | .inc _ _ (_, k) | .dec _ (_, k) => k ()
  | .jp _ _ _ (_, b) (_, k) => b () && k ()
  | .cases _ alts d => alts.all (·.2.2 ()) && match d with | some (_, c) => c () | none => true
  | .ret _ => false
  | .jmp .. | .unreachable => true) () c

def Cons.openAt (c : Cons) : Option Nat := do
  let retOf (c : Code) : Option Var := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
    | .let _ _ _ (.lit .erased) (_, k) => k ()
    | .ret v => some v
    | _ => catchall% none) () c
  let v ← retOf c.fin
  let k ← c.state.findIdx? fun q => (c.d.formals[q]?).any (·.x == v)
  guard (noEarlyRet c.d.name c.step && c.jps.all fun (_, _, _, b) => noEarlyRet c.d.name b)
  let others := c.state.eraseIdx k
  let extra := others.erase c.iP
  unless extra.isEmpty do
    let live ← LiveParams.live? c.d
    guard (extra.all fun p => (c.d.formals[p]?).any fun a => !live.contains a.x)
  unless others.contains c.iP do return k
  guard (!c.list)
  let as ← (c.d.formals[c.asP]?).map (·.x)
  let i ← (c.d.formals[c.iP]?).map (·.x)
  let defs := Version.lets {} c.d.body
  let incs := defs.fold (init := []) fun l x _ => if incOf defs x i then x :: l else l
  guard (idxOnly c.d.name as i c.iP incs c.d.body)
  return k

abbrev Key := Lean.Name × Nat

structure Phase where
  fn : Lean.Name
  ret : Place.TL
  stateTys : List Place.TL
  reads : List Nat := []
  openAt : Option Nat := none
  fin : List Operand → Option JoinId → M Code
  emit : List Operand → Operand → Option JoinId → (Key → List Operand → Option JoinId → M Code) → M Code

def Cons.phase (c : Cons) (k : Key) (f : Lean.Name) : Phase :=
  { fn := f, ret := c.d.ret, stateTys := c.stateTys, reads := c.reads, openAt := c.openAt,
    fin := fun st _ => Fuse.fin c (st.map (·.var))
    emit := fun st el rt rest => emitOp c (st.map (·.var)) el fun st' => rest k (st'.map Operand.of) rt }

structure PCtx where
  p : Decl
  phases : HashMap Key Phase
  key : Key
  chain : HashSet Var := {}
  jpAcc : HashMap JoinId Nat := {}
  accP : Nat := 0
  how : Nat := 0
  via : HashMap Lean.Name (Lean.Name × Nat) := {}
  tp : HashSet Lean.Name := {}
  retTo : Option JoinId := none
  outer : HashSet JoinId := {}
  nils : HashSet Var := {}
  jv : HashMap JoinId (HashMap Key JoinId) := {}

def PCtx.ofCons (p : Decl) (f : Lean.Name) (c : Cons) (chain : HashSet Var) (jpAcc : HashMap JoinId Nat) (accP : Nat) (how : Nat := 0)
    (via : HashMap Lean.Name (Lean.Name × Nat) := {}) : PCtx :=
  let k : Key := (c.d.name, c.asP)
  { p, phases := ({} : HashMap Key Phase).insert k (c.phase k f), key := k, chain, jpAcc, accP, how, via }

def guardEmit (tp : HashSet Lean.Name) (r : Var) (c : Code) : Option ((Code → Code) × Operand) := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let x t ct e (k0, k) =>
    match e, k0 with
    | .ctor 1 2 0 0 [(.obj 0, hd), (.obj 1, r')], .ret c => if r'.var == r && c.var == x && hd.var != r then some (id, hd) else none
    | _, _ =>
      if totalExpr tp e && !(Expr.vars e).contains r then (k ()).map fun (f, hd) => ((fun c => .let x t ct e (f c)), hd)
      else none
  | _ => none) () c

def produce (cx0 : PCtx) (ja0 : HashMap JoinId Var) (acc0 : Var) (st0 : List Operand) (c : Code) : M Code :=
  Code.walkP (ρ := PCtx × HashMap JoinId Var × Var × List Operand) (fun (cx, ja, acc, st) c0 fc => match fc with
  | .let x t ct e (k0, k) => do
    let some ph := cx.phases[cx.key]? | throw <| .text "internal: no consumer for the phase"
    let into (k' : Key) (rt : Option JoinId) : PCtx :=
      { cx with key := k', retTo := rt, outer := if rt == cx.retTo then cx.outer else ja.fold (fun s j _ => s.insert j) cx.outer }
    if cx.how != 3 then
      if finOf cx.how acc c0 then return ← ph.fin st cx.retTo
      if let some (fam, a, v) := emitOf (cx.how == 1) e then
        if a == acc then
          unless fam.all fun fam => ph.reads.all (· == fam) do throw <| .text "the producer and the consumer use different array types"
          if ja.toList.any (·.2 == x) then throw <| .text "the producer's push rebinds an array a join point reads"
          unless cx.chain.contains x do throw <| .text "the producer's push result is not in its chain"
          if cx.chain.contains v then throw <| .text "the producer pushes its array as an element"
          return ← ph.emit st ((emitVal (cx.how == 1) e).getD (.of v)) cx.retTo fun k' st' rt => k (into k' rt, ja, x, st')
    if let .call g xs := e then
      if g == cx.p.name then
        let call (ys : List Operand) (k' : Key) (st' : List Operand) (rt : Option JoinId) : M Code := do
          let some ph' := cx.phases[k']? | throw <| .text "internal: no consumer for the phase"
          let r' ← fresh
          return .let r' ph'.ret false (.call ph'.fn (ys ++ st')) (match rt with | some j => .jmp j [Operand.of r'] | none => .ret (Operand.of r'))
        if cx.how != 3 then
          let .ret r := k0 | throw <| .text "non-tail self call in the producer"
          unless r.var == x && (xs[cx.accP]?).map (·.var) == some acc && !(xs.eraseIdx cx.accP).any (cx.chain.contains ·.var) do throw <| .text "the producer's self call passes another array"
          return ← call (xs.eraseIdx cx.accP) cx.key st cx.retTo
        if let .ret r := k0 then
          if r == x then return ← call xs cx.key st cx.retTo
        let some (pre, hd) := guardEmit cx.tp x k0 | throw <| .text "non-tail self call in the producer"
        return pre (← ph.emit st hd cx.retTo (call xs))
      if let some (g', q) := cx.via[g]? then
        if (xs[q]?).map (·.var) == some acc && !(xs.eraseIdx q).any (cx.chain.contains ·.var) && cx.chain.contains x then
          let b' ← fresh
          let (t, st') := match ph.openAt with
            | some p => ((ph.stateTys[p]?).getD (Place.TL.lbFrame), st.set p (Operand.of b'))
            | none => (Place.TL.lbFrame, [Operand.of b'])
          return .let b' t false (.call g' (xs.eraseIdx q ++ st)) (← k (cx, ja, x, st'))
    if (Expr.vars e).any cx.chain.contains then throw <| .text "the producer uses its array otherwise than by push"
    if cx.how != 3 && x == acc then throw <| .text "the producer rebinds its array"
    let nils := match e with
      | .ctor 0 0 0 0 [] => cx.nils.insert x
      | .var y => if cx.nils.contains y then cx.nils.insert x else cx.nils
      | .lit _ | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => cx.nils
    return .let x t ct e (← k ({ cx with nils }, ja, acc, st))
  | .jp j ps jc (_, b) (_, k) => do
    let (ps', acc') : List (Var × Place.TL) × Var := match cx.jpAcc[j]? with
      | some p => (ps.eraseIdx p, (ps[p]?.map (·.1)).getD acc)
      | none => (ps, acc)
    if cx.how != 3 then
      if ps'.any (fun (q : Var × Place.TL) => q.1 == acc') then throw <| .text "a join point's parameter shadows the producer's array"
      if (cx.jpAcc[j]?).isSome && ja.toList.any (·.2 == acc') then
        throw <| .text "a join point's accumulator parameter takes the name of an array an outer join point reads"
      if (cx.jpAcc[j]?).isSome && !cx.chain.contains acc' then throw <| .text "a join point's accumulator parameter is not in the chain"
    let ja' := ja.insert j acc'
    let arm (k' : Key) : M (List (Var × Place.TL) × Code) := do
      let some ph := cx.phases[k']? | throw <| .text "internal: no consumer for the phase"
      let st' ← ph.stateTys.mapM fun _ => fresh
      return (ps' ++ st'.zip ph.stateTys, ← b ({ cx with key := k' }, ja', acc', st'.map Operand.of))
    let (ps0, b0) ← arm cx.key
    let vs ← cx.phases.foldM (init := ({} : HashMap Key JoinId)) fun m k' _ => do
      if k' == cx.key then return m.insert k' j else return m.insert k' (← freshJ)
    let mut r := Code.jp j ps0 jc b0 (← k ({ cx with jv := cx.jv.insert j vs }, ja', acc, st))
    for (kv, jv) in vs.toList do
      if kv != cx.key && jumpCount jv r > 0 then
        let (psv, bv) ← arm kv
        r := .jp jv psv jc bv r
    return r
  | .jmp j xs => do
    if cx.retTo.isSome && cx.outer.contains j then throw <| .text "the producer jumps out of an element's region of a right consumer"
    let xs' ← match cx.jpAcc[j]? with
      | some p => do
        unless (xs[p]?).map (·.var) == some acc do throw <| .text "a join point receives an older array"
        pure (xs.eraseIdx p)
      | none => do
        unless cx.how == 3 || ja[j]? == some acc do throw <| .text "a join point returns an older array"
        pure xs
    if xs'.any (cx.chain.contains ·.var) then throw <| .text "the producer passes its array to a join point"
    let some j' := (cx.jv[j]?).bind (·[cx.key]?) | throw <| .text "internal: a join point without a copy for the phase"
    return .jmp j' (xs' ++ st)
  | .cases x alts d => do
    if cx.chain.contains x then throw <| .text "the producer branches on its array"
    let alts' ← alts.mapM fun pa => return (pa.1, ← pa.2.2 (if pa.1 == 0 then { cx with nils := cx.nils.insert x } else cx, ja, acc, st))
    return .cases x alts' (← match d with | some (_, a) => some <$> a (cx, ja, acc, st) | none => pure none)
  | .ret x => do
    let some ph := cx.phases[cx.key]? | throw <| .text "internal: no consumer for the phase"
    if (cx.how != 3 && finOf cx.how acc (.ret x)) || (cx.how == 3 && cx.nils.contains x) then ph.fin st cx.retTo
    else throw .returnsOther
  | .unreachable => return .unreachable
  | .inc .. | .dec .. => throw <| .text "reference counts") (cx0, ja0, acc0, st0) c

structure OCtx where
  p : Decl
  f : Lean.Name
  c : Cons
  defs : HashMap Var Expr
  chain : HashSet Var
  i : Var
  sz : Var
  bs : Var
  szP : Nat
  iP : Nat
  bsP : Nat

def walkOver (cx : OCtx) (vals : HashMap Var Operand) (st : List Var) (c : Code) : M Code :=
  Code.walkP (ρ := HashMap Var Operand × List Var) (γ := M Code) (fun (vals, st) _ fc => match fc with
  | .let x t ct e (k, fk) => do
    if let some (_, a, j) := isUget e then
      if cx.chain.contains a then
        unless j == cx.i do throw <| .text "map reads another index"
        match vals[a]? with
        | some v => return .let x t ct (.var v) (← fk (vals, st))
        | none => return .let x t ct (Version.renameExpr (({} : HashMap Var Var).insert a cx.bs) e) (← fk (vals, st))
    if let some (fam, a, j, v) := isUset e then
      if cx.chain.contains a then
        unless j == cx.i do throw <| .text "map writes another index"
        unless cx.c.reads.all (· == fam) do throw <| .text "the producer and the consumer use different array types"
        return ← fk (vals.insert x ((usetVal e).getD (.of v)), st)
    if let .call g xs := e then
      if g == cx.p.name then
        let .ret r := k | throw <| .text "non-tail self call in the producer"
        unless r.var == x && (xs[cx.szP]?).map (·.var) == some cx.sz && (xs[cx.iP]?).any (incOf cx.defs ·.var cx.i) do
          throw <| .text "map's self call does not pass (sz, i+1)"
        let some a := xs[cx.bsP]? | throw <| .text "no array argument"
        unless cx.chain.contains a do throw <| .text "map's self call passes another array"
        let some el := vals[a.var]? | throw <| .text "an iteration of map writes nothing"
        return ← emitOp cx.c st el fun st' => do
          let r' ← fresh
          return .let r' (cx.c.d.ret.produced cx.c.d.ret.lay) false (.call cx.f (xs.set cx.bsP { a with var := cx.bs } ++ st'.map Operand.of)) (.ret (Operand.of r'))
    if (Expr.vars e).any cx.chain.contains then throw <| .text "map uses its array otherwise"
    return .let x t ct e (← fk (vals, st))
  | .jp j ps jc (_, b) (_, k) => do
    let st' ← cx.c.stateTys.mapM fun _ => fresh
    return .jp j (ps ++ st'.zip cx.c.stateTys) jc (← b (vals, st')) (← k (vals, st))
  | .jmp j xs => do
    if xs.any (cx.chain.contains ·.var) then throw <| .text "map passes its array to a join point"
    return .jmp j (xs ++ st.map Operand.of)
  | .cases x alts d => do
    if cx.chain.contains x then throw <| .text "map branches on its array"
    let alts' ← alts.mapM fun p => return (p.1, ← p.2.2 (vals, st))
    return .cases x alts' (← match d with | some (_, a) => some <$> a (vals, st) | none => pure none)
  | .ret _ => throw <| .text "map returns inside its loop"
  | .unreachable => return .unreachable
  | .inc .. | .dec .. => throw <| .text "reference counts") (vals, st) c

private def overChain (bs : Var) (body : Code) : HashSet Var :=
  let writes : Graph Var := (Version.lets {} body).fold (init := {}) fun g x e =>
    match isUset e with
    | some (_, a, _, _) => g.insert x [a]
    | none => g
  Graph.reachBack writes [bs]

def argHint? (defs : HashMap Var Expr) (binders : HashMap Var Place.TL) (a : Operand) : Option Place.Hint := do
  let t ← binders[a.var]?
  guard t.hint.isSome
  if let some (.prim f _) := defs[a.var]? then
    guard (Prim.emptyOf? f != some .arr)
  return t.annotation

def stateFormals (d : Decl) (state : List Nat) (xs : List Var) : List Decl.Param :=
  ((state.filterMap (d.formals[·]?)).zip xs).map fun (p, x) => { p with x }

def fuse (p : Decl) (pargs : List Operand) (defs : HashMap Var Expr) (binders : HashMap Var Place.TL) (c : Cons) (f : Lean.Name) (how : Nat := 0)
    (via : HashMap Lean.Name (Lean.Name × Nat) := {}) (accAt : Option Nat := none) : Except Why (Decl × List Operand) := do
  let st0 : Thunk St := Thunk.mk fun _ => { next := Decl.firstVar p, nextJ := p.firstJoin }
  let mk (keep : List Decl.Param) (body : Code) (stps : List Var) : Decl :=
    let formals := keep ++ stateFormals c.d c.state stps
    let ret := match (c.openAt.bind (c.state[·]?)).bind (c.d.formals[·]?) with
      | some p => if c.d.ret.hint.isSome then c.d.ret else c.d.ret.annotate p.tl.annotation
      | none => c.d.ret
    { name := f, formals, retHead := c.d.retHead, ret, body, shapes := p.shapes, internal := p.internal }
  let pushAt (accP : Nat) : Except Why (Decl × List Operand) := do
    let some (acc, _) := p.params[accP]? | throw <| .text "no such parameter"
    if (p.params.eraseIdx accP).any (·.1 == acc) then throw <| .text "another parameter of the producer has the accumulator's name"
    let some (chain, jpAcc) := pushChain (how == 1) acc p.body via | throw <| .text "internal: the accumulator's chain has no fixpoint"
    let run : M (List Var × Code) := do
      let stps ← c.stateTys.mapM fun _ => fresh
      let b ← produce (PCtx.ofCons p f c chain jpAcc accP how via) {} acc (stps.map Operand.of) p.body
      return (stps, b)
    let ((stps, b), _) ← run.run st0.get
    return (mk (p.formals.eraseIdx accP) b stps, pargs.eraseIdx accP)
  if let some q := accAt then return ← pushAt q
  let accs := (List.range pargs.length).filter fun q => (pargs[q]?.bind (defs[·.var]?)).any fun e =>
    if how == 1 then e matches .ctor 0 _ _ _ [] else (isEmpty e).isSome
  let pushTry : Except Why (Decl × List Operand) :=
    accs.foldl (fun r q => match r with | .ok _ => r | .error _ => pushAt q)
      (.error (if how == 1 then .noList else .noArray))
  if let .ok r := pushTry then return r
  let pushWhy := match pushTry with | .error e => e | .ok _ => .blank
  if how != 0 then throw pushWhy
  let .let t tty ct (.prim lt [i, sz]) (.cases t' alts none) := p.body
    | throw (.notMap pushWhy)
  unless Prim.numOp? .usize lt == some NumOp.decLt do throw (.notMap pushWhy)
  unless t == t' do throw <| .text "producer: not map's loop"
  let some (.ret bs) := alts.lookup 0 | throw (.notMap pushWhy)
  let some loop := alts.lookup 1 | throw <| .text "producer: not map's loop"
  let ps := p.params.map (·.1)
  let some iP := ps.idxOf? i.var | throw <| .text "producer: not map's loop"
  let some szP := ps.idxOf? sz.var | throw <| .text "producer: not map's loop"
  let some bsP := ps.idxOf? bs.var | throw <| .text "producer: not map's loop"
  let some bs0 := pargs[bsP]? | throw <| .text "producer: arguments"
  unless (pargs[iP]?).any (isLit0 defs ·.var) do throw <| .text "map does not start at 0"
  let szOk : Bool := match (pargs[szP]?).bind (defs[·.var]?) with | some e => (isSize e).any fun (_, a, u) => u && a == bs0.var | none => false
  unless szOk do
    throw <| .text "map's bound is not the size of its array"
  let chain := overChain bs.var p.body
  let cx : OCtx := { p, f, c, defs := Version.lets {} p.body, chain, i := i.var, sz := sz.var, bs := bs.var, szP, iP, bsP }
  let run : M (List Var × Code) := do
    let stps ← c.stateTys.mapM fun _ => fresh
    let done ← fin c stps
    let body ← walkOver cx {} stps loop
    return (stps, .let t tty ct (.prim lt [i, sz]) (.cases t' [(0, done), (1, body)] none))
  let ((stps, b), _) ← run.run st0.get
  let d := mk p.formals b stps
  let bsHint := ((argHint? defs binders bs0).map ((bs.var, ·))).toList
  return (d.addAnnotations bsHint, pargs)

end Hpl.Fuse
