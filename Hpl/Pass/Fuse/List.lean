module

import Hpl.Front.IRUtil
import Hpl.Front.CodeKit
import Hpl.Front.Fresh
import Hpl.Front.PrimSym
import Hpl.Spec.Fuse
public import Hpl.Pass.Fuse.Rep
import Hpl.Pass.Fuse.Clean
import Hpl.Pass.Fuse.Walk
import Hpl.Pass.ArrayLength
import Hpl.Pass.Cse
import Hpl.Pass.Inline
import Hpl.Front.WalkP
import Hpl.Front.TotalNs
open Gear

public section

namespace Hpl.Fuse

open Std (HashMap HashSet)
private def faPushBody (g : Lean.Name) (acc xs : Var) (h0 : List Var) (t0 px0 : Option Var) (c : Code) : Bool :=
  Code.walkP (ρ := List Var × Option Var × Option Var) (fun (h, t, px) _ fc => match fc with
  | .let y _ _ (.proj (.obj 0) z) (_, k) => z == xs && h.isEmpty && k ([y], t, px)
  | .let y yt _ (.conv c z) (_, k) => c.kind yt.key == .unbox && h.contains z && k (y :: h, t, px)
  | .let y _ _ (.proj (.obj 1) z) (_, k) => z == xs && t.isNone && k (h, some y, px)
  | .let y _ _ e@(.prim ..) (_, k) =>
    px.isNone && (match isPush e with | some (1, a, v) => a == acc && h.contains v | _ => false) && k (h, t, some y)
  | .let y _ _ (.call g' [a, b]) (.ret r, _) => r.var == y && g' == g && some a.var == px && some b.var == t
  | _ => catchall% false) (h0, t0, px0) c

private def isFaPushLoop (d : Decl) : Bool :=
  match d.params, d.body with
  | [(acc, _), (xs, _)], .cases xs' alts dflt =>
    let cons? := match alts, dflt with
      | [(0, .ret acc'), (1, c)], none => if acc' == acc then some c else none
      | [(0, .ret acc')], some c => if acc' == acc then some c else none
      | _, _ => none
    xs' == xs && cons?.any (faPushBody d.name acc xs [] none none)
  | _, _ => false

private def listMetadataUses (isList : Var → Bool) : Code → Bool
  | .let _ t _ _ _ => t.facts.inPlace.any (isList ·.2)
  | .jp _ ps jc .. => ps.any (fun (_, t) => t.facts.inPlace.any (isList ·.2)) ||
    (jc.mapVarsM (fun x => if isList x then none else some x)).isNone
  | _ => catchall% false

private def listTails (xs : Var) (body cons : Code) : Except Why (HashSet Var) := do
  let tails := (Version.lets {} cons).fold (init := ({} : HashSet Var)) fun s x e => match e with
    | .proj (.obj 1) y => if y == xs then s.insert x else s
    | _ => s
  if body.any (listMetadataUses (fun x => x == xs || tails.contains x)) then
    throw <| .listMismatch "the consumer keeps list metadata"
  return tails

private def listStep (tp tot : HashSet Lean.Name) (pTot : Bool) (g : Lean.Name) (xs : Var) (pP : Nat) (tails : HashSet Var) (c : Code) : Except Why Unit :=
  Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let x _ _ e (k0, k) => do
    match e with
    | .proj (.obj i) y => if y == xs && i < 2 then return ← k ()
    | .call g' ys =>
      if g' == g then
        let .ret r := k0 | throw <| .text "non-tail self call in the consumer"
        unless r == x && (ys[pP]?).any tails.contains && !(ys.eraseIdx pP).any (fun y => y == xs || tails.contains y) do
          throw <| .text "the consumer's self call does not pass the tail"
        return
    | _ => pure ()
    if (Expr.vars e).any (fun y => y == xs || tails.contains y) then throw <| .listMismatch "the consumer uses the list otherwise"
    if let some why := stepEff tp tot pTot e then throw why
    k ()
  | .jp _ _ _ (_, b) (_, k) => do b (); k ()
  | .jmp _ ys => if ys.any (fun y => y == xs || tails.contains y) then throw <| .text "the consumer passes the list to a join point" else return
  | .cases x alts d => do
    if x == xs || tails.contains x then throw <| .text "the consumer branches on the list"
    for pa in alts do pa.2.2 ()
    if let some (_, a) := d then a ()
  | .ret r => if !pTot then throw .earlyExit
      else if r == xs || tails.contains r then throw <| .text "the consumer returns the list" else return
  | .unreachable => return
  | .inc .. | .dec .. => throw <| .text "reference counts") () c

def listCons? (tp tot : HashSet Lean.Name) (pTot : Bool) (d : Decl) (pP : Nat) : Except Why Cons := do
  let some (xs, _) := d.params[pP]? | throw .blank
  let .cases xs' [(0, nil), (1, cons)] none := d.body | throw .blank
  unless xs' == xs do throw .blank
  if Version.mentions xs nil then throw <| .text "the consumer's result uses the list"
  let tails ← listTails xs d.body cons
  listStep tp tot pTot d.name xs pP tails cons
  return { d, asP := pP, iP := pP, stopP := pP, jps := [], step := cons, fin := nil, reads := [], list := true }

private def cntDecl (nat : Bool) : Decl :=
  { name := (Made.size.name .anonymous), made := [(.anonymous, .size)], formals := [{ x := 0, tl := .stated (.listOf .anyTy) .obj }, { x := 1, tl := .usize }, { x := 2, tl := .usize }], retHead := if nat then ``Nat else .anonymous, ret := if nat then Place.TL.nat else .usize,
    body := .let 3 (.bool) false (.prim `USize.decEq [1, 2]) <| .cases 3 [
      (0, .let 4 (.usize) false (.lit (.int .usize 1)) <| .let 5 (.usize) false (.prim `USize.add [1, 4]) <|
        .let 6 (if nat then Place.TL.nat else .usize) false (.call (Made.size.name .anonymous) [0, 5, 2]) (.ret 6)),
      (1, if nat then .let 7 Place.TL.nat false (.prim `USize.toNat [1]) (.ret 7) else .ret 1)] none }

private def tryCount (caller : Lean.Name) (uses : HashMap Var Nat) (defs : HashMap Var Expr) (r y : Var) (usz : Bool)
    (opened : HashMap Var (Lean.Name × List Operand)) : FM (Option (List (Var × Place.TL × Bool × Expr) × Expr)) := do
  let fs ← get
  let some (pn, pargs) := opened[y]? | return none
  let some pd := fs.decls[pn]? | return none
  unless uses.getD y 0 == 1 do return none
  let .ok c := consumer? fs.tp fs.total (fs.total.contains pn) (cntDecl !usz) 0 | return none
  let sfx := Made.fusion .fuse fs.nextF
  let .ok (fd0, pa) := fuse pd pargs defs fs.binders c (Fresh.pick fs.used (sfx.name pn)) | return none
  let fd := { fd0 with made := (pn, sfx) :: pd.made }
  modify fun (s : FSt) => { s with drop := s.drop.insert y, added := s.added.push fd, decls := s.decls.insert fd.name fd, nextF := s.nextF + 1, used := s.used.insert fd.name, nextV := s.nextV + 1, cnt := true, log := s.log.push (.atSite caller r pn (some (cntDecl true).name) (.fused (some fd.name))) }
  return some ([(fs.nextV, .usize, false, .lit (.int .usize 0))], .call fd.name (pa ++ [Operand.of fs.nextV]))

private def tryBuild (caller : Lean.Name) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (l y : Var) (pn : Lean.Name) (pargs : List Operand) :
    FM (Option (List (Var × Place.TL × Bool × Expr) × Expr)) := do
  let fs ← get
  let some pd0 := fs.decls[pn]? | return none
  if y != l && uses.getD y 0 != 1 then return none
  let (pre, pd, pargs) : List (Var × Place.TL × Bool × Expr) × Decl × List Operand :=
    match throughEntry pn fs.nextV ((pd0.params.map (·.1)).zip pargs |>.foldl (fun m (p, a) => m.insert p a) {}) [] pd0.body with
    | some (pre, q, ys) => match fs.decls[q]? with | some qd => (pre, qd, ys) | none => ([], pd0, pargs)
    | none => ([], pd0, pargs)
  let sfx := Made.fusion .builder fs.nextF
  let viasOf (_ : Unit) : List (Lean.Name × Nat × Decl) × HashSet Lean.Name := (Version.lets {} pd.body).fold (init := ([], fs.used)) fun (vs, u) _ e => match e with
    | .call q _ => if q == pd.name || vs.any (·.1 == q) then (vs, u) else
      match fs.decls[q]? with
      | some qd =>
        let qn := Fresh.pick u (sfx.name q)
        ((List.range qd.params.length).findSome? fun i =>
          match fuse qd [] {} {} (lbCons true) qn 0 {} (some i) with | .ok (qd', _) => some (q, i, { qd' with made := (q, sfx) :: qd.made }) | .error _ => none).elim (vs, u) (fun v => (v :: vs, u.insert qn))
      | none => (vs, u)
    | _ => (vs, u)
  let hint := (fs.binders[l]?.map (·.annotation)).getD .absent
  let link := hint.ty matches some (.adt _)
  let defs' := pre.foldl (fun m (v, _, _, e) => m.insert v e) defs
  let go (vu : List (Lean.Name × Nat × Decl) × HashSet Lean.Name) (how : Nat) :=
    let via : HashMap Lean.Name (Lean.Name × Nat) := vu.1.foldl (fun m (q, i, qd') => m.insert q (qd'.name, i)) {}
    (fuse pd pargs defs' fs.binders (if how == 1 || link || vu.1.isEmpty then lbConsLink hint else lbCons false) (Fresh.pick vu.2 (sfx.name pd.name)) how
      (if how == 1 || link then {} else via)).map fun (fd, a) => ({ fd with made := (pd.name, sfx) :: pd.made }, a)
  let startsEmpty := (List.range pargs.length).any fun q => (pargs[q]?.bind (defs'[·.var]?)).any fun e => (isEmpty e).isSome
  let none0 : List (Lean.Name × Nat × Decl) × HashSet Lean.Name := ([], fs.used)
  let (res, vias, usedV) : Except Why (Decl × List Operand) × List (Lean.Name × Nat × Decl) × HashSet Lean.Name :=
    if y != l then let vu := viasOf (); (go vu 0, vu) else match go none0 1 with
      | .ok x => (pure x, none0)
      | .error e1 =>
        let vu := if startsEmpty then viasOf () else none0
        match go vu 2 with
        | .ok x => (pure x, vu)
        | .error e2 => (throw (if e1 != .noList then e1 else
            if e2 != .noArray && (Version.lets {} pd.body).fold (init := false) (fun b _ e => b || e matches .prim `Array.toList _) then e2 else .blank), vu)
  let log (o : Outcome) := modify fun st => { st with log := st.log.push (.atSite caller l pd.name (some `_hpl_lb) o) }
  let res := if res.isOk && hint.ty.isSome && !link then .error .listLayout else res
  match res with
  | .ok (fd, args) =>
    log (.fused (some fd.name))
    let b := fs.nextV + pre.length
    let called := (Version.lets {} fd.body).fold (init := ({} : HashSet Lean.Name)) fun s _ e => match e with | .call q _ => s.insert q | _ => s
    let linked := (Version.lets {} fd.body).fold (init := false) fun a _ e => a || e matches .op (.lb .link) _
    let ent := Fresh.pick (usedV.insert fd.name) (Made.entry.name fd.name)
    let (own, callee) := if !linked || link then ([fd], fd.name) else
      match lbShared fd ent (Fresh.pick ((usedV.insert fd.name).insert ent) (Made.shared.name fd.name)) with
      | some (e, s) => ([fd, { s with made := (fd.name, .shared) :: fd.made }, { e with made := (fd.name, .entry) :: fd.made }], ent)
      | none => ([fd], fd.name)
    let ds := (vias.map (·.2.2)).filter (called.contains ·.name) ++ own
    modify fun (s : FSt) => { s with drop := if y != l then s.drop.insert y else s.drop, added := s.added ++ ds.toArray,
                                     decls := ds.foldl (fun m d => m.insert d.name d) s.decls, nextF := s.nextF + 1, nextV := b + 1,
                                     used := ds.foldl (fun u d => u.insert d.name) s.used }
    return some (pre ++ [(b, .lbFrame, false, .op (.lb .new) [])], .call callee (args ++ [Operand.of b]))
  | .error e =>
    if !e.isBlank then log (.kept e)
    return none

private structure LCons where
  d : Decl
  pP : Nat
  step : Code
  fin : Code
  calls : List (Key × Bool)

private def LCons.state (c : LCons) : List Nat := (List.range c.d.formals.length).filter (· != c.pP)
private def LCons.stateTys (c : LCons) : List Place.TL := c.state.filterMap fun p => (c.d.formals[p]?).map (·.tl)
private def LCons.ren (c : LCons) (st : List Operand) : HashMap Var Operand :=
  (c.state.filterMap fun p => (c.d.formals[p]?).map (·.x)).zip st |>.foldl (fun m (a, b) => m.insert a b) {}

private def peelPre (tp tot : HashSet Lean.Name) (pTot : Bool) (xs : Var) (c : Code) : (Code → Code) × Code := Code.walkP (ρ := Unit) (fun _ c fc => match fc with
  | .let x t ct e (_, k) =>
    if !(Expr.vars e).contains xs && (stepEff tp tot pTot e).isNone then
      let r := k ()
      ((fun c => .let x t ct e (r.1 c)), r.2)
    else (id, c)
  | _ => (id, c)) () c

private def lstep (tp tot : HashSet Lean.Name) (pTot : Bool) (isProg : Lean.Name → Bool) (xs : Var) (tails : HashSet Var)
    (tailJps : HashSet JoinId) (after : Bool) (c : Code) : Except Why (List (Key × Bool)) :=
  Code.walkP (ρ := HashSet JoinId × Bool) (fun (tailJps, after) _ fc => match fc with
  | .let x _ _ e (k0, k) => do
    let uses (y : Var) := y == xs || tails.contains y
    if let .proj (.obj _) y := e then
      if y == xs then return ← k (tailJps, after)
    if let .call g ys := e then
      if let some q := ys.findIdx? (tails.contains ·.var) then
        if after then throw <| .text "the consumer passes the tail twice"
        if (ys.eraseIdx q).any (uses ·.var) then throw <| .text "the consumer passes the list otherwise"
        unless isProg g do throw (.missingTail g)
        let tail := match k0 with | .ret r => r == x | _ => false
        return ((g, q), tail) :: (← k (tailJps, true))
    if (Expr.vars e).any uses then throw <| .listMismatch "the consumer uses the list otherwise"
    if !after then if let some why := stepEff tp tot pTot e then throw why
    k (tailJps, after)
  | .jp j _ _ (_, b) (_, k) => do
    let rb ← b (tailJps, after)
    let rk ← k (if rb.isEmpty then tailJps else tailJps.insert j, after)
    return rb ++ rk
  | .jmp j ys => do
    if ys.any (fun y => y == xs || tails.contains y) then throw <| .text "the consumer passes the list to a join point"
    if after && tailJps.contains j then throw <| .text "the consumer passes the tail twice"
    return []
  | .cases x alts d => do
    if x == xs || tails.contains x then throw <| .text "the consumer branches on the list"
    let mut r := []
    for pa in alts do r := r ++ (← pa.2.2 (tailJps, after))
    if let some (_, a) := d then r := r ++ (← a (tailJps, after))
    return r
  | .ret r => do
    if !after && !pTot then throw .earlyExit
    if r == xs || tails.contains r then throw <| .text "the consumer returns the list"
    return []
  | .unreachable => return []
  | .inc .. | .dec .. => throw <| .text "reference counts") (tailJps, after) c

def listArms {α : Type} : List (Nat × α) → Option α → Option (α × α)
  | [(0, n), (1, c)], none | [(1, c), (0, n)], none | [(1, c)], some n | [(0, n)], some c => some (n, c)
  | _, _ => none

private def lconsOf? (tp tot : HashSet Lean.Name) (pTot : Bool) (isProg : Lean.Name → Bool) (d : Decl) (pP : Nat) : Except Why LCons := do
  let some (xs, xt) := d.params[pP]? | throw .blank
  if (d.params.eraseIdx pP).any (·.1 == xs) then throw <| .text "another parameter of the consumer has the list's name"
  let (pre, rest) := peelPre tp tot pTot xs d.body
  let .cases xs' alts dflt := rest | throw .blank
  unless xs' == xs do throw .blank
  let some (nil, cons) := listArms alts dflt | throw .blank
  let tails ← listTails xs d.body cons
  let calls ← lstep tp tot pTot isProg xs tails {} false cons
  let fin := if !Version.mentions xs nil then nil else
    let n := Decl.firstVar d
    Code.let n (xt.produced .obj) false (.ctor 0 0 0 0 []) (Code.mapVars (.uses fun y => if y = xs then n else y) nil)
  return { d, pP, step := pre cons, fin := pre fin, calls }

private def lconsAll (tp tot : HashSet Lean.Name) (pTot : Bool) (decls : HashMap Lean.Name Decl) (k0 : Key) :
    Nat → List Key → List (Key × LCons) → Except Why (List (Key × LCons))
  | 0, _, _ => throw <| .text "too many phases"
  | fuel + 1, todo, acc => do
    match todo with
    | [] => return acc
    | k :: rest =>
      if k == k0 || acc.any (·.1 == k) then return ← lconsAll tp tot pTot decls k0 fuel rest acc
      let some d := decls[k.1]? | throw (.missingTail k.1)
      let c ← match lconsOf? tp tot pTot decls.contains d k.2 with
        | .ok c => pure c
        | .error e => throw (.tail k.1 e)
      lconsAll tp tot pTot decls k0 fuel (rest ++ c.calls.map (·.1)) (acc ++ [(k, c)])

private structure FStep where
  as : Var
  el : Operand
  tailJ : HashMap Key JoinId
  nonTail : Key → List Operand → JoinId → M Code
  state : HashMap Key (List Nat)

private instance : Inhabited FStep := ⟨{ as := 0, el := 0, tailJ := {}, nonTail := fun _ _ _ => pure .unreachable, state := {} }⟩

private def copyF (step : Option FStep) (retTo : Option JoinId)
    (ren0 : HashMap Var Operand) (jren0 : HashMap JoinId JoinId) (tails0 : HashSet Var) (c : Code) : M Code :=
  Code.walkP (ρ := HashMap Var Operand × HashMap JoinId JoinId × HashSet Var) (fun (ren, jren, tails) _ fc => match fc with
  | .let x t ct e (k0, k) => do
    if let some s := step then
      if let .proj (.obj i) a := e then
        if a == s.as then
          if i == 0 then return ← k (ren.insert x { var := s.el.var, cast := if ct then some t.ty else s.el.cast }, jren, tails)
          if i == 1 then return ← k (ren, jren, tails.insert x)
      if let .call g ys := e then
        if let some q := ys.findIdx? (tails.contains ·.var) then
          let some sp := s.state[(g, q)]? | throw <| .text "internal: a call on the tail of no phase"
          let st := sp.filterMap fun p => (ys[p]?).map (Version.substOp ren)
          if (match k0 with | .ret r => r == x | _ => false) then
            let some j := s.tailJ[(g, q)]? | throw <| .text "internal: no join point for a tail call"
            return .jmp j st
          let j ← freshJ
          let x' ← fresh
          let kc ← k (ren.insert x (.of x'), jren, tails)
          return .jp j [(x', t)] {} kc (← s.nonTail (g, q) st j)
    let x' ← fresh
    return .let x' t ct (Version.substExpr ren e) (← k (ren.insert x (.of x'), jren, tails))
  | .jp j ps jc (_, b) (_, k) => do
    let j' ← freshJ
    let ps' ← ps.mapM fun pa => do let p' ← fresh; return (pa.1, p', pa.2)
    let renB := ps'.foldl (fun m pa => m.insert pa.1 (.of pa.2.1)) ren
    return .jp j' (ps'.map fun pa => (pa.2.1, pa.2.2)) (jc.mapVars fun y => (renB.getD y (.of y)).var) (← b (renB, jren.insert j j', tails))
      (← k (ren, jren.insert j j', tails))
  | .jmp j xs => return .jmp (jren.getD j j) (xs.map (Version.substOp ren))
  | .cases x alts d => do
    let alts' ← alts.mapM fun pa => return (pa.1, ← pa.2.2 (ren, jren, tails))
    return .cases (Version.substOp ren x) alts' (← match d with | some (_, a) => some <$> a (ren, jren, tails) | none => pure none)
  | .ret x => return match retTo with | some j => .jmp j [Version.substOp ren x] | none => .ret (Version.substOp ren x)
  | .unreachable => return .unreachable
  | .inc .. | .dec .. => throw <| .text "reference counts") (ren0, jren0, tails0) c

private def finF (c : LCons) (st : List Operand) (retTo : Option JoinId) : M Code :=
  copyF none retTo (c.ren st) {} {} c.fin

private def emitF (cs : HashMap Key LCons) (c : LCons) (st : List Operand) (el : Operand) (retTo : Option JoinId)
    (rest : Key → List Operand → Option JoinId → M Code) : M Code := do
  let some (as, _) := c.d.params[c.pP]? | throw <| .text "no list parameter"
  let mut jps : List (JoinId × List (Var × Place.TL) × Code) := []
  let mut tailJ : HashMap Key JoinId := {}
  for (k, tail) in c.calls do
    if !tail || tailJ.contains k then continue
    let some cg := cs[k]? | throw <| .text "internal: a phase without its consumer"
    let j ← freshJ
    let st' ← cg.state.mapM fun _ => fresh
    jps := (j, st'.zip cg.stateTys, ← rest k (st'.map Operand.of) retTo) :: jps
    tailJ := tailJ.insert k j
  let fs : FStep := { as, el, tailJ, nonTail := fun k st j => rest k st (some j), state := cs.fold (fun m k c => m.insert k c.state) {} }
  let body ← copyF (some fs) retTo (c.ren st) {} {} c.step
  return jps.foldl (fun b (j, ps, r) => .jp j ps {} r b) body

private def LCons.phase (cs : HashMap Key LCons) (c : LCons) (f : Lean.Name) : Phase :=
  { fn := f, ret := c.d.ret, stateTys := c.stateTys, fin := finF c, emit := emitF cs c }

private def cseFused (G : Place.Types) (tp : HashSet Lean.Name) (d : Decl) : Decl :=
  (Cse.declWith G { call := fun _ => false, prim := fun f => (f.getPrefix == `Nat || inTotalNs f) && totalExpr tp (.prim f []), const := fun _ => false }
    (fun _ => false) d).1

private def fuseF (G : Place.Types) (tp : HashSet Lean.Name) (p : Decl) (pargs : List Operand) (defs : HashMap Var Expr) (cs : HashMap Key LCons)
    (fn : HashMap Key Lean.Name) (main : Key) (how : Nat) (made : List (Lean.Name × Made)) (first : St) : Except Why (List Decl × List Operand) := do
  let phases : HashMap Key Phase := cs.fold (fun m k c => match fn[k]? with | some f => m.insert k (c.phase cs f) | none => m) {}
  let one (accP : Option Nat) (chain : HashSet Var) (jpAcc : HashMap JoinId Nat) (acc : Var) (k : Key) : Except Why Decl := do
    let some c := cs[k]? | throw <| .text "internal: no consumer for the phase"
    let some f := fn[k]? | throw <| .text "internal: no function for the phase"
    let run : M (List Var × Code) := do
      let stps ← c.stateTys.mapM fun _ => fresh
      let b ← produce { p, phases, key := k, chain, jpAcc, accP := accP.getD 0, how, tp } {} acc (stps.map Operand.of) p.body
      return (stps, b)
    let ((stps, b), supply) ← run.run first
    let keep := match accP with | some q => p.formals.eraseIdx q | none => p.formals
    let formals := keep ++ stateFormals c.d c.state stps
    let (b, shapes) := if cs.size > 1 || c.calls.length > 1 then
        let (b, st) := (Inline.copy p.shapes {} {} Code.ret b).run { next := supply.next, nextJ := supply.nextJ }
        (b, (p.shapes.filter fun (x, _) => keep.any (·.x == x)) ++ st.shapes.toList)
      else (b, p.shapes)
    let d : Decl :=
      { name := f, formals, retHead := c.d.retHead, ret := c.d.ret.keepHint (!·.tupOnly),
        body := cancelCode {} (inlineJps b), shapes, made, internal := p.internal }
    return cseFused G tp d
  let all (accP : Option Nat) (chain : HashSet Var) (jpAcc : HashMap JoinId Nat) (acc : Var) : Except Why (List Decl) :=
    (main :: cs.fold (fun l k _ => if k == main then l else k :: l) []).mapM (one accP chain jpAcc acc)
  if how == 3 then return (← all none {} {} first.next, pargs)
  let accs := (List.range pargs.length).filter fun q => (pargs[q]?.bind (defs[·.var]?)).any fun e =>
    if how == 1 then e matches .ctor 0 _ _ _ [] else (isEmpty e).isSome
  let tryAt (q : Nat) : Except Why (List Decl × List Operand) := do
    let some (acc, _) := p.params[q]? | throw <| .text "no such parameter"
    if (p.params.eraseIdx q).any (·.1 == acc) then throw <| .text "another parameter of the producer has the accumulator's name"
    let some (chain, jpAcc) := pushChain (how == 1) acc p.body {} | throw <| .text "internal: the accumulator's chain has no fixpoint"
    return (← all (some q) chain jpAcc acc, pargs.eraseIdx q)
  accs.foldl (fun r q => match r with | .ok _ => r | .error _ => tryAt q)
    (.error (if how == 1 then .noList else .noArray))

private def tryF (fs : FSt) (cd : Decl) (pP : Nat) (pd : Decl) (pargs : List Operand) (defs : HashMap Var Expr) :
    Except Why (List Decl × List Operand) := do
  let pTot := fs.total.contains pd.name
  let k0 : Key := (cd.name, pP)
  let c0 ← lconsOf? fs.tp fs.total pTot fs.decls.contains cd pP
  let rest ← lconsAll fs.tp fs.total pTot fs.decls k0 16 (c0.calls.map (·.1)) []
  let cs : HashMap Key LCons := (rest.foldl (fun (m : HashMap Key LCons) (k, c) => m.insert k c) {}).insert k0 c0
  if (pd.params ++ cs.fold (fun (l : List (Var × Place.TL)) _ (c : LCons) => l ++ c.d.params) []).any (·.2.lay == lbTy) then throw .builder
  let (fn, _) := (k0 :: rest.map (·.1)).foldl (init := (({} : HashMap Key Lean.Name), fs.used)) fun (m, u) k =>
    let n := Fresh.pick u ((Made.fusion .fuse fs.nextF).name pd.name)
    (m.insert k n, u.insert n)
  let first : St := { next := pd.firstVar, nextJ := pd.firstJoin }
  let go (how : Nat) := fuseF fs.types fs.tp pd pargs defs cs fn k0 how ((pd.name, .fusion .fuse fs.nextF) :: pd.made) first
  match go 1 with
  | .ok r => return r
  | .error e1 => match go 2 with
    | .ok r => return r
    | .error e2 => match go 3 with
      | .ok r => return r
      | .error e3 => throw (.threeWays e1 e2 e3)

private structure Stepper where
  d : Decl
  how : Nat
  accP : Option Nat
  acc : Var
  state : List Nat
  tys : List Place.TL

private def copyLets (ren0 : HashMap Var Var) (k : HashMap Var Var → M Code) (c : Code) : M Code :=
  Code.walk (ρ := HashMap Var Var) (fun ren _ fc => match fc with
  | .let x t ct e ls => do
    let x' ← fresh
    return .let x' t ct (Version.renameExpr ren e) (← ls (ren.insert x x'))
  | _ => k ren) ren0 c

private def stepIter (tp : HashSet Lean.Name) (s : Stepper) (done : M Code) (yield : Operand → List Operand → M Code)
    (ren0 : HashMap Var Var) (jren0 : HashMap JoinId JoinId) (nils0 : HashSet Var) (pend0 : Option (Var × Operand)) (c : Code) : M Code :=
  Code.walkP (ρ := HashMap Var Var × HashMap JoinId JoinId × HashSet Var × Option (Var × Operand)) (fun (ren, jren, nils, pend) c0 fc => match fc with
  | .let x t ct e (k0, k) => do
    let state (ys : List Operand) := s.state.filterMap fun p => (ys[p]?).map (·.map fun y => ren.getD y y)
    let mine (y : Var) := y == s.acc || pend.any (·.1 == y)
    let skip := "rule Z: the pulled producer skips (a path calls itself without an element)"
    if s.how != 3 then
      if pend.isNone && finOf s.how s.acc c0 then return ← done
      if let some (_, a, v) := emitOf (s.how == 1) e then
        if a == s.acc then
          if pend.isSome then throw <| .text "rule Z: the pulled producer emits twice in a step"
          if mine v then throw <| .text "rule Z: the pulled producer emits its own list"
          return ← k (ren, jren, nils, some (x, (emitVal (s.how == 1) e).getD (.of v)))
    if let .call g ys := e then
      if g == s.d.name then
        let tail := match k0 with | .ret r => r == x | _ => false
        if s.how != 3 then
          unless tail do throw <| .text "rule Z: non-tail self call in the pulled producer"
          let some q := s.accP | throw <| .text "internal: a stepper's accumulator without its position"
          let some (a', v) := pend | throw (.text skip)
          unless (ys[q]?).map (·.var) == some a' && !(ys.eraseIdx q).any (mine ·.var) do throw <| .text "rule Z: the pulled producer's self call passes another list"
          return ← yield (v.map fun y => ren.getD y y) (state ys)
        if tail then throw (.text skip)
        let some (pre, hd) := guardEmit tp x k0 | throw <| .text "rule Z: non-tail self call in the pulled producer"
        return ← copyLets ren (fun ren' => yield (hd.map fun y => ren'.getD y y) (state ys)) (pre (.ret hd))
    if (Expr.vars e).any mine then throw <| .text "rule Z: the pulled producer uses its list otherwise than by its emits"
    if x == s.acc then throw <| .text "rule Z: the pulled producer rebinds its list"
    let x' ← fresh
    let nils := match e with
      | .ctor 0 0 0 0 [] => nils.insert x
      | .var y => if nils.contains y then nils.insert x else nils
      | .lit _ | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => nils
    return .let x' t ct (Version.renameExpr ren e) (← k (ren.insert x x', jren, nils, pend))
  | .jp j ps jc (_, b) (_, k) => do
    let j' ← freshJ
    let ps' ← ps.mapM fun pa => do let p' ← fresh; return (pa.1, p', pa.2)
    let renB := ps'.foldl (fun m pa => m.insert pa.1 pa.2.1) ren
    let jren := jren.insert j j'
    return .jp j' (ps'.map fun pa => (pa.2.1, pa.2.2)) (jc.mapVars fun y => renB.getD y y) (← b (renB, jren, nils, pend))
      (← k (ren, jren, nils, pend))
  | .jmp j ys => do
    if ys.any (fun y => y.var == s.acc || pend.any (·.1 == y.var)) then throw <| .text "rule Z: the pulled producer passes its list to a join point"
    return .jmp (jren.getD j j) (ys.map (·.map fun y => ren.getD y y))
  | .cases x alts d => do
    if x == s.acc then throw <| .text "rule Z: the pulled producer branches on its list"
    let alts' ← alts.mapM fun pa => return (pa.1, ← pa.2.2 (ren, jren, if pa.1 == 0 then nils.insert x else nils, pend))
    let dNils := if alts.any (·.1 == 0) then nils else nils.insert x
    return .cases (x.map fun y => ren.getD y y) alts' (← match d with | some (_, a) => some <$> a (ren, jren, dNils, pend) | none => pure none)
  | .ret x => do
    if (s.how != 3 && pend.isNone && finOf s.how s.acc (.ret x)) || (s.how == 3 && nils.contains x) then done
    else throw .zReturnsOther
  | .unreachable => return .unreachable
  | .inc .. | .dec .. => throw <| .text "reference counts") (ren0, jren0, nils0, pend0) c

private def scrutinizes (v : Var) (c : Code) : Bool := c.any fun
  | .cases x _ _ => x == v
  | _ => false

private def pullWalk (tp : HashSet Lean.Name) (s : Stepper) (cd : Decl) (q : Nat) (lk elem : Ty.Lean) (zn : Lean.Name)
    (lst0 : HashMap Var (List Var)) (cell0 : HashMap Var (Var × List Var)) (c : Code) : M Code :=
  Code.walkP (ρ := HashMap Var (List Var) × HashMap Var (Var × List Var)) (fun (lst, cell) c fc =>
  if listMetadataUses lst.contains c then throw <| .listMismatch "the consumer keeps list metadata"
  else match fc with
  | .let x t ct e (_, k) => do
    if let .proj (.obj i) a := e then
      if let some (el, st') := cell[a.var]? then
        if i == 0 then return .let x t ct (.var (Operand.of el)) (← k (lst, cell))
        if i == 1 then return ← k (lst.insert x st', cell)
    if let .call g ys := e then
      if g == cd.name then
        if let some st := (ys[q]?).bind (lst[·.var]?) then
          if (ys.eraseIdx q).any (lst.contains ·.var) then throw <| .text "rule Z: the consumer passes the pulled list at another position"
          return .let x t ct (.call zn (ys.take q ++ st.map Operand.of ++ ys.drop (q + 1))) (← k (lst, cell))
    if (Expr.vars e).any lst.contains then
      throw <| .text "rule Z: the consumer uses the pulled list otherwise than by `cases`, its head and its tail passed to its own call"
    return .let x t ct e (← k (lst, cell))
  | .jp j ps jc (_, b) (_, k) => return .jp j ps jc (← b (lst, cell)) (← k (lst, cell))
  | .jmp j ys => do
    if ys.any (lst.contains ·.var) then throw <| .text "rule Z: the consumer passes the pulled list to a join point"
    return .jmp j ys
  | .cases v alts d => do
    let some stv := lst[v.var]? | do
      let alts' ← alts.mapM fun ta => return (ta.1, ← ta.2.2 (lst, cell))
      return .cases v alts' (← match d with | some (_, a) => some <$> a (lst, cell) | none => pure none)
    match listArms alts d with
    | some ((nil0, nil), (_, cons)) => do
      if cell.contains v.var then return ← cons (lst, cell)
      let jd ← freshJ
      let jy ← freshJ
      let el ← fresh
      let st' ← s.tys.mapM fun _ => fresh
      let nilC ← if Version.mentions v.var nil0 then do
          let n ← fresh
          pure (.let n (.stated lk .obj) false (.ctor 0 0 0 0 []) (Code.mapVars (.uses fun y => if y = v.var then n else y) (← nil (lst.erase v.var, cell))))
        else nil (lst, cell)
      let consC ← cons (lst, cell.insert v.var (el, st'))
      let ren := (s.state.zip stv).foldl (init := ({} : HashMap Var Var)) fun m (p, w) =>
        match s.d.params[p]? with | some (y, _) => m.insert y w | none => m
      let step ← stepIter tp s (pure (.jmp jd [])) (fun e st'' => pure (.jmp jy (e :: st''))) ren {} {} none s.d.body
      return .jp jd [] {} nilC (.jp jy ((el, .stated elem .obj) :: st'.zip s.tys) {} consC step)
    | none => throw <| .text "rule Z: the consumer's `cases` on the pulled list is no list match"
  | .ret x => do
    if lst.contains x then throw <| .text "rule Z: the consumer returns the pulled list"
    return .ret x
  | .unreachable => return .unreachable
  | .inc .. | .dec .. => throw <| .text "reference counts") (lst0, cell0) c

private def pullZ (G : Place.Types) (tp : HashSet Lean.Name) (cd : Decl) (q : Nat) (s : Stepper) (zn : Lean.Name) : Except Why Decl := do
  let some (ys, ysTL) := cd.params[q]? | throw <| .text "no such parameter"
  let some elem := headKey? ysTL.key ys cd.body | throw <| .text "cannot derive the pulled element type"
  if (cd.params.eraseIdx q).any (·.1 == ys) then throw <| .text "another parameter of the consumer has the list's name"
  let run : M (List Var × Code) := do
    let sp ← s.tys.mapM fun _ => fresh
    let b ← pullWalk tp s cd q ysTL.key elem zn (({} : HashMap Var (List Var)).insert ys sp) {} cd.body
    return (sp, b)
  let ((sp, b), _) ← run.run { next := Decl.firstVar cd, nextJ := cd.firstJoin }
  let formals := cd.formals.take q ++ stateFormals s.d s.state sp ++ cd.formals.drop (q + 1)
  let d : Decl :=
    Decl.keepWants { cd with name := zn, formals,
                                 body := cancelCode {} (inlineJps b),
                                 shapes := cd.shapes.filter (·.1 != ys) } fun x _ => x != ys
  return cseFused G tp d

private def tryZ (G : Place.Types) (tp : HashSet Lean.Name) (cd : Decl) (q : Nat) (pd : Decl) (pargs : List Operand) (defs : HashMap Var Expr) (zn : Lean.Name) :
    Except Why (Decl × List Operand) := do
  let some (ys, _) := cd.params[q]? | throw .blank
  unless scrutinizes ys cd.body do throw .blank
  let mk (how : Nat) (accP : Option Nat) : Stepper :=
    let state := (List.range pd.formals.length).filter (some · != accP)
    { d := pd, how, accP, state, tys := state.filterMap fun p => (pd.formals[p]?).map (·.tl),
      acc := match accP.bind (pd.params[·]?) with | some (a, _) => a | none => Decl.firstVar pd }
  let one (s : Stepper) : Except Why (Decl × List Operand) := do
    return (← pullZ G tp cd q s zn, s.state.filterMap (pargs[·]?))
  let withAcc (how : Nat) (empty : Expr → Bool) (none_ : Why) : Except Why (Decl × List Operand) :=
    ((List.range pargs.length).filter fun p => (pargs[p]?.bind (defs[·.var]?)).any empty).foldl
      (fun r p => match r with | .ok _ => r | .error _ => one (mk how (some p))) (.error none_)
  match withAcc 1 (· matches .ctor 0 _ _ _ []) .noList with
  | .ok r => return r
  | .error e1 => match withAcc 2 (fun e => (isEmpty e).isSome) .noArray with
    | .ok r => return r
    | .error e2 => match one (mk 3 none) with
      | .ok r => return r
      | .error e3 => throw (.threeWays e1 e2 e3)

private def tryList (caller : Lean.Name) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (r : Var) (cd : Decl) (xs : List Operand)
    (opened : HashMap Var (Lean.Name × List Operand)) : FM (Option (List (Var × Place.TL × Bool × Expr) × Expr)) := do
  let fs ← get
  for (l0, pP) in xs.zipIdx do
    let l := l0.var
    let y := match defs[l]? with | some (.prim `Array.toList [_, y]) => y.var | _ => l
    let some (pn, pargs) := opened[y]? | continue
    let some pd0 := fs.decls[pn]? | continue
    let (pre, pd, pargs) : List (Var × Place.TL × Bool × Expr) × Decl × List Operand :=
      match throughEntry pn fs.nextV ((pd0.params.map (·.1)).zip pargs |>.foldl (fun m (p, a) => m.insert p a) {}) [] pd0.body with
      | some (pre, q, ys) => match fs.decls[q]? with | some qd => (pre, qd, ys) | none => ([], pd0, pargs)
      | none => ([], pd0, pargs)
    let log (o : Outcome) := modify fun st => { st with log := st.log.push (.atSite caller r pd.name (some cd.name) o) }
    let rr := ruleR fs.tp fs.total defs fs.nextV pre pd pargs
    if let some (.error e) := rr then log (.kept e); continue
    let pTot := fs.total.contains pd.name
    let (rc?, pre, pd, pargs) := match rr with
      | some (.ok (rc, pre', pd', pargs')) => (some rc, pre', pd', pargs')
      | _ => (none, pre, pd, pargs)
    if let some rc := rc? then
      if let (true, true, some acc, some n, some a) := (fs.native && pP == 1, isFaPushLoop cd, xs[0]?, pargs[rc.nP]?, pargs[(pd.formals.findIdx? (·.x == rc.el)).getD 0]?) then
        if let some (Expr.prim e [_]) := defs[acc.var]? then
          if isEmpty (Expr.prim e []) == some 1 && pd.params.any (·.1 == rc.el) && rc.el != (pd.formals[rc.nP]?.map (·.x)).getD rc.el
              && uses.getD l 0 == 1 && (y == l || uses.getD y 0 == 1) then
            let defs' : HashMap Var Expr := pre.foldl (fun m (v, _, _, e) => m.insert v e) defs
            let tys : HashMap Var Place.TL := pre.foldl (fun m (v, t, _, _) => m.insert v t) fs.binders
            let (cs, args) := FuseOp.faFill.sig.coerce (tys[·]?) (defs'[·]?) (fs.nextV + pre.length) [n, a]
            let pre := pre ++ cs
            log (.fused (some FuseOp.faFill.sig.name))
            modify fun (s : FSt) => { s with drop := ((if uses.getD acc.var 0 == 1 then s.drop.insert acc.var else s.drop).insert y).insert l, nextV := s.nextV + pre.length }
            return some (pre, .op (.fuse .faFill) args)
    let res : Except Why (Decl × List Operand) := do
      if rc?.isSome then throw .blank
      let c ← listCons? fs.tp fs.total (fs.total.contains pd.name) cd pP
      unless uses.getD l 0 == 1 && (y == l || uses.getD y 0 == 1) do throw <| .text "the list is used otherwise than as the consumer's input"
      if (pd.params ++ cd.params).any (·.2.lay == lbTy) then throw .builder
      let f := Fresh.pick fs.used ((Made.fusion .fuse fs.nextF).name pd.name)
      let go (how : Nat) := (fuse pd pargs (pre.foldl (fun m (v, _, _, e) => m.insert v e) defs) fs.binders c f how).map fun (fd, pa) =>
        ({ fd with made := (pd.name, .fusion .fuse fs.nextF) :: pd.made }, pa ++ c.state.filterMap (xs[·]?))
      if y != l then go 0 else
        match go 1 with
        | .ok x => pure x
        | .error e1 => match go 2 with
          | .ok x => pure x
          | .error e2 => throw (.reversedPush e1 e2)
    let res : Except Why (List Decl × List Operand) := match res with
      | .ok (fd, args) => .ok ([fd], args)
      | .error e =>
        if y != l then .error e else if uses.getD l 0 != 1 then .error (.text "the list is used otherwise than as the consumer's input") else
        match tryF (if pTot then { fs with total := fs.total.insert pd.name } else fs) cd pP pd pargs (pre.foldl (fun m (v, _, _, e) => m.insert v e) defs) with
        | .ok (ds, pa) => .ok (ds, pa ++ ((cd.formals.length |> List.range).filter (· != pP)).filterMap (xs[·]?))
        | .error e' => .error (if e'.isBlank then e else e')
    match res with
    | .ok (ds, args) =>
      let some fd := ds.head? | return none
      log (.fused (some fd.name))
      modify fun (s : FSt) => { s with drop := (s.drop.insert y).insert l, added := s.added ++ ds.toArray, decls := ds.foldl (fun m d => m.insert d.name d) s.decls,
                                       used := ds.foldl (fun u d => u.insert d.name) s.used, nextF := s.nextF + 1, nextV := s.nextV + pre.length,
                                       rep := s.rep || rc?.isSome }
      return some (pre, .call fd.name args)
    | .error e =>
      let z : Except Why (Decl × List Operand) := do
        if y != l || uses.getD l 0 != 1 then throw .blank
        unless lconsOf? fs.tp fs.total pTot fs.decls.contains cd pP matches .error .blank do throw .blank
        let zn := Fresh.pick fs.used ((Made.fusion .pull fs.nextF).name cd.name)
        let r ← tryZ fs.types fs.tp cd pP pd pargs (pre.foldl (fun m (v, _, _, e) => m.insert v e) defs) zn
        unless rc?.isSome || pTot do throw <| .text "rule Z: the pulled producer may panic or not terminate, and its steps after the consumer stops would not run"
        return r
      match z with
      | .ok (zd0, sa) =>
        let zd := { zd0 with made := (cd.name, .fusion .pull fs.nextF) :: cd.made }
        log (.fused (some zd.name))
        modify fun (s : FSt) => { s with drop := (s.drop.insert y).insert l, added := s.added.push zd, decls := s.decls.insert zd.name zd,
                                         used := s.used.insert zd.name, nextF := s.nextF + 1, nextV := s.nextV + pre.length, rep := s.rep || rc?.isSome }
        return some (pre, .call zd.name (xs.take pP ++ sa ++ xs.drop (pP + 1)))
      | .error ez => log (if !ez.isBlank then .kept ez else if e.isBlank then .unpaired else .kept e)
  return none

private def rwLet (caller : Lean.Name) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (opened : HashMap Var (Lean.Name × List Operand))
    (x : Var) (e : Expr) : FM (List (Var × Place.TL × Bool × Expr) × Option Expr × HashMap Var (Lean.Name × List Operand)) := do
  if let .call g xs := e then
    let fs ← get
    if let some cd := fs.decls[g]? then
      let cd := if opened.isEmpty then cd else (fs.consumerInstance? cd x xs).getD cd
      if let some (pre, e') ← tryFuse caller defs uses x cd xs opened then
        return (pre, some e', {})
      if let some (pre, e') ← tryList caller defs uses x cd xs opened then
        return (pre, some e', {})
    if (← get).lb then
      if let some (pre, e') ← tryBuild caller defs uses x x g xs then
        return (pre, some e', {})
    let isProg := (← get).decls.contains g
    return ([], none, if isProg then ({} : HashMap _ _).insert x (g, xs) else {})
  if let some (_, y, usz) := isSize e then
    if let some lit := defs[y]?.bind (ArrayLength.emptySize? usz) then
      return ([], some (.lit lit), opened)
    if let some (pre, e') ← tryCount caller uses defs x y usz opened then
      return (pre, some e', {})
  if let .prim f xs := e then
    if let (true, `Array.toList, [_, y]) := ((← get).lb, f, xs) then
      if let some (pn, pargs) := opened[y.var]? then
        if let some (pre, e') ← tryBuild caller defs uses x y.var pn pargs then
          return (pre, some e', {})
  return ([], none, if totalExpr (← get).tp e then opened else {})

private def exitsOf (inner0 : HashSet JoinId) (c : Code) : List (Option (JoinId × List Operand)) :=
  Code.walk (ρ := HashSet JoinId) (fun inner _ fc => match fc with
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k inner
  | .jp j _ _ b k => b (inner.insert j) ++ k (inner.insert j)
  | .cases _ alts d => alts.foldl (fun l p => l ++ p.2 inner) (match d with | some c => c inner | none => [])
  | .jmp j xs => if inner.contains j then [] else [some (j, xs)]
  | .ret _ => [none]
  | .unreachable => []) inner0 c

private def jmpRet (j : JoinId) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { jmp := fun _ j' xs => if j == j' then (match xs with | [v] => .ret v | _ => .jmp j' xs) else .jmp j' xs }) () c

private def tryInline (caller : Lean.Name) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (opened : HashMap Var (Lean.Name × List Operand))
    (code : Code) : FM (Option Code) := do
  let .cases y0 _ none := code | return none
  let y := y0.var
  let some (pn, pargs) := opened[y]? | return none
  let fs ← get
  let some pd := fs.decls[pn]? | return none
  unless countUse y code == uses.getD y 0 do return none
  let some cd := fs.decls[caller]? | return none
  let tys := fs.callerTys
  let exits := exitsOf {} code
  let (body, ret, after) : Code × Place.TL × (Var → Code) ← match exits.head? with
    | some (some (j, [_])) =>
      let some [(_, t)] := fs.callerJps.get[j]? | return none
      unless exits.all (fun e => match e with | some (j', [_]) => j' == j | _ => false) do return none
      pure (jmpRet j code, t, fun v => .jmp j [Operand.of v])
    | some none =>
      unless exits.all (·.isNone) do return none
      pure (code, cd.ret, fun v => .ret (Operand.of v))
    | _ => return none
  let bd := code.foldTL (fun s x _ => s.insert x) ({} : HashSet Var)
  let fv := ((countUses {} code).fold (fun l v _ => if v != y && !bd.contains v then v :: l else l) []).mergeSort (· ≤ ·)
  let some fvTys := fv.mapM (tys[·]?) | return none
  let some yTy := tys[y]? | return none
  let c0 : Decl := { name := Fresh.pick fs.used (Made.inl.name caller), made := (caller, .inl) :: cd.made, formals := { x := y, tl := yTy } :: (fv.zip fvTys).map Decl.Param.plain, ret := ret.annotate .absent, body }
  let log (o : Outcome) := modify fun st => { st with log := st.log.push (.atSite caller y pn (some `cases) o) }
  match tryF fs c0 0 pd pargs defs with
  | .ok (ds, pa) =>
    let some fd := ds.head? | return none
    log (.fused (some fd.name))
    let v := fs.nextV
    modify fun (s : FSt) => { s with drop := s.drop.insert y, added := s.added ++ ds.toArray, decls := ds.foldl (fun m d => m.insert d.name d) s.decls,
                                     used := ds.foldl (fun u d => u.insert d.name) s.used, nextF := s.nextF + 1, nextV := s.nextV + 1 }
    return some (.let v ret false (.call fd.name (pa ++ fv.map Operand.of)) (after v))
  | .error e =>
    if (e matches .reversedPush .. | .threeWays ..) && !e.noProducer then log (.kept e)
    return none

def rw (caller : Lean.Name) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (opened0 : HashMap Var (Lean.Name × List Operand)) (c : Code) : FM Code :=
  Code.walk (ρ := HashMap Var (Lean.Name × List Operand)) (fun opened c fc => match fc with
  | .let x t ct e k => do
    let r ← rwLet caller defs uses opened x e
    let decls := (← get).decls
    let t := match ct, r.2.1 with
      | false, some (.call g _) => t.withKey (t.key.refineRead (decls[g]?.map (·.ret.key.eraseVars)))
      | _, _ => t
    let k' ← k r.2.2
    return r.1.foldr (fun (v, t', ct', e) k => Code.let v t' ct' e k) (match r.2.1 with | some e' => .let x t ct e' k' | none => .let x t ct e k')
  | .jp j ps jc b k => return .jp j ps jc (← b {}) (← k opened)
  | .cases x alts d => do
    if let some c ← tryInline caller defs uses opened c then return c
    let alts' ← alts.mapM fun p => return (p.1, ← p.2 {})
    return .cases x alts' (← match d with | some a => some <$> a {} | none => pure none)
  | .inc x n k => return .inc x n (← k opened)
  | .dec x k => return .dec x (← k opened)
  | .jmp .. | .ret _ | .unreachable => return c) opened0 c

private def zipName (p : Lean.Name) : Lean.Name := Made.zip.name p

private def zipWalk (f f' : Lean.Name) (ps : List Var) («as» i cs : Var) (csP : Nat) (defs : HashMap Var Expr) (rt : Place.TL) (rd0 : Bool) (c : Code) : StateT Var Option Code :=
  Code.walkP (ρ := Bool) (fun rd _ fc => match fc with
  | .let x t ct e (k0, k) => do
    if let some (_, a, v) := isPush e then
      if a == cs then
        let .let r tr ct' (.call g xs) (.ret r') := k0 | failure
        let some i' := xs[ps.idxOf i]? | failure
        let one := match defs[i'.var]? with | some (.prim g [a, o]) => if Prim.numOp? .nat g == some NumOp.add && a.var == i then defs[o.var]? else none | _ => none
        unless g == f && r == r'.var && xs.length == ps.length && one matches some (.lit (.nat 1)) do failure
        unless (ps.zip xs).all fun pa => if pa.1 == cs then pa.2.var == x else pa.1 == i || pa.2.var == pa.1 do failure
        let .prim _ (er :: _) := e | failure
        let vOp := (emitVal false e).getD (Operand.of v)
        let asP := ps.idxOf «as»
        return .let x t ct (if rd then .prim `Array.set [er, Operand.of «as», Operand.of i, vOp, er] else .prim `Array.set! [er, Operand.of «as», Operand.of i, vOp]) <| .let r tr ct' (.call f' ((xs.set asP { (xs[asP]?).getD (Operand.of x) with var := x }).eraseIdx csP)) (.ret r')
    let reads := match e with
      | .prim g (_ :: a :: j :: _) => if Prim.op? g == some (.arr .arr .get) then a == «as» && j == i else (isSize e).any (·.2.1 == «as»)
      | e => (isSize e).any (·.2.1 == «as»)
    if (Expr.vars e).contains cs || ((Expr.vars e).contains «as» && !reads) then failure
    return .let x t ct e (← k (rd || match e with | .prim g (_ :: a :: j :: _) => Prim.op? g == some (.arr .arr .get) && a == «as» && j == i | _ => false))
  | .ret x => do
    unless x == cs do failure
    let v ← Supply.takeN .var 2
    return .let v (.erased) false (.lit .erased) <| .let (v + 1) rt false (.prim `Array.shrink [Operand.of v, Operand.of «as», Operand.of i]) (.ret (Operand.of (v + 1)))
  | .cases x alts d => do
    if x == cs || x == «as» then failure
    return .cases x (← alts.mapM fun pa => return (pa.1, ← pa.2.2 rd)) (← d.mapM (·.2 rd))
  | .jp j qs jc (_, b) (_, k) => return .jp j qs jc (← b false) (← k rd)
  | .jmp j xs => if xs.any (·.var == cs) || xs.any (·.var == «as») then failure else pure (.jmp j xs)
  | .unreachable | .inc .. | .dec .. => failure) rd0 c

private def zipLoop (used : HashSet Lean.Name) (zips : HashMap Lean.Name Lean.Name) (d : Decl) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (xs : List Operand) :
    Option (Decl × Nat) := do
  guard (d.ret.lay == .obj && d.ret.want matches some (.arr _))
  let empty (x : Operand) := (defs[x.var]?.bind isEmpty).isSome && uses.getD x.var 0 == 1
  let zero (x : Operand) := defs[x.var]? matches some (.lit (.nat 0))
  guard (xs.any empty && xs.any zero)
  let bodyDefs := Version.lets {} d.body
  let pushed := bodyDefs.fold (init := ({} : HashSet Var)) fun s _ e => match isPush e with
    | some (_, v, _) => s.insert v
    | none => s
  let (acc, csP) ← d.formals.zipIdx.find? fun (p, _) => pushed.contains p.x
  guard (acc.tl.lay == .obj && acc.tl.want == d.ret.want && xs[csP]?.any empty)
  let ps := d.formals.map (·.x)
  let («as», i) ← bodyDefs.fold (init := none) fun (r : Option (Var × Var)) _ e => match e with
    | .prim g (_ :: a :: j :: _) =>
      if Prim.op? g == some (.arr .arr .get) && a.var != acc.x && ps.contains j.var &&
          d.formals.any (fun p => p.x == a.var && p.tl.want == acc.tl.want) && r.all (ps.idxOf a.var < ps.idxOf ·.1) then some (a.var, j.var) else r
    | _ => r
  guard (xs[ps.idxOf i]?.any zero)
  let rt ← d.params.lookup «as»
  guard (rt.lay == .obj)
  let result := (rt.produced .obj).annotate acc.tl.annotation
  let zn := match zips[d.name]? with | some z => z | none => Fresh.pick used (zipName d.name)
  let (body, _) ← (zipWalk d.name zn ps «as» i acc.x csP bodyDefs result false d.body).run d.firstVar
  some ({ d with name := zn, made := (d.name, .zip) :: d.made,
                 formals := (d.formals.eraseIdx csP).map (fun p => { p with borrowed := p.borrowed && p.x != «as» }),
                 body, writes := {} }, csP)

structure ZSt where
  made : Array (Lean.Name × Decl) := #[]
  used : HashSet Lean.Name
  zips : HashMap Lean.Name Lean.Name
  hit : Bool := false

def zipCalls (decls : HashMap Lean.Name Decl) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (c : Code) : StateM ZSt Code :=
  Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => do
    let k ← k
    let .call g xs := e | return .let x t ct e k
    let some gd := decls[g]? | return .let x t ct e k
    let zs ← get
    let some (zd, csP) := zipLoop zs.used zs.zips gd defs uses xs | return .let x t ct e k
    set (if zs.zips.contains g then { zs with hit := true }
      else { zs with made := zs.made.push (g, zd), used := zs.used.insert zd.name, zips := zs.zips.insert g zd.name, hit := true })
    return .let x t ct (.call zd.name (xs.eraseIdx csP)) k }) () c

end Hpl.Fuse
