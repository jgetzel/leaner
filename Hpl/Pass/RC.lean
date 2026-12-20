module

import Std.Data.HashMap.AdditionalOperations
import Hpl.Front.CodeKit
public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
public import Hpl.Pass.RCLifetime
public import Hpl.Pass.UniqueTypes
public import Hpl.Front.IRUtil
public import Hpl.Pass.Reuse
import Hpl.Front.Analysis
public import Hpl.Front.WalkP
public import Hpl.Pass.Operands
import Hpl.Pass.RCTab
import Hpl.Pass.Unique.Roots
import Hpl.Front.Par
import Hpl.Front.PrimSym
public import Hpl.Front.Spec.Key
import Hpl.Front.DeclEq
open Gear

public section

namespace Hpl.RC

def Ctx.obj (c : Ctx) (x : Var) : Bool := c.objs.contains x
def Ctx.owned (c : Ctx) (x : Var) : Bool := c.objs.contains x && !c.unowned.contains x

def uses (c : Ctx) (e : Expr) : List Var × List Var :=
  e.foldrOperands ([], []) fun x r (os, bs) =>
    if !c.obj x.var then (os, bs) else match r.owned? c.masks with
      | some true => (x.var :: os, bs)
      | some false => (os, x.var :: bs)
      | none => (os, bs)

private def Provenance.borrowed? (c : Ctx) (e : Expr) (rewrite : Bool) : Provenance → Option Expr
  | .borrowed | .projection _ | .field _ | .capture _ | .borrowedRead _ => some e
  | .borrowable _ b _ => if rewrite then some b else constant
  | .owned | .ownedRead _ | .alias _ => constant
where
  constant : Option Expr := match e with
    | .prim f _ => if c.consts.contains f then some e else none
    | _ => none

def live (c : Ctx) (jps : Std.HashMap JoinId VarSet) (code : Code) : VarSet :=
  let A : Analysis (Analysis.T Id VarSet) Unit VarSet VarSet := {
    node := fun _ _ fc => match fc with
      | .let x _ _ e (_, k) => do let (o, b) := uses c e; return insertAll ((← k ()).erase x) (o ++ b)
      | .cases x alts dflt => do
        let s ← alts.foldlM (fun s p => return s.union (← p.2.2 ())) (← match dflt with | some (_, a) => a () | none => pure {})
        return insertAll s ([x.var].filter c.obj)
      | .ret x => return insertAll {} ([x.var].filter c.obj)
      | .unreachable | .jp .. | .jmp .. => return {}
      | .inc x _ (_, k) | .dec x (_, k) => return (← k ()).insert x
    jump := fun _ _ xs e => pure (e, insertAll (e.getD {}) ((xs.map (·.var)).filter c.obj))
    jp := Analysis.back fun p lb => p.ps.foldl (fun s (q, _) => s.erase q) lb }
  (A.run () code).run' jps

def incs (x : Var) (n : Nat) (k : Code) : Code := if n == 0 then k else .inc x n k

def decs (xs : List Var) (k : Code) : Code := xs.foldr (fun x k => .dec x k) k

def incCount (owned : Bool) (n : Nat) (keep : Bool) : Nat :=
  if !owned || keep then n else n - 1

private def rescue (children : Graph Var) (bor : VarSet) (ending : List Var) (needed : Var → Bool) : List Var × VarSet :=
  if bor.isEmpty || ending.isEmpty then ([], bor) else
  let roots := ending.flatMap (children.getD · [])
  if roots.isEmpty then ([], bor) else
  let lost := Graph.reach children roots (!bor.contains ·)
  let keep := match lost.toList.filter needed with
    | [] => []
    | [z] => [z]
    | zs => let keep := insertAll {} zs; bor.toList.filter keep.contains
  (keep, lost.fold (·.erase ·) bor)

private structure RCUse where
  var : Var
  count : Nat
  borrowed : Bool
  last : Bool

private def rcUses (os bs : List Var) (after : VarSet) : List RCUse :=
  let counts := os.foldl (init := ({} : Std.HashMap Var Nat)) fun m y => m.insert y (m.getD y 0 + 1)
  let borrowed := insertAll {} bs
  (dedup (os ++ bs)).map fun y => ⟨y, counts.getD y 0, borrowed.contains y, !after.contains y⟩

private abbrev RCPlan := VarSet × (VarSet → VarSet → Code)

def rcL (c : Ctx) (jps : Std.HashMap JoinId VarSet) (code : Code) : VarSet × (VarSet → Code) :=
  let children : Graph Var := c.derived.fold (init := {}) fun m y p => m.insert p (y :: m.getD p [])
  let A : Analysis (Analysis.T Id VarSet) Ctx VarSet RCPlan := {
    node := fun c _ fc => match fc with
      | .let x ty ct e (_, k) => do
        let (after, kf) ← k c
        let (os, bs) := uses c e
        let ys := rcUses os bs after
        let used := after.contains x
        return (insertAll (after.erase x) (os ++ bs), fun live bor =>
        let ending := ys.filterMap fun y => if y.last && c.owned y.var && !bor.contains y.var then some y.var else none
        let (res, bor) := rescue children bor ending live.contains
        let own y := c.owned y && !bor.contains y
        let src := provenance (defOk c.unowned c.stable) e
        let obj := c.obj x
        let derivedHere := src.parent?.any fun p =>
          c.derived[x]? == some p && !ending.contains p && match src with
            | .borrowable .. => obj && own p
            | .capture _ => obj && (own p || bor.contains p)
            | _ => own p || bor.contains p
        let borrowed := src.borrowed? c e (obj && (derivedHere || c.unowned.contains x))
        let released := ys.filterMap fun y => if y.last && y.borrowed && own y.var then some y.var else none
        let counts := ys.filterMap fun y =>
          let n := incCount (own y.var) y.count (!y.last || y.borrowed)
          if n == 0 then none else some (y.var, n)
        let live := ys.foldl (fun s y => if y.last then s.erase y.var else s) live
        let live := if used then live.insert x else live
        let k' := kf live (if derivedHere && used then bor.insert x else bor)
        let resUse : Code → Code := fun k =>
          if !obj || derivedHere then k
          else if borrowed.isSome then (if used && c.owned x then .inc x 1 k else k)
          else if used then k else .dec x k
        res.foldr (fun z k => .inc z 1 k) <| counts.foldr (fun (y, n) k => .inc y n k)
          (.let x ty ct (borrowed.getD e) (resUse (decs released.reverse k'))))
      | .cases x alts dflt => do
        let ras ← alts.mapM fun p => return (p.1, ← p.2.2 c)
        let rd ← dflt.mapM (·.2 c)
        let all := insertAll (ras.foldl (fun s (_, (la, _)) => s.union la) ((rd.map (·.1)).getD {})) ([x.var].filter c.obj)
        return (all, fun _ bor =>
        let branch (r : RCPlan) : Code :=
          let (la, af) := r
          let dying := all.toList.filter fun y => c.owned y && !bor.contains y && !la.contains y
          let (res, bor) := rescue children bor dying la.contains
          res.foldr (fun z k => .inc z 1 k) (decs dying (af la bor))
        .cases x (ras.map fun (t, r) => (t, branch r)) (rd.map branch))
      | .ret x => pure (insertAll {} ([x.var].filter c.obj), fun _ bor => if c.obj x && (!c.owned x || bor.contains x) then .inc x.var 1 (.ret x) else .ret x)
      | .unreachable | .jp .. | .jmp .. => pure ({}, fun _ _ => .unreachable)
      | .inc x n (_, k) => do
        let (l, kf) ← k c
        let used := l.contains x
        return (l.insert x, fun live bor => .inc x n (kf (if used then live else live.erase x) bor))
      | .dec x (_, k) => do
        let (l, kf) ← k c
        let used := l.contains x
        return (l.insert x, fun live bor => .dec x (kf (if used then live else live.erase x) bor))
    jump := fun c j xs e =>
      let after := e.getD {}
      pure (e, insertAll after ((xs.map (·.var)).filter c.obj), fun _ bor =>
      let lent := c.jlent.getD j []
      let res := bor.toList.filter fun z => c.obj z && after.contains z && !lent.contains z
      let rel := lent.filter fun z => c.owned z && !bor.contains z
      let os := match c.jpar[j]? with
        | some ps => if ps.length == xs.length then (xs.zip ps).filterMap (fun ((x, p) : Operand × Var) => if c.unowned.contains p then none else some x.var) else xs.map Operand.var
        | none => xs.map Operand.var
      let ys := rcUses (os.filter c.obj) [] after
      res.foldr (fun z k => .inc z 1 k) <| ys.foldr (fun y k => incs y.var (incCount (c.owned y.var && !bor.contains y.var) y.count (!y.last)) k) (decs rel (.jmp j xs)))
    jp := fun c p k b => do
      let c := { c with jpar := c.jpar.insert p.j (p.ps.map (·.1)) }
      let ((lb, bf), _) ← b c none
      let lj := p.ps.foldl (fun s (q, _) => s.erase q) lb
      let lent := lj.toList.filter fun z => c.obj z && c.derived[z]?.any fun q => lj.contains q && c.owned q
      let ((lk, kf), _) ← k { c with jlent := c.jlent.insert p.j lent } (some lj)
      return (lk, fun live bor =>
      let dead := (p.ps.map (·.1)).filter fun q => c.owned q && !lb.contains q
      .jp p.j p.ps (.ofCounts (p.ps.map fun (q, _) => if c.owned q then 1 else 0)) (decs dead (bf lb (insertAll {} lent))) (kf live bor)) }
  let (live, build) := (A.run c code).run' jps
  (live, build live)

def putOpt {α} (m : Std.HashMap Var α) (x : Var) : Option α → Std.HashMap Var α
  | some v => m.insert x v
  | none => m.erase x

def isStrLit : Expr → Bool
  | .lit (.str _) => true
  | _ => false

def eraseAll {α} (m : Std.HashMap Var α) (ps : List (Var × Place.TL)) : Std.HashMap Var α := ps.foldl (fun m p => m.erase p.1) m

def staticBoxes (iop : Lean.Name → Option String) (lits : Std.HashMap Var UInt64) (vals : Std.HashMap Var SVal := {})
    (iw : Std.HashMap Var Int := {}) (c : Code) : Code :=
  Code.walk (fun (lits, vals, iw) c fc => match fc with
    | .let x t ct e k =>
      let r := staticExpr lits vals iw t.key e
      let iw' := putOpt iw x (intWord iop vals iw e)
      let k := k (putOpt lits x (litBits e), putOpt vals x r.2, iw')
      if isStrLit r.1 && !Version.mentions x k then k else .let x t ct r.1 k
    | .jp j ps jc b k => .jp j ps jc (b (eraseAll lits ps, eraseAll vals ps, eraseAll iw ps)) (k (lits, vals, iw))
    | .cases x alts d => .cases x (alts.map fun p => (p.1, p.2 (lits, vals, iw))) (d.map (· (lits, vals, iw)))
    | .inc x n k => .inc x n (k (lits, vals, iw))
    | .dec x k => .dec x (k (lits, vals, iw))
    | .jmp .. | .ret _ | .unreachable => c) (lits, vals, iw) c

section
set_option linter.unusedSimpArgs false

end

attribute [irreducible] staticBoxes

def reuseOf (old : Var) (cls : Nat) (key : Ty.Lean) : Expr → Option Expr
  | .conv cv y => if cv.kind key == .box && boxClass cv.held == some cls then some (.conv { cv with mode := .reuse (Operand.of old) } y) else none
  | _ => none

def placeReuse (old : Var) (cls : Nat) (S : List JoinId) (bx : Std.HashMap Var Nat) (c : Code) : Code × Bool × Bool :=
  Code.walkP (fun (S, bx) c fc => match fc with
    | .let x t ct e (k0, k) =>
      match (reuseOf old cls t.key e).filter fun _ => !S.any (k0.jumpsTo ·) with
      | some e' => (.let x t ct e' k0, true, true)
      | none =>
        let bx := match e with
          | .conv cv y => if cv.kind t.key == .unbox then (match boxClass cv.held with | some c => bx.insert y c | none => bx) else bx
          | _ => bx
        let r := k (S, bx)
        (.let x t ct e r.1, r.2.1, r.2.2 && !(Expr.vars e).contains old)
    | .inc y n (_, k) =>
      let r := k (S, bx)
      (.inc y n r.1, r.2.1, r.2.2 && y != old)
    | .dec y (_, k) =>
      let r := k (S, bx)
      (.dec y r.1, r.2.1, r.2.2 && y != old && bx[y]? != some cls)
    | .jp j ps jc (b0, b) (_, k) =>
      let rb := b (S, bx)
      let rk := k (if rb.2.1 then j :: S else S, bx)
      (.jp j ps jc (if rb.2.1 then rb.1 else b0) rk.1, rb.2.1 || rk.2.1, rb.2.2 && !(rb.2.1 && b0.jumpsTo j) && rk.2.2)
    | .cases x alts d =>
      let as := alts.map fun p => (p.1, p.2.2 (S, bx))
      let dd := d.map (·.2 (S, bx))
      (.cases x (as.map fun p => (p.1, p.2.1)) (dd.map (·.1)),
        as.any (·.2.2.1) || dd.any (·.2.1),
        x.var != old && as.all (·.2.2.2) && dd.all (·.2.2))
    | .jmp j xs =>
      let ok := !xs.any (·.var == old)
      if S.contains j then (c, true, ok) else (.dec old c, false, ok)
    | .ret x => (.dec old (.ret x), false, x.var != old)
    | .unreachable => (.unreachable, false, true)) (S, bx) c

section
set_option linter.unusedSimpArgs false

end

attribute [irreducible] placeReuse

def reuseBoxes (bx : Std.HashMap Var Nat) (c : Code) : Code := Code.walk (fun bx c fc => match fc with
  | .let x t ct e k =>
    let bx := match e with
      | .conv cv y => if cv.kind t.key == .unbox then (match boxClass cv.held with | some c => bx.insert y c | none => bx) else bx
      | _ => bx
    .let x t ct e (k bx)
  | .dec y k =>
    let k1 := k bx
    match bx[y]? with
    | some cls =>
      let r := placeReuse y cls [] bx k1
      if r.2.1 && r.2.2 then r.1 else .dec y k1
    | none => .dec y k1
  | .inc y n k => .inc y n (k bx)
  | .jp j ps jc b k => .jp j ps jc (b bx) (k bx)
  | .cases x alts d => .cases x (alts.map fun p => (p.1, p.2 bx)) (d.map (· bx))
  | .jmp .. | .ret _ | .unreachable => c) bx c

section
set_option linter.unusedSimpArgs false

end

attribute [irreducible] reuseBoxes

def stripCounts (fv : VarSet) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite {
  inc := fun _ x n k => if fv.contains x then k else .inc x n k
  dec := fun _ x k => if fv.contains x then k else .dec x k }) () c

def takenReads (c : Code) : List (Var × Var) :=
  let uset := Prim.nameOf? (.arr .arr .uset)
  (Code.walk (ρ := List (Var × Var)) (γ := Std.HashSet (Var × Var) × List (Var × Var)) (fun taken _ fc => match fc with
    | .let x _ _ e k =>
      let (writes, taken) := k taken
      match e with
      | .prim g [_, a, i, _] =>
        if Prim.op? g == some (.arr .arr .uget) && writes.contains (a.var, i.var) then (writes, (x, a.var) :: taken) else (writes, taken)
      | .prim f [_, a, i, _, _] =>
        if uset == some f then (writes.insert (a.var, i.var), taken) else (writes, taken)
      | .op (.excl (.write (.arr .arr .uset))) [_, a, i, _, _] => (writes.insert (a.var, i.var), taken)
      | _ => catchall% (writes, taken)
    | .inc _ _ k | .dec _ k => k taken
    | .jp _ _ _ b k =>
      let (writes, taken) := k taken
      (writes, (b taken).2)
    | .cases _ alts d =>
      alts.foldr (fun p (writes, taken) =>
        let (ws, taken) := p.2 taken
        (writes.union ws, taken)) (match d with | some a => a taken | none => ({}, taken))
    | .ret .. | .jmp .. | .unreachable => ({}, taken)) [] c).2

def elemReads (taken : List (Var × Var) := []) (c : Code) : List Var :=
  let taken := taken.foldl (fun s (x, _) => s.insert x) ({} : VarSet)
  c.collect fun
    | .let x _ _ e _ =>
      if taken.contains x then [] else match provenance (fun _ => true) e with
        | .borrowable .. | .ownedRead _ => [x]
        | _ => []
    | _ => []

def unownedVars (stable : VarSet) (s : VarSet) (c : Code) : VarSet := c.fold (fun s c => match c with
  | .let x _ _ e _ => if (provenance (defOk s stable) e).unownedParent?.any s.contains then s.insert x else s
  | _ => s) s

def derivedOf (defOk : Var → Bool) (m : Std.HashMap Var Var) (c : Code) : Std.HashMap Var Var := c.fold (fun m c => match c with
  | .let x _ _ e _ => match (provenance defOk e).parent? with
    | some p => m.insert x p
    | none => m
  | _ => catchall% m) m

def scalarObjs (s : VarSet) (c : Code) : VarSet := c.fold (fun s c => match c with
  | .let x t _ e _ =>
    let sc : Bool := match e with
      | .ctor _ 0 0 0 [] | .lit .erased => true
      | .conv cv _ => cv.kind t.key == .natBox
      | .lit (.nat n) => n < 2 ^ 63
      | .prim f _ => (Prim.sizeFn? f).isSome
      | .op (.arr .size _) _ => true
      | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.str _) | .lit (.boxed ..) | .lit (.static _) | .var .. | .call .. | .ctor .. | .proj .. | .op .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. => false
    if sc then s.insert x else s
  | _ => s) s

def objsOf (d : Decl) : VarSet :=
  let sc := scalarObjs {} d.body
  d.foldBinders (fun s x t => if t.lay.holds && !sc.contains x then s.insert x else s) {}

def decFields (s : Var) (tag : Option Nat) : List (Place.TL × Nat) → Code → StateM Var Code
  | [], k => pure k
  | (t, j) :: fs, k => do
    let f ← fresh
    decFields s tag fs (.let f t false (match tag with | some c => .vfield c j (Operand.of s) | none => .field j (Operand.of s)) (.dec f k))

def fieldSrc : Expr → Option (Nat × Var)
  | .field j s | .vfield _ j s => some (j, s)
  | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .vmk .. | .op .. | .reset .. | .reuse .. | .wide .. => none

def splitDec (flds : Std.HashMap Var (Nat × Var)) (y i s : Var) (fs : Option (List (Place.TL × Nat))) (tag : Option Nat) (c : Code) : StateM Var (Option Code) :=
  Code.walkP (fun flds _ fc => match fc with
    | .dec z (k0, k) => do
      if z == s then
        let some others := fs | return none
        return some (← decFields s tag others.reverse k0)
      else if z == y then return none
      else if flds[z]? == some (i, s) then return some k0
      else return (← k flds).map (.dec z ·)
    | .inc z n (_, k) => if z == y || z == s then return none else return (← k flds).map (.inc z n ·)
    | .let z t ct e (_, k) => do
      let reads := Expr.vars e
      if reads.contains y || (reads.contains s && (fieldSrc e).isNone) then return none
      return (← k (match fieldSrc e with | some (j, s') => flds.insert z (j, s') | none => flds)).map (.let z t ct e ·)
    | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable => return none) flds c

section
set_option linter.unusedSimpArgs false

theorem splitDec_dec : splitDec flds y i s fs tag (.dec z k) = do
    if z == s then
      let some others := fs | return none
      return some (← decFields s tag others.reverse k)
    else if z == y then return none
    else if flds[z]? == some (i, s) then return some k
    else return (← splitDec flds y i s fs tag k).map (.dec z ·) := by
  delta splitDec; rw [Code.walkP_eq] <;> rfl
theorem splitDec_inc : splitDec flds y i s fs tag (.inc z n k) =
    if z == y || z == s then return none else return (← splitDec flds y i s fs tag k).map (.inc z n ·) := by
  delta splitDec; rw [Code.walkP_eq] <;> rfl
theorem splitDec_let : splitDec flds y i s fs tag (.let z t ct e k) = do
    let reads := Expr.vars e
    if reads.contains y || (reads.contains s && (fieldSrc e).isNone) then return none
    return (← splitDec (match fieldSrc e with | some (j, s') => flds.insert z (j, s') | none => flds) y i s fs tag k).map (.let z t ct e ·) := by
  delta splitDec; rw [Code.walkP_eq] <;> rfl
theorem splitDec_jp : splitDec flds y i s fs tag (.jp j ps jc b k) = return none := by
  delta splitDec; rw [Code.walkP_eq] <;> rfl
theorem splitDec_jmp : splitDec flds y i s fs tag (.jmp j xs) = return none := by
  delta splitDec; rw [Code.walkP_eq] <;> rfl
theorem splitDec_cases : splitDec flds y i s fs tag (.cases x alts d) = return none := by
  delta splitDec; rw [Code.walkP_eq] <;> rfl
theorem splitDec_ret : splitDec flds y i s fs tag (.ret x) = return none := by
  delta splitDec; rw [Code.walkP_eq] <;> rfl
theorem splitDec_unreachable : splitDec flds y i s fs tag .unreachable = return none := by
  delta splitDec; rw [Code.walkP_eq] <;> rfl

end

attribute [irreducible, hpl_eqns splitDec_dec splitDec_inc splitDec_let splitDec_jp splitDec_jmp splitDec_cases splitDec_ret splitDec_unreachable] splitDec

theorem incN_decFields (s : Var) (tag : Option Nat) : ∀ (fs : List (Place.TL × Nat)) (k : Code) (st : Var),
    Reuse.incN (decFields s tag fs k st).1 = Reuse.incN k
  | [], _, _ => rfl
  | (t, j) :: fs, k, st => by
    have : decFields s tag ((t, j) :: fs) k st =
        decFields s tag fs (.let st t false (match tag with | some c => .vfield c j (Operand.of s) | none => .field j (Operand.of s)) (.dec st k)) (st + 1) := rfl
    rw [this, incN_decFields]; simp [Reuse.incN]

private theorem id_bind' {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl
private theorem id_pure' {α : Type} (a : α) : (pure a : Id α) = a := rfl

theorem incN_splitDec {y i s : Var} {fs : Option (List (Place.TL × Nat))} {tag : Option Nat} : ∀ (flds : Std.HashMap Var (Nat × Var)) (k : Code) (st : Var)
    {k' : Code}, (splitDec flds y i s fs tag k st).1 = some k' → Reuse.incN k' = Reuse.incN k
  | flds, .dec z k, st, k', h => by
    simp only [splitDec, bind, pure] at h
    split at h
    · cases fs with
      | none => simp [StateT.pure, id_pure'] at h
      | some fs =>
        simp only [StateT.bind, StateT.pure, id_bind', id_pure', Option.some.injEq] at h; subst h
        simp [Reuse.incN, incN_decFields]
    · split at h
      · simp [StateT.pure, id_pure'] at h
      · split at h
        · simp only [StateT.pure, id_pure', Option.some.injEq] at h; subst h; simp [Reuse.incN]
        · simp only [StateT.bind, StateT.pure, id_bind', id_pure'] at h
          obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
          simp [Reuse.incN, incN_splitDec flds k st ha]
  | flds, .inc z n k, st, k', h => by
    simp only [splitDec, bind, pure] at h
    split at h
    · simp [StateT.pure, id_pure'] at h
    · simp only [StateT.bind, StateT.pure, id_bind', id_pure'] at h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [Reuse.incN, incN_splitDec flds k st ha]
  | flds, .let z t _ e k, st, k', h => by
    simp only [splitDec, bind, pure] at h
    repeat' split at h
    all_goals first
      | (simp [StateT.pure, id_pure'] at h; done)
      | (simp only [StateT.bind, StateT.pure, id_bind', id_pure'] at h
         obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
         simp [Reuse.incN, incN_splitDec _ k st ha])
  | _, .jp .., _, _, h | _, .jmp .., _, _, h | _, .cases .., _, _, h | _, .ret _, _, _, h | _, .unreachable, _, _, h => by
    simp [splitDec, pure, StateT.pure] at h

def siblings (field : Nat → Ty → Option Place.TL) (i : Nat) (fs : List Ty) : Option (List (Place.TL × Nat)) :=
  (fs.zipIdx.filter fun (l, j) => j != i && l.holds).mapM fun (l, j) => return (← field j l, j)

def splitAt (tys : Std.HashMap Var Ty) (sums : Std.HashMap Ty.Key (List (List Ty))) (field : Var → Nat → Nat → Ty → Option Place.TL) (flds : Std.HashMap Var (Nat × Var))
    (tags : Std.HashMap Var Nat) (y : Var) (k : Code) : StateM Var (Option Code) :=
  match flds[y]? with
  | some (i, s) => match tys[s]? with
    | some (.struct _ r) => splitDec flds y i s (siblings (field s r.cidx) i (r.fields.map (·.2))) none k
    | some (.sum a) => match tags[s]?, sums[a]? with
      | some c, some cs => splitDec flds y i s (cs[c]?.bind (siblings (field s c) i)) (some c) k
      | _, _ => pure none
    | none | some (.bool) | some (.u8) | some (.u16) | some (.u32) | some (.u64) | some (.usize) | some (.f64) | some (.f32) | some (.obj) | some (.int) | some ((.arr ..)) | some ((.adt ..)) | some (.u128) => pure none
  | none => pure none

theorem incN_splitAt {tys : Std.HashMap Var Ty} {sums : Std.HashMap Ty.Key (List (List Ty))} {field : Var → Nat → Nat → Ty → Option Place.TL} {flds : Std.HashMap Var (Nat × Var)}
    {tags : Std.HashMap Var Nat} {y : Var} {k k' : Code} {st : Var} (h : ((splitAt tys sums field flds tags y k).run st).run.1 = some k') :
    Reuse.incN k' = Reuse.incN k := by
  simp only [splitAt, StateT.run, Id.run] at h
  rcases hy : flds[y]? with _ | ⟨i, s⟩ <;> simp only [hy] at h
  · simp [pure, StateT.pure] at h
  rcases ht : tys[s]? with _ | t <;> simp only [ht] at h
  · simp [pure, StateT.pure] at h
  cases t
  case struct => exact incN_splitDec _ k st h
  case sum a =>
    rcases hc : tags[s]? with _ | c <;> rcases hs : sums[a]? with _ | cs <;> simp only [hc, hs] at h
    all_goals first | exact incN_splitDec _ k st h | simp [pure, StateT.pure] at h
  all_goals simp [pure, StateT.pure] at h

def moveFields (tys : Std.HashMap Var Ty) (sums : Std.HashMap Ty.Key (List (List Ty))) (field : Var → Nat → Nat → Ty → Option Place.TL) (flds : Std.HashMap Var (Nat × Var))
    (tags : Std.HashMap Var Nat := {}) (c : Code) : StateM Var Code :=
  Code.rewriteAgain Reuse.incM (fun (flds, tags) c rec => match c, rec with
    | .let y t ct e k, rec => do
      let flds := match e with | .field i s | .vfield _ i s => flds.insert y (i, s) | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .vmk .. | .op .. | .reset .. | .reuse .. | .wide .. => flds
      let tags := match e with | .vfield c _ s => tags.insert s c | _ => tags
      return .let y t ct e (← rec (flds, tags) ⟨k, Reuse.incM.child (by simp [Code.out, Code.F.children])⟩)
    | .inc y n k, rec => do
      let st ← get
      let r := ((splitAt tys sums field flds tags y k).run st).run
      set r.2
      match h : r.1 with
      | some k' => return incs y (n - 1) (← rec (flds, tags) ⟨k', .left _ _ (by
          show Reuse.incN k' < Reuse.incN (.inc y n k)
          rw [Reuse.incN_inc, incN_splitAt h]; omega)⟩)
      | none => return .inc y n (← rec (flds, tags) ⟨k, Reuse.incM.child (by simp [Code.out, Code.F.children])⟩)
    | c, rec => catchall% Reuse.incM.descend {} (flds, tags) c rec) (flds, tags) c

private structure IncGroup where
  total : Nat := 0
  decs : Nat := 0
  used : Bool := false

private abbrev IncGroups := Std.HashMap Var IncGroup

def coalesce (code : Code) : Code :=
  let emit (r : IncGroups × (IncGroups → Code)) := r.2 r.1
  emit <| Code.walk (ρ := IncGroups) (γ := IncGroups × (IncGroups → Code)) (fun groups c fc => match fc with
    | .inc x n k =>
      match groups[x]? with
      | some g => k (groups.insert x { g with total := g.total + n })
      | none =>
        let (gs, build) := k (groups.insert x { total := n })
        (gs, fun gs =>
          let g := gs.getD x {}
          incs x (g.total - g.decs) (build gs))
    | .dec x k =>
      match groups[x]?.filter (!·.used) with
      | some g =>
        let (gs, build) := k (groups.insert x { g with decs := g.decs + 1 })
        (gs, fun gs => if g.decs < (gs.getD x {}).total then build gs else .dec x (build gs))
      | none =>
        let (gs, build) := k groups
        (gs, fun gs => .dec x (build gs))
    | .let x t ct e k =>
      let groups := if groups.isEmpty then groups else
        (Expr.vars e).foldl (init := groups) fun gs y =>
          match gs[y]? with
          | some g => if g.used then gs else gs.insert y { g with used := true }
          | none => gs
      let (gs, build) := k groups
      (gs, fun gs => .let x t ct e (build gs))
    | .jp j ps jc b k => (groups, fun _ => .jp j ps jc (emit (b {})) (emit (k {})))
    | .cases x alts d => (groups, fun _ => .cases x (alts.map fun (t, a) => (t, emit (a {}))) (d.map fun a => emit (a {})))
    | .jmp .. | .ret _ | .unreachable => (groups, fun _ => c)) {} code

def Ctx.owns (c : Ctx) (o ob : VarSet) (y : Var) : Bool :=
  o.contains y || (ob.contains y && (c.projOwn || c.uniq.contains y))

private def ownedUses (c : Ctx) (d : Decl) (o : VarSet) : Expr → VarSet
  | .ctor _ _ _ _ fs | .reuse _ _ _ _ _ _ fs =>
    fs.foldl (init := o) fun o (_, y) =>
      if (d.formals.any (·.x == y) && !c.inv.contains y) || c.jpp.contains y then o.insert y else o
  | .mk xs | .vmk _ xs =>
    xs.foldl (init := o) fun o y => if c.obj y.var && !c.inv.contains y.var then o.insert y.var else o
  | e@(.lit ..) | e@(.var ..) | e@(.call ..) | e@(.prim ..) | e@(.proj ..) | e@(.conv ..) | e@(.pap ..) | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.field ..) | e@(.vfield ..) | e@(.op ..) | e@(.reset ..) | e@(.wide ..) =>
    e.foldrOperands o fun y r o =>
      if c.obj y && r.owned? c.masks == some true then o.insert y else o

private def foldOwnership {α : Type} (c : Ctx) (code : Code) (init : α)
    (bind : α → Var → Expr → α) (jump : α → Bool → List Var → List Operand → α) : α :=
  Code.walk (ρ := Std.HashMap JoinId (List Var)) (γ := α → α) (fun jps _ fc s => match fc with
    | .let x _ _ e k => bind (k jps s) x e
    | .jp j ps _ b k =>
      let jps := jps.insert j (ps.map (·.1))
      k jps (b jps s)
    | .jmp j xs => match jps[j]? with
      | some ps => jump s true ps xs
      | none => jump s false (c.jpar.getD j []) xs
    | .cases _ alts dflt =>
      let s := alts.foldl (fun s p => p.2 jps s) s
      match dflt with | some a => a jps s | none => s
    | .inc _ _ k | .dec _ k => k jps s
    | .ret _ | .unreachable => s) {} code init

def ownedSweep (c : Ctx) (d : Decl) (s : VarSet × VarSet) (code : Code) : VarSet × VarSet :=
  foldOwnership c code s (fun (o, ob) x e => match e with
    | .proj (.obj _) y => (o, if o.contains x || ob.contains x then ob.insert y else ob)
    | e => (ownedUses c d o e, ob)) fun (o, ob) _ ps xs =>
    if ps.length != xs.length then (insertAll o ((xs.map (·.var)).filter c.obj), ob) else
    (xs.zip ps).foldl (init := (o, ob)) fun (a, b) (x, p) =>
      if !c.obj x then (a, b) else
      (if !c.jpp.contains p || c.owns o ob p then a.insert x else a, if ob.contains p then b.insert x else b)

def invParams (sig : Lean.Name → Option (List Ty × Ty)) (d : Decl) : VarSet :=
  let own := (d.formals.map (·.tl.lay), d.ret.lay)
  let cs := d.body.collect fun
    | .let x _ _ (.call g ys) (.ret y) => if x == y && (g == d.name || sig g == some own) then [ys.map (·.var)] else []
    | _ => []
  if cs.isEmpty then {} else
  insertAll {} (d.formals.zipIdx.filterMap fun (p, i) => if p.tl.lay.isObj && cs.all (·[i]? == some p.x) then some p.x else none)

def tailOwned (c : Ctx) (bor : VarSet) (k : Code) : List (Var × Lean.Name × Nat) := k.collect fun
  | .let x _ _ (.call g xs) (.ret y) =>
    if x == y then xs.zipIdx.filterMap fun (a, i) => if c.obj a && !bor.contains a then some (x, g, i) else none else []
  | _ => []

def tailsParams (d : Decl) : List Lean.Name := d.body.collect fun
  | .let x _ _ (.call g xs) (.ret y) => if x == y && xs.any (fun a => d.formals.any (·.x == a.var)) then [g] else []
  | _ => []

inductive Handoff where
  | forwarded
  | kept
  | moved
  | mixed
  deriving BEq, Inhabited


def Handoff.merge : Handoff → Handoff → Handoff
  | .forwarded, h | h, .forwarded => h
  | .kept, .kept => .kept
  | .moved, .moved => .moved
  | _, _ => .mixed

private def handoffSites {α : Type} (c : Ctx) (self : Lean.Name) (ps : List Var) (code : Code)
    (site : Array α → Var → Lean.Name → List Operand → (Nat → Var → Handoff) → Array α) : Array α :=
  let A : Analysis (Analysis.T Id VarSet) Unit VarSet (VarSet × Array α) := {
    node := fun _ _ fc => match fc with
      | .let x _ _ e (_, k) => do
        let (after, s) ← k ()
        let (o, b) := uses c e
        let s := match e with
          | .call g ys => site s x g ys fun i y =>
            let last := !after.contains y && (ys.filter (·.var == y)).length == 1
            if !last then .kept else if g == self && ps[i]? == some y then .forwarded
            else if c.owned y then .moved else .kept
          | _ => s
        return (insertAll (after.erase x) (o ++ b), s)
      | .cases x alts dflt => do
        let r0 ← match dflt with | some (_, a) => a () | none => pure ({}, #[])
        let r ← alts.foldlM (fun r p => do let r' ← p.2.2 (); return (r.1.union r'.1, r.2 ++ r'.2)) r0
        return (insertAll r.1 ([x.var].filter c.obj), r.2)
      | .ret x => return (insertAll {} ([x.var].filter c.obj), #[])
      | .unreachable | .jp .. | .jmp .. => return ({}, #[])
      | .inc x _ (_, k) | .dec x (_, k) => do let r ← k (); return (r.1.insert x, r.2)
    jump := fun _ _ xs e => pure (e, (insertAll (e.getD {}) ((xs.map (·.var)).filter c.obj), #[]))
    jp := fun d p k b => do
      let (rb, _) ← b d none
      let (rk, _) ← k d (some (p.ps.foldl (fun s (q, _) => s.erase q) rb.1))
      return (rk.1, rb.2 ++ rk.2) }
  ((A.run () code).run' {}).2

def handoffs (c : Ctx) (self : Lean.Name) (ps : List Var) (code : Code) : Array (Var × Lean.Name × Nat × Handoff) :=
  handoffSites c self ps code fun s x g ys move =>
    ys.zipIdx.foldl (init := s) fun s (a, i) =>
      if c.obj a.var then s.push (x, g, i, move i a.var) else s

def jumpPairs (jps : Std.HashMap JoinId (List Var)) (c : Code) : List (Var × Var) :=
  Code.walk (ρ := Std.HashMap JoinId (List Var) × List (Var × Var)) (fun (jps, t) _ fc => match fc with
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k (jps, t)
    | .jp j ps _ b k =>
      let jps := jps.insert j (ps.map (·.1))
      b (jps, k (jps, t))
    | .jmp j xs => (jps.getD j []).zip (xs.map (·.var)) ++ t
    | .cases _ alts d =>
      let t := match d with | some a => a (jps, t) | none => t
      alts.foldr (fun p t => p.2 (jps, t)) t
    | .ret .. | .unreachable => t) (jps, []) c

def jpParams (d : Decl) : VarSet := (jumpPairs {} d.body).foldl (fun s (p, _) => s.insert p) {}

private structure OwnershipGraph where
  roots : VarSet := {}
  args : Graph Var := {}
  outer : List (Var × Var) := []
  projections : Graph Var := {}

private def OwnershipGraph.of (c : Ctx) (d : Decl) : OwnershipGraph :=
  foldOwnership c d.body ({} : OwnershipGraph) (fun g x e => match e with
    | .proj (.obj _) y => { g with projections := g.projections.insert x (y.var :: g.projections.getD x []) }
    | _ => g) fun g inside ps xs =>
    let g := if ps.length == xs.length then g else { g with roots := insertAll g.roots ((xs.map (·.var)).filter c.obj) }
    (ps.zip xs).foldl (init := g) fun g (p, x) =>
      if !c.obj x then g else
      let g := if c.jpp.contains p then g else { g with roots := g.roots.insert x }
      if inside then { g with args := g.args.insert p (x.var :: g.args.getD p []) }
      else { g with outer := (p, x.var) :: g.outer }

private def OwnershipGraph.borrow (g : OwnershipGraph) (c : Ctx) (d : Decl)
    (un : VarSet → List Var → VarSet) : VarSet × List Var :=
  let roots := d.body.fold (fun o code => match code with
    | .let _ _ _ e _ => ownedUses c d o e
    | _ => o) g.roots
  let jumps := g.outer.foldl (fun m (p, x) => m.insert p (x :: m.getD p [])) g.args
  let projected := Thunk.mk fun _ =>
    g.projections.fold (init := jumps) fun m x ys => m.insert x (ys ++ m.getD x [])
  let jumpClosure (s : VarSet) := if jumps.isEmpty then s else Graph.reach jumps s.toList
  let close (start : VarSet) :=
    if g.projections.isEmpty || (!c.projOwn && c.uniq.isEmpty) then jumpClosure start else
    let reachable := Graph.reach projected.get start.toList
    if c.projOwn then reachable else jumpClosure (insertAll start (c.uniq.toList.filter reachable.contains))
  let settle (start : VarSet) :=
    let o := close start
    (o, c.jpp.toList.filter fun p => c.obj p && !o.contains p)
  let refine (st : VarSet × List Var) :=
    let (o, jb) := st
    if jb.isEmpty then st else
    let u := un o jb
    let bad := jb.filter fun p => (g.args.getD p []).any (!u.contains ·)
    if bad.isEmpty then st else settle (insertAll o bad)
  Fix.shrink (·.2.length) refine (settle roots)

def jpBorrow (c : Ctx) (d : Decl) (un : VarSet → List Var → VarSet) : VarSet × List Var :=
  (OwnershipGraph.of c d).borrow c d un

def maskDeps (c : Code) : List Lean.Name := c.collect fun
  | .let _ _ _ e _ => match e with | .call f _ | .prim f _ => [f] | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => []
  | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable | .inc .. | .dec .. => []

structure BorrowDeps where
  calls : Std.HashMap Lean.Name (List Lean.Name) := {}
  sigs : Std.HashMap Lean.Name (List Ty × Ty) := {}

def BorrowDeps.of (p : Program) : BorrowDeps := p.decls.foldl (init := {}) fun b d =>
  { calls := b.calls.insert d.name (maskDeps d.body)
    sigs := b.sigs.insert d.name (d.formals.map (·.tl.lay), d.ret.lay) }

structure OwnReq where
  caller : Lean.Name
  site : Var
  base : Lean.Name
  facts : SpecFacts

def paramUses (p : Program) (baseOf : Lean.Name → Lean.Name) (direct : Operands.Role → Bool) (rets proj : Bool) : Std.HashSet (Lean.Name × Nat) :=
  Analysis.Demand.positions <| Analysis.demand p (baseOf := baseOf) fun d =>
    let own := d.body.collect fun
      | .let _ _ _ e _ => e.foldrOperands [] fun z r acc => if direct r then z.var :: acc else acc
      | .ret x => if rets then [x.var] else []
      | .cases .. | .jmp .. | .jp .. | .unreachable | .inc .. | .dec .. => []
    let flows := d.body.collect fun
      | .let x _ _ (.var y) _ => [(x, y.var)]
      | .let x _ _ (.proj _ y) _ => if proj then [(x, y.var)] else []
      | _ => catchall% []
    { direct := own, flows := flows ++ jumpPairs {} d.body }

def ownUses (p : Program) (baseOf : Lean.Name → Lean.Name) : Std.HashSet (Lean.Name × Nat) :=
  let masks := masksOf p
  let here : Std.HashSet Lean.Name := p.decls.foldl (fun s d => s.insert (baseOf d.name)) {}
  paramUses p baseOf (fun r => match r with
    | .arg (.call g) _ => !here.contains (baseOf g) && r.consumes masks
    | .alias => false
    | r => r.owned? masks != some false) true false

structure Row where
  own : VarSet := {}
  tails : List (Var × Lean.Name × Nat) := []
  given : Array (Var × Lean.Name × Nat × Handoff) := #[]

private structure BorrowBody where
  ctx : Ctx
  graph : OwnershipGraph
  bound : VarSet
  stable : VarSet

private structure BorrowDecl extends BorrowBody where
  decl : Decl

private def BorrowDecl.row (a : BorrowDecl) (masks : Std.HashMap Lean.Name (List Bool)) (body : Bool := false) : Row :=
  let ⟨⟨c, graph, cb, stable⟩, d⟩ := a
  let c := { c with masks, projOwn := c.projOwn || body }
  let borrowed := d.borrowed
  let un (o : VarSet) (jb : List Var) := unownedVars cb (insertAll {} (borrowed.filter (!o.contains ·) ++ jb)) d.body
  let (own, jb) := graph.borrow c d un
  if body then { own } else
  let held := unownedVars stable (insertAll cb (borrowed ++ jb)) d.body
  { own, tails := tailOwned c (un {} jb) d.body, given := handoffs { c with unowned := held } d.name (d.formals.map (·.x)) d.body }

def Handoff.takes (seed nofree outside transfer : Bool) : Option Handoff → Bool
  | none => seed
  | some .kept => false
  | some .mixed => !nofree && transfer
  | some .moved | some .forwarded => seed || !nofree && (!outside || transfer)

private def candCount (d : Decl) : Nat := d.formals.countP (·.tl.lay.isObj)

private def borrowWhen (d : Decl) (f : Decl.Param → Bool) : Decl :=
  { d with formals := d.formals.map fun p => { p with borrowed := f p } }

private def borrowCount (d : Decl) : Nat := d.formals.countP (·.borrowed)

structure OwnScope where
  fixed : Lean.Name → Bool
  consts : Std.HashSet Lean.Name
  projOwn : Bool
  uniq : Lean.Name → List Var
  jpb : Bool
  outside : Lean.Name → Bool
  transfers : Std.HashSet (Lean.Name × Var)
  inst : Lean.Name → Bool

structure OwnGraph where
  deps : Std.HashMap Lean.Name (List Lean.Name)
  sigs : Std.HashMap Lean.Name (List Ty × Ty)
  nofree : Std.HashSet Lean.Name
  nb : Std.HashSet Lean.Name
  scc : Std.HashMap Lean.Name Nat

def OwnGraph.of (p0 : Program) : OwnGraph :=
  let inputs := BorrowDeps.of p0
  let tailers : Graph Lean.Name := p0.decls.foldl (init := {}) fun m d =>
    (tailsParams d).foldl (init := m) fun m g => m.insert g (d.name :: m.getD g [])
  let nbr := Hpl.Unique.nbReach p0
  { deps := inputs.calls, sigs := inputs.sigs, nofree := Graph.reach tailers nbr.toList
    nb := (Par.inRegion p0).foldl (·.insert ·) nbr
    scc := (Graph.sccs inputs.calls (p0.decls.map (·.name))).zipIdx.foldl (init := {}) fun m (ns, i) => ns.foldl (·.insert · i) m }

private def OwnGraph.sameScc (g : OwnGraph) (f h : Lean.Name) : Bool :=
  f == h || (g.scc[f]?.isSome && g.scc[f]? == g.scc[h]?)

def OwnScope.nofree (s : OwnScope) (g : OwnGraph) (n : Lean.Name) : Bool := !s.inst n && g.nofree.contains n

private def OwnScope.borrowBody (s : OwnScope) (d : Decl) : BorrowBody :=
  let bound := constBound s.consts {} d.body
  let ctx : Ctx := {
    objs := objsOf d, unowned := {}, masks := {}, consts := s.consts, projOwn := s.projOwn
    jpp := if s.jpb then jpParams d else {} }
  { ctx, graph := OwnershipGraph.of ctx d, bound, stable := immortals d.body bound }

private def OwnScope.borrowDecl (s : OwnScope) (sig : Lean.Name → Option (List Ty × Ty)) (u : List Var) (d : Decl)
    (body : BorrowBody := s.borrowBody d) : BorrowDecl :=
  let ctx := { body.ctx with uniq := insertAll {} u, inv := (invParams sig d).filter fun y => !u.contains y }
  { body with decl := d, ctx }

private structure HandoffCounts where
  forwarded : Nat := 0
  kept : Nat := 0
  moved : Nat := 0

private def HandoffCounts.change (c : HandoffCounts) (f : Nat → Nat) : Handoff → HandoffCounts
  | .forwarded => { c with forwarded := f c.forwarded }
  | .kept => { c with kept := f c.kept }
  | .moved => { c with moved := f c.moved }
  | .mixed => { c with kept := f c.kept, moved := f c.moved }

private def HandoffCounts.join (c : HandoffCounts) : Option Handoff :=
  if c.kept != 0 then some (if c.moved != 0 then .mixed else .kept)
  else if c.moved != 0 then some .moved
  else if c.forwarded != 0 then some .forwarded else none

private structure Incoming where
  given : HandoffCounts := {}
  inner : HandoffCounts := {}
  tails : Nat := 0
  conditional : Nat := 0

private def Incoming.tail (c : Incoming) : Bool :=
  c.tails != 0 || c.conditional != 0 && c.given.kept == 0

private abbrev Contributions := Std.HashMap (Lean.Name × Nat) Incoming

private def OwnScope.contribute (s : OwnScope) (g : OwnGraph) (caller : Lean.Name) (change : Nat → Nat)
    (acc : Contributions) (row : Row) : Contributions :=
  let acc := row.given.foldl (init := acc) fun acc (_, h, i, x) =>
    acc.alter (h, i) fun prior =>
      let c := prior.getD {}
      let inner := if s.inst h && g.sameScc caller h then c.inner.change change x else c.inner
      some { c with given := c.given.change change x, inner }
  if s.fixed caller then acc else
  row.tails.foldl (init := acc) fun acc (_, h, i) =>
    let same := g.sameScc caller h
    if !same && s.inst h then acc else
    acc.alter (h, i) fun prior =>
      let c := prior.getD {}
      if same || g.nb.contains caller || g.nofree.contains caller then some { c with tails := change c.tails }
      else some { c with conditional := change c.conditional }

private structure BorrowState where
  decls : Std.HashMap Lean.Name BorrowDecl
  masks : Std.HashMap Lean.Name (List Bool)
  rows : Std.HashMap Lean.Name Row := {}
  incoming : Contributions := {}

private def OwnScope.settle (s : OwnScope) (g : OwnGraph) (callers : Graph Lean.Name)
    (masks : Std.HashMap Lean.Name (List Bool)) (inputs : Std.HashMap Lean.Name BorrowDecl)
    (wants : Option (Std.HashMap Lean.Name (List Var))) : BorrowState :=
  let body := wants.isNone
  let owned (incoming : Contributions) (d : Decl) (own : VarSet) : VarSet :=
    match wants with
    | none => own
    | some wants =>
    let seed := wants.getD d.name []
    d.formals.zipIdx.foldl (init := own) fun o (p, i) =>
      if p.lent then o else
      let c := incoming.getD (d.name, i) {}
      let take := c.tail || if s.inst d.name then seed.contains p.x || !s.nofree g d.name && c.inner.join == some .moved
        else Handoff.takes (seed.contains p.x) (s.nofree g d.name) (s.outside d.name) (s.transfers.contains (d.name, p.x)) c.given.join
      if take then o.insert p.x else o
  let rec loop (remaining : Nat) (dirty : Std.HashSet Lean.Name) (st : BorrowState) : BorrowState :=
    let ⟨decls, masks, rows, incoming⟩ := st
    let (rows, incoming, affected) := dirty.fold (init := (rows, incoming, dirty)) fun (rows, incoming, affected) n =>
      match decls[n]? with
      | none => (rows, incoming, affected)
      | some a =>
      let row := a.row masks body
      let old := rows[n]?
      let rows := rows.insert n row
      if body then (rows, incoming, affected) else
      match old with
      | none => (rows, s.contribute g n (· + 1) incoming row, affected)
      | some prev =>
        if prev.given == row.given && prev.tails == row.tails then (rows, incoming, affected) else
        let incoming := s.contribute g n (· - 1) incoming prev
        let affected := (g.deps.getD n []).foldl (·.insert ·) affected
        (rows, s.contribute g n (· + 1) incoming row, affected)
    let (decls, masks, next, left) := affected.fold (init := (decls, masks, ({} : Std.HashSet Lean.Name), remaining))
        fun acc@(decls, masks, next, left) n =>
      match decls[n]? with
      | none => acc
      | some a =>
      if s.fixed n then acc else
      let d := a.decl
      let o := owned incoming d (((rows[n]?).map (·.own)).getD {})
      let removed := d.formals.countP fun p => p.borrowed && o.contains p.x
      if removed == 0 then acc else
      let d := borrowWhen d fun p => p.borrowed && !o.contains p.x
      let next := (callers.getD n []).foldl (·.insert ·) (next.insert n)
      (decls.insert n { a with decl := d }, masks.insert n (d.formals.map (·.borrowed)), next, left - removed)
    let st : BorrowState := { decls, masks, rows, incoming }
    if _h : left < remaining then loop left next st else st
  termination_by remaining
  let remaining := inputs.fold (fun n _ a => n + borrowCount a.decl) 0
  loop remaining (inputs.fold (fun ns n _ => ns.insert n) {}) { decls := inputs, masks }

structure BaseSol where
  prog : Program
  rows : Std.HashMap Lean.Name Row
  wants : Std.HashMap Lean.Name (List Var)
  tails : Std.HashSet (Lean.Name × Nat)
  given : Std.HashMap (Lean.Name × Nat) Handoff
  inner : Std.HashMap (Lean.Name × Nat) Handoff

def OwnScope.solveBase (s : OwnScope) (g : OwnGraph) (p0 : Program) : BaseSol :=
  let p := p0.mapDecls fun d => if s.fixed d.name then d else borrowWhen d (·.tl.lay.isObj)
  let inputs := p.decls.foldl (init := ({} : Std.HashMap Lean.Name BorrowDecl)) fun m d =>
    m.insert d.name (s.borrowDecl (g.sigs[·]?) (s.uniq d.name) d)
  let callers := Graph.transposeOn g.deps (p.decls.map (·.name))
  let pub := Graph.reach g.deps ((p.decls.filter fun d => s.outside d.name && !s.fixed d.name).map (·.name))
  let masks := masksOf p
  let pubInputs := pub.fold (init := ({} : Std.HashMap Lean.Name BorrowDecl)) fun m n =>
    match inputs[n]? with | some a => m.insert n a | none => m
  let pubQ := s.settle g callers masks pubInputs none
  let wants : Std.HashMap Lean.Name (List Var) := pubQ.decls.fold (init := {}) fun m n a =>
    if s.outside n && !s.fixed n && !s.nofree g n then
      m.insert n (a.decl.formals.filterMap fun p => if p.tl.lay.isObj && !p.borrowed then some p.x else none)
    else m
  let st := s.settle g callers masks inputs (some wants)
  let prog := p.mapDecls fun d => ((st.decls[d.name]?).map (·.decl)).getD d
  st.incoming.fold (init := { prog, rows := st.rows, wants, tails := {}, given := {}, inner := {} }) fun b k c =>
    let given := match c.given.join with | some x => b.given.insert k x | none => b.given
    let inner := match c.inner.join with | some x => b.inner.insert k x | none => b.inner
    { b with given, inner, tails := if c.tail then b.tails.insert k else b.tails }

private def sortedNats (xs : List Nat) : List Nat := (xs.eraseDups.toArray.qsort (· < ·)).toList

private structure InstanceSite where
  site : Var
  callee : Decl
  args : List Operand
  tail : Bool
  eligible : List Nat
  seeded : List Nat

private structure RouteCalls where
  source : Decl
  borrow : Thunk BorrowBody
  held : List Var
  instances : List InstanceSite
  lends : List (Var × Lean.Name × List Nat)
  weight : Nat

private def OwnScope.routeCalls (s : OwnScope) (byName : Std.HashMap Lean.Name Decl) (lendAt : Std.HashMap Lean.Name (List Nat))
    (uses : Std.HashSet (Lean.Name × Nat)) (seed : Lean.Name → Var → List Nat) (d : Decl) : RouteCalls :=
  let ps := Std.HashSet.ofList (d.formals.map (·.x))
  let calls := d.body.collect fun
    | .let x _ _ (.call h ys) k => [(x, h, ys, match k with
      | .ret y => y == x && ys.any (ps.contains ·.var)
      | _ => catchall% false)]
    | _ => []
  let instances : List InstanceSite := calls.filterMap fun (x, h, args, tail) => do
    guard (s.inst h)
    let bd ← byName[h]?
    let eligible := if uses.isEmpty then [] else bd.formals.zipIdx.filterMap fun (p, i) =>
      if p.tl.lay.isObj && uses.contains (h, i) then some i else none
    let seeded := eligible.filter (Std.HashSet.ofList (seed d.name x)).contains
    return { site := x, callee := bd, args, tail, eligible, seeded }
  let lends := calls.filterMap fun (x, h, _) =>
    if s.inst h then none else (lendAt[h]?).map (x, h, ·)
  let weight := instances.foldl (fun n c => n + 1 + 2 * c.callee.formals.length) (1 + candCount d)
  let held := if s.inst d.name then [] else (byName[d.name]?).toList.flatMap fun b =>
    b.formals.filterMap fun p => if p.tl.lay.isObj && !p.borrowed then some p.x else none
  { source := d, borrow := Thunk.mk fun _ => s.borrowBody d, held, instances, lends, weight := lends.foldl (fun n (_, _, is) => n + 1 + 2 * is.length) weight }

private def OwnScope.requests (s : OwnScope) (g : OwnGraph) (b0 : BaseSol) (owns : Std.HashSet (Lean.Name × Nat))
    (calls : RouteCalls) (key : Option SpecFacts) (d : Decl) (row : Row) : Array OwnReq :=
  if calls.instances.isEmpty && calls.lends.isEmpty then #[] else
  let owned (i : Nat) : Bool := d.formals[i]?.any (!·.borrowed)
  let tailAt : Std.HashMap Var (List Nat) := row.tails.foldl (init := {}) fun m (x, _, i) => m.insert x (i :: m.getD x [])
  let ownAt : Std.HashMap Var (List Nat) := row.given.foldl (init := tailAt) fun m (x, _, i, h) => match h with
    | .moved => m.insert x (i :: m.getD x [])
    | .forwarded => if owned i then m.insert x (i :: m.getD x []) else m
    | .kept | .mixed => m
  let keptAt : Std.HashMap Var (List Nat) := row.given.foldl (init := {}) fun m (x, _, i, h) => match h with
    | .kept => m.insert x (i :: m.getD x [])
    | .forwarded => if owned i then m else m.insert x (i :: m.getD x [])
    | .moved | .mixed => m
  let optional (bd : Decl) (i : Nat) : Bool := bd.formals[i]?.any fun p =>
    p.tl.lay.isObj && !p.borrowed && !p.lent && !(b0.wants.getD bd.name []).contains p.x && !b0.tails.contains (bd.name, i)
  let nfAll := match key with
    | some f => f.nofree
    | none => !s.inst d.name && g.nb.contains d.name
  let nfTail := nfAll || key.isNone && s.nofree g d.name
  let lentReqs : List OwnReq := calls.lends.filterMap fun (x, h, ls) =>
    let hs := row.given.filter fun (y, _, i, _) => y == x && ls.contains i
    if hs.isEmpty || hs.any (fun (_, _, _, m) => !(m matches .kept)) then none
    else some { caller := d.name, site := x, base := h, facts := { lent := ls } }
  calls.instances.foldl (init := lentReqs.toArray) fun acc c =>
    let x := c.site
    let bd := c.callee
    let nf := nfAll || (nfTail && c.tail)
    let tailPos := tailAt.getD x []
    let gains (i : Nat) : Bool := owns.contains (bd.name, i) || tailPos.contains i
    let pos := ((if nf then tailAt else ownAt).getD x []).filter fun i =>
      bd.formals[i]?.any fun p => p.borrowed && !p.lent && gains i
    let lent := (keptAt.getD x []).filter fun i => optional bd i && !tailPos.contains i
    let uniq := if key.any (!·.uniq.isEmpty) then c.eligible else c.seeded
    let facts : SpecFacts := { owned := sortedNats pos, lent := sortedNats lent, nofree := nf, uniq }
    if facts.isEmpty then acc else acc.push { caller := d.name, site := x, base := bd.name, facts }

def OwnReq.order (a b : OwnReq) : Bool :=
  Lean.Name.quickLt a.caller b.caller || a.caller == b.caller && a.site < b.site

def OwnReq.same (a b : OwnReq) : Bool :=
  a.caller == b.caller && a.site == b.site && a.base == b.base && a.facts == b.facts

def joinReqs (old new : Array OwnReq) : Array OwnReq :=
  let olds : Std.HashMap Var SpecFacts := old.foldl (init := {}) fun m r => m.insert r.site r.facts
  let news : Std.HashMap Var OwnReq := new.foldl (init := {}) fun m r => m.insert r.site r
  let kept := new.filterMap fun r =>
    let o := olds.getD r.site {}
    let facts := { r.facts with owned := sortedNats (o.owned ++ r.facts.owned), lent := r.facts.lent.filter o.lent.contains }
    if facts.isEmpty then none else some { r with facts }
  kept ++ old.filterMap fun r => if news.contains r.site || r.facts.owned.isEmpty then none else
    some { r with facts := { r.facts with lent := [] } }

private def routeSites (d : Decl) (dest : Std.HashMap Var Lean.Name) : Decl :=
  if dest.isEmpty then d else
  let body := Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e _ k => match e with
      | .call g ys => .let x t ct (.call (dest.getD x g) ys) k
      | _ => catchall% .let x t ct e k }) () d.body
  { d with body, facts := none }

private def destOf (rs : Array OwnReq) : Std.HashMap Var Lean.Name :=
  rs.foldl (init := {}) fun m r => m.insert r.site (r.facts.name r.base)

private def variantDecl (data : Ty.Datas) (bd : Decl) (n : Lean.Name) (f : SpecFacts) (borrowed : Var → Bool → Bool) : Decl :=
  let lends := Std.HashSet.ofList f.lent
  let uniq := Std.HashSet.ofList f.uniq
  let formals := bd.formals.zipIdx.map fun (p, i) =>
    let requested := lends.contains i
    let mode := p.mode <|> if uniq.contains i then some (Unique.reuseMode data p.tl) else none
    { p with lent := p.lent || requested, borrowed := borrowed p.x requested, mode }
  { bd with name := n, made := (bd.name, f.made) :: bd.made, internal := true, facts := none, formals }

private def lendable (d : Decl) (mixed : List Nat) (masks : Std.HashMap Lean.Name (List Bool))
    (consts : Std.HashSet Lean.Name) (jpb : Bool) : List Nat :=
  let lent := mixed.filterMap fun i => d.formals[i]?.map (·.x)
  let self := d.formals.map fun p => p.borrowed || lent.contains p.x
  let c : Ctx := {
    objs := objsOf d, unowned := {}, masks := masks.insert d.name self, consts
    jpp := if jpb then jpParams d else {} }
  let (o, _) := jpBorrow c d fun _ jb =>
    unownedVars (constBound consts {} d.body) (insertAll {} (lent ++ jb)) d.body
  mixed.filter fun i => d.formals[i]?.any fun p => !o.contains p.x

def OwnScope.lendAt (s : OwnScope) (modes : Bool) (g : OwnGraph) (p0 : Program) (b0 : BaseSol) : Std.HashMap Lean.Name (List Nat) :=
  if s.projOwn || s.transfers.isEmpty then {} else
  let made := Fresh.byBase b0.prog.decls
  let checked := Unique.checkedFns b0.prog
  let byName := b0.prog.declMap
  let src := p0.declMap
  let cands : Std.HashMap Lean.Name (List Nat) := b0.prog.decls.foldl (init := {}) fun m d =>
    if s.inst d.name || s.fixed d.name || d.entry || d.computedOnce || d.madeWith .fast || d.isSlow || made.contains (d.name, .fast) ||
        !d.writes.isEmpty || !d.assumed.isEmpty || !d.resets.isEmpty || !d.releases.isEmpty ||
        modes && d.hasModes || !(s.uniq d.name).isEmpty || checked.contains d.name ||
        d.body.nodeCount + d.formals.length > Inline.loopMax then m else
    let is := d.formals.zipIdx.filterMap fun (p, i) =>
      if p.tl.lay.isObj && s.transfers.contains (d.name, p.x) && !p.lent && !p.borrowed then some i else none
    if is.isEmpty then m else m.insert d.name is
  let masks := masksOf b0.prog
  let looseOf (cs : Std.HashMap Lean.Name (List Nat)) : Std.HashMap Lean.Name (List Bool) := cs.fold (init := masks) fun m n _ =>
    match byName[n]? with
    | some d => m.insert n (d.formals.map (·.tl.lay.isObj))
    | none => m
  let keep (cs : Std.HashMap Lean.Name (List Nat)) : Std.HashMap Lean.Name (List Nat) :=
    let loose := looseOf cs
    cs.fold (init := {}) fun m n is => match byName[n]? with
      | some d =>
        let e := borrowWhen d (·.tl.lay.isObj)
        let own := ((s.borrowDecl (g.sigs[·]?) (s.uniq n) e).row loose).own
        match is.filter fun i => d.formals[i]?.any fun p => !own.contains p.x with
        | [] => m
        | is => m.insert n is
      | none => m
  let cands := Fix.shrink (fun cs => cs.fold (fun k _ is => k + is.length) 0) keep cands
  let loose := looseOf cands
  if cands.isEmpty then {} else
  let entries (mixed : Std.HashMap Lean.Name (List Nat)) : Std.HashMap Lean.Name (List Nat) :=
    mixed.fold (init := {}) fun m n is => match byName[n]? with
      | some d => match lendable d is loose s.consts s.jpb with
        | [] => m
        | ps => m.insert n ps
      | none => m
  let step (mixed : Std.HashMap Lean.Name (List Nat)) : Std.HashMap Lean.Name (List Nat) :=
    let given := (entries mixed).fold (init := b0.given) fun acc n ps => match byName[n]?, src[n]? with
      | some d, some bd =>
        let f : SpecFacts := { lent := ps }
        let borrowed := Std.HashSet.ofList d.borrowed
        let e := variantDecl p0.datas bd (f.name n) f fun x requested => requested || borrowed.contains x
        let row := (s.borrowDecl (g.sigs[·]?) (s.uniq n) e).row masks
        row.given.foldl (init := acc) fun acc (_, h, i, x) => acc.insert (h, i) (x.merge (acc.getD (h, i) .forwarded))
      | _, _ => acc
    cands.fold (init := mixed) fun m n is =>
      let now := is.filter fun i => given[(n, i)]? == some .mixed && !(m.getD n []).contains i
      if now.isEmpty then m else m.insert n (m.getD n [] ++ now)
  let total := cands.fold (fun k _ is => k + is.length) 0
  entries (Fix.shrink (fun m => total - m.fold (fun k _ is => k + is.length) 0) step {})

def variantSource? (d : Decl) : Option Lean.Name := if d.internal then d.keyed?.map (·.1) else none

private structure VarNode where
  calls : RouteCalls
  facts : SpecFacts
  borrowed : VarSet
  reqs : Option (Array OwnReq) := none

private def VarNode.base (v : VarNode) : Lean.Name := v.calls.source.name

structure Solved where
  prog : Program
  routes : Array OwnReq
  keyed : Std.HashMap Lean.Name (Lean.Name × SpecFacts)

structure HashClash where
  name : Lean.Name

def HashClash.text (e : HashClash) : String :=
  s!"leaner: two specialisation facts hash to the same name: {e.name}"

abbrev UniqKey := Lean.Name × List Nat × Var × Nat

private structure RoutePlan where
  scope : OwnScope
  graph : OwnGraph
  data : Ty.Datas
  base : BaseSol
  masks : Std.HashMap Lean.Name (List Bool)
  owns : Std.HashSet (Lean.Name × Nat)
  calls : Std.HashMap Lean.Name RouteCalls
  requests : Std.HashMap Lean.Name (Array OwnReq)
  height : Nat
  uniqHeight : Nat

private def OwnScope.planRoutes (s : OwnScope) (modes : Bool) (g : OwnGraph) (p : Program) (b : BaseSol)
    (uses : Std.HashSet (Lean.Name × Nat)) (seed : Lean.Name → Var → List Nat) : RoutePlan := Id.run do
  let lends := s.lendAt modes g p b
  let owns := ownUses p id
  let byName := b.prog.declMap
  let mut calls := {}
  let mut requests := {}
  let mut height := 1
  let mut uniqHeight := 1
  for d in p.decls do
    let cs := s.routeCalls byName lends uses seed d
    calls := calls.insert d.name cs
    height := height + 8 ^ (d.formals.length + 1) * cs.weight
    let positions := cs.instances.foldl (fun n c => n + c.eligible.length) 0
    uniqHeight := uniqHeight + 2 ^ d.formals.length * positions
    if let some row := b.rows[d.name]? then
      let some base := byName[d.name]? | continue
      let rs := s.requests g b owns cs none base row
      unless rs.isEmpty do requests := requests.insert d.name rs
  return { scope := s, graph := g, data := p.datas, base := b, masks := masksOf b.prog, owns, calls, requests, height, uniqHeight }

private def OwnReq.restrict (r : OwnReq) (keep : Nat → Bool) : Option OwnReq :=
  if r.facts.uniq.isEmpty then some r else
  let facts := { r.facts with uniq := r.facts.uniq.filter keep }
  if facts.isEmpty then none else some { r with facts }

private structure RouteKey where
  base : Lean.Name
  facts : SpecFacts
  borrowed : List Bool
  reads : List (Lean.Name × List Bool)
  routes : Array (Var × Lean.Name × Lean.Name × List Bool)
  deriving BEq, Hashable

private structure RouteMemo (_ : RoutePlan) where
  rows : Std.HashMap RouteKey (VarSet × Array OwnReq) := {}

private def RoutePlan.solve (plan : RoutePlan) (banned : Std.HashSet UniqKey) (unique := true)
    (memo : RouteMemo plan := {}) : Except HashClash (Solved × RouteMemo plan) :=
  let s := plan.scope
  let g := plan.graph
  let b0 := plan.base
  let restrict (root : Lean.Name) (cu : List Nat) (rs : Array OwnReq) : Array OwnReq :=
    if unique && banned.isEmpty then rs else
    rs.filterMap fun r => r.restrict fun i => unique && !banned.contains (root, cu, r.site, i)
  let baseReqs := if unique && banned.isEmpty then plan.requests else
    plan.requests.filterMap fun n rs =>
      let rs := restrict n [] rs
      if rs.isEmpty then none else some rs
  let add (st : Std.HashMap Lean.Name VarNode × Option Lean.Name) (r : OwnReq) : Std.HashMap Lean.Name VarNode × Option Lean.Name :=
    let (m, clash) := st
    let n := r.facts.name r.base
    match m[n]? with
    | some v => if v.base == r.base && v.facts == r.facts then st else (m, clash <|> some n)
    | none => match plan.calls[r.base]? with
      | some calls => (m.insert n { calls, facts := r.facts, borrowed := calls.source.formals.foldl (fun s p => if p.tl.lay.isObj then s.insert p.x else s) {} }, clash)
      | none => st
  let progress (m : Std.HashMap Lean.Name VarNode) : Nat := m.fold (init := 0) fun acc _ v =>
    let wv := v.calls.weight
    let c := candCount v.calls.source
    let rs := (v.reqs.getD #[]).foldl (fun n r => n + r.facts.owned.length) 0
    let ls := (v.reqs.getD #[]).foldl (fun n r => n + r.facts.lent.length) 0
    acc + wv + c - v.borrowed.size + rs + (if v.reqs.isSome then wv else 0) - ls
  let round (st : (Std.HashMap Lean.Name VarNode × Option Lean.Name) × RouteMemo plan) :=
    let ((m, clash), memo) := st
    if clash.isSome then st else
    let masks := m.fold (init := plan.masks) fun acc n v =>
      acc.insert n (v.calls.source.formals.map fun p => v.borrowed.contains p.x)
    let source (h : Lean.Name) := ((m[h]?).map (·.base)).getD h
    let read (h : Lean.Name) := (source h, masks.getD h [])
    let analyze (n : Lean.Name) (v : VarNode) :=
      let sig (h : Lean.Name) := g.sigs[source h]?
      let bd := v.calls.source
      let d0 := variantDecl plan.data bd n v.facts (fun x _ => v.borrowed.contains x)
      let d := routeSites d0 (destOf (v.reqs.getD #[]))
      let us := s.uniq v.base
      let u := us ++ (v.facts.uniq.filterMap fun i => bd.formals[i]?.map (·.x)).filter (!us.contains ·)
      let row := (s.borrowDecl sig u d v.calls.borrow.get).row masks
      let forced := v.calls.held ++ (v.facts.owned ++ v.facts.uniq).filterMap fun i => bd.formals[i]?.map (·.x)
      let seed := if v.facts.nofree then [] else b0.wants.getD v.base []
      let o := d.formals.zipIdx.foldl (init := row.own) fun o (p, i) =>
        let q := p.x
        if p.lent then o else
        if b0.tails.contains (v.base, i) || seed.contains q || forced.contains q || !v.facts.nofree && b0.inner[(v.base, i)]? == some .moved
        then o.insert q else o
      let requests := s.requests g b0 plan.owns v.calls (some v.facts) d0 row
      let borrowed := d.formals.foldl (init := v.borrowed) fun s p =>
        if p.lent || !o.contains p.x then s else s.erase p.x
      (borrowed, requests)
    let (next, rows) := m.fold (init := (({} : Std.HashMap Lean.Name VarNode), memo.rows)) fun (acc, rows) n v =>
      let routes := (v.reqs.getD #[]).map fun r =>
        let h := r.facts.name r.base
        (r.site, h, read h)
      let key : RouteKey := ⟨v.base, v.facts, masks.getD n [], (g.deps.getD v.base []).map read, routes⟩
      let ((borrowed, requests), rows) := match rows[key]? with
        | some r => (r, rows)
        | none =>
          let r := analyze n v
          (r, rows.insert key r)
      let fresh := restrict v.base v.facts.uniq requests
      let reqs := match v.reqs with | some old => joinReqs old fresh | none => fresh
      (acc.insert n { v with borrowed, reqs := some reqs }, rows)
    (next.fold (init := (next, clash)) (fun st _ v => (v.reqs.getD #[]).foldl add st), { rows })
  let start := baseReqs.fold (init := (({} : Std.HashMap Lean.Name VarNode), (none : Option Lean.Name))) fun st _ rs => rs.foldl add st
  let ((nodes, clash), memo) := Fix.shrink (fun ((m, clash), _) => if clash.isSome then 0 else plan.height - progress m) round (start, memo)
  match clash with
  | some n => .error { name := n }
  | none =>
  let reqsAt (n : Lean.Name) : Array OwnReq := match baseReqs[n]? with
    | some rs => rs
    | none => ((nodes[n]?).bind (·.reqs)).getD #[]
  let live := Graph.reach (nodes.fold (init := baseReqs.fold (init := ({} : Graph Lean.Name)) fun m n rs => m.insert n (rs.toList.map fun r => r.facts.name r.base))
      fun m n v => m.insert n ((v.reqs.getD #[]).toList.map fun r => r.facts.name r.base)) (baseReqs.keys)
  let lives := ((nodes.toArray.filter (live.contains ·.1)).map fun (n, v) => (n.toString, n, v)).qsort (·.1 < ·.1)
  let extra := lives.toList.map fun (_, n, v) =>
    routeSites (variantDecl plan.data v.calls.source n v.facts (fun x _ => v.borrowed.contains x)) (destOf (v.reqs.getD #[]))
  let solved : Solved :=
    { prog := b0.prog.withDecls (b0.prog.decls.map (fun d => routeSites d (destOf (reqsAt d.name))) ++ extra)
      routes := lives.foldl (fun acc (_, n, _) => acc ++ reqsAt n) (b0.prog.decls.foldl (fun acc d => acc ++ (baseReqs.getD d.name #[])) #[])
      keyed := lives.foldl (fun m (_, n, v) => m.insert n (v.base, v.facts)) {} }
  .ok (solved, memo)

abbrev UniqSites := Std.HashMap (Lean.Name × List Nat × Var) (List Nat)

abbrev Keyed := Lean.Name → Option (Lean.Name × SpecFacts)

private structure ReturnDeps where
  returned : Std.HashMap Lean.Name (Std.HashSet Nat)
  inputs : Std.HashMap (Lean.Name × Var × Nat) Var

private def RoutePlan.returnDeps (plan : RoutePlan) : ReturnDeps := Id.run do
  let returned := plan.calls.map fun _ c =>
    let xs := Std.HashSet.ofList c.source.body.rets
    c.source.formals.zipIdx.foldl (init := ({} : Std.HashSet Nat)) fun positions (p, i) =>
      if p.mode.isNone && p.tl.lay.isObj && xs.contains p.x then positions.insert i else positions
  let mut inputs := {}
  for (f, c) in plan.calls do
    let mut sources : VarSet := {}
    for site in c.instances do
      if site.eligible.any (returned.getD site.callee.name {}).contains then
        sources := sources.insert site.site
    if sources.isEmpty then continue
    for site in c.instances do
      if site.eligible.isEmpty then continue
      let args := site.args.toArray
      for i in site.eligible do
        let some a := args[i]? | continue
        if sources.contains a.var then inputs := inputs.insert (f, site.site, i) a.var
  return { returned, inputs }

private def Solved.rejected (r : Solved) (deps : ReturnDeps) (ok : UniqSites) : Std.HashSet UniqKey := Id.run do
  let mut flows : Graph (Lean.Name × List Nat × Var × Option Nat) := {}
  let mut rejected := []
  for q in r.routes do
    if q.facts.uniq.isEmpty then continue
    let (root, cu) := match r.keyed[q.caller]? with | some (b, f) => (b, f.uniq) | none => (q.caller, [])
    let valid := Std.HashSet.ofList (ok.getD (root, cu, q.site) [])
    let returned := deps.returned.getD q.base {}
    for i in q.facts.uniq do
      let k := (root, cu, q.site, some i)
      if returned.contains i then flows := flows.insert k [(root, cu, q.site, none)]
      if !valid.contains i then rejected := k :: rejected
      else if let some y := deps.inputs[(root, q.site, i)]? then
        let src := (root, cu, y, none)
        flows := flows.insert src (k :: flows.getD src [])
  return (Graph.reach flows rejected).fold (init := {}) fun acc (f, us, x, i) =>
    match i with
    | some i => acc.insert (f, us, x, i)
    | none => acc

private def RoutePlan.confirm {σ β : Type} (plan : RoutePlan) (first : {r // plan.solve {} = .ok r}) (confirm : Solved → StateM σ (UniqSites × β)) :
    ExceptT HashClash (StateM σ) (Solved × Array String × Option β) := do
  let deps := plan.returnDeps
  let log (checks : Nat) := if checks == 0 then #[] else #[s!"unique\t-\tchecks\t{checks}"]
  let rec loop (r : Solved) (memo : RouteMemo plan) (banned : Std.HashSet UniqKey) (checks : Nat) : ExceptT HashClash (StateM σ) (Solved × Array String × Option β) := do
    let (ok, fin) ← confirm r
    let checks := checks + 1
    let fresh := r.rejected deps ok
    if fresh.isEmpty then return (r, log checks, some fin)
    let next := banned.union fresh
    if _h : plan.uniqHeight - next.size < plan.uniqHeight - banned.size then
      let (r, memo) ← ofExcept (plan.solve next (memo := memo))
      if r.routes.all (·.facts.uniq.isEmpty) then return (r, log checks, none)
      loop r memo next checks
    else
      let (r, _) ← ofExcept (plan.solve {} false memo)
      return (r, (log checks).push "fuel-out\tunique\tchecks\tno call site assumes a unique argument", none)
  termination_by plan.uniqHeight - banned.size
  decreasing_by exact _h
  loop first.val.1 first.val.2 {} 0

def inferBorrow (p0 : Program) (fixed : Lean.Name → Bool) (consts : Std.HashSet Lean.Name) (projOwn : Bool := false)
    (uniq : Lean.Name → List Var := fun _ => []) (jpb : Bool := true)
    (outside : Lean.Name → Bool := fun _ => false) (transfers : Std.HashSet (Lean.Name × Var) := {}) (inst : Lean.Name → Bool := fun _ => false) : Program :=
  let b := ({ fixed, consts, projOwn, uniq, jpb, outside, transfers, inst } : OwnScope).solveBase (OwnGraph.of p0) p0
  b.prog

def prepDecl (p : Program) (records : Reuse.Records) (iop : Lean.Name → Option String) (masks : Std.HashMap Lean.Name (List Bool))
    (consts : Std.HashSet Lean.Name) (reuse : Bool) (fixed : Lean.Name → Bool) (paramReset : Bool) (d : Decl) : Decl :=
  let d := { d with body := staticBoxes iop {} {} {} d.body }
  let stable := immortals d.body (constBound consts {} d.body)
  let borrowed := d.borrowed
  let unowned := unownedVars stable (insertAll {} borrowed) d.body
  let c0 : Ctx := { objs := objsOf d, unowned, masks, consts }
  let taken := takenReads d.body
  let noReset := unownedVars stable (insertAll {} (borrowed ++ d.lent ++ elemReads taken d.body ++
    (if paramReset || fixed d.name then [] else d.formals.map (·.x)))) d.body
  if reuse then Reuse.decl p records (fun e => (uses c0 e).1) noReset (Code.binders d.body) d taken else d

def releaseCaptures (c : Ctx) (code : Code) : Code :=
  if c.derived.isEmpty || !code.any (fun
    | .let _ _ _ (.op (.clo .keep) _) _ => true
    | _ => catchall% false) then code else
  let rec consumed (s : VarSet) (x : Var) : Nat → VarSet
    | 0 => s
    | n + 1 => match c.derived[x]? with
      | some p => if s.contains p || !c.owned p then s else consumed (s.insert p) p n
      | none => s
  let scope : Code.Scope VarSet := {
    letK := fun s _ _ e => (uses c e).1.foldl (fun s x => consumed s x c.derived.size) s }
  Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun s x t ct e _ k => match e with
      | .op (.clo .keep) [a] =>
        if !ct && a.cast.isNone && s.contains a.var && !Version.mentions x k then k else .let x t ct e k
      | _ => catchall% .let x t ct e k } scope) {} code

private def loopEdge (d : Decl) : Code → Bool
  | .let x t false (.call f _) (.ret y) =>
    f == d.name && x == y.var && d.tvars.isEmpty && !t.ty.hasNever && y.cast.isNone
  | _ => false

private def tailLoop (d : Decl) (c : Ctx) : Decl × Ctx :=
  let j := d.firstJoin
  let first := d.firstVar
  let ren := Std.HashMap.ofList (d.formals.zipIdx.map fun (p, i) => (p.x, first + i))
  let rename (x : Var) := ren.getD x x
  let ps := d.params.map fun (x, t) => (rename x, { t with facts := t.facts.mapVars rename })
  let body := Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e c k => match e with
      | .call _ xs => if loopEdge d c then .jmp j xs else .let x t ct e k
      | _ => catchall% .let x t ct e k }) () d.body
  let body : Code := .jp j ps {} (body.mapVars (.alpha rename)) (.jmp j (d.formals.map (.of ·.x)))
  let d := { d with body }
  let unowned := c.unowned.fold (fun s x => s.insert (rename x)) (insertAll {} d.borrowed)
  (d, { c with objs := objsOf d, unowned })

private def borrowDependencies (d : Decl) (c : Ctx) (cb : VarSet) : Graph Var :=
  let roots := (insertAll cb d.borrowed).fold (fun g x => g.insert x []) ({} : Graph Var)
  d.body.fold (fun g code => match code with
    | .let x _ _ e _ =>
      let src := provenance (fun _ => true) e
      match src.unownedParent? with
      | none => g
      | some p =>
        let extra := match src with
          | .borrowable _ _ (some a) => if c.stable.contains a then [] else [a]
          | _ => []
        g.insert x (p :: extra)
    | _ => g) roots

private def tailBorrows (d : Decl) (c : Ctx) (cb : VarSet) : Decl × Ctx :=
  if d.borrowed.isEmpty then (d, c) else
  let tails := d.body.collect fun
    | code@(.let x _ _ (.call f xs) (.ret y)) =>
      if f == d.name && x == y.var then
        let loop := loopEdge d code
        (d.formals.zip xs).filterMap fun (p, a) =>
          if p.borrowed && c.obj a.var then some (loop, p.x, a.var) else none
      else []
    | _ => []
  if tails.all (fun (_, _, a) => !c.owned a) then (d, c) else
  let jumps := jumpPairs {} d.body
  let deps := jumps.foldl (init := borrowDependencies d c cb) fun g (p, a) =>
    if !c.obj p then g else
    let args := g.getD p []
    g.insert p (if c.obj a then a :: args else args)
  let needed := Graph.reach deps (tails.map (·.2.2))
  let deps := jumps.foldl (fun g (p, _) => if needed.contains p || c.unowned.contains p then g else g.erase p) deps
  let deps := tails.foldl (fun g (loop, p, a) => if loop then g.insert p (a :: g.getD p []) else g) deps
  let c := { c with unowned := Graph.greatestClosed deps }
  if d.borrowed.all c.unowned.contains then (d, c) else tailLoop d c

def finishDecl (consts : Std.HashSet Lean.Name) (masks : Std.HashMap Lean.Name (List Bool)) (sums : Std.HashMap Ty.Key (List (List Ty)))
    (adts : Std.HashMap Ty.Key AdtInfo) (D : Ty.Datas)
    (borrow projOwn : Bool) (uniq : Lean.Name → List Var) (jpb : Bool) (d : Decl) : Decl :=
  let cb := constBound consts {} d.body
  let stable := immortals d.body cb
  let c0 : Ctx := { objs := objsOf d, unowned := {}, masks, consts, projOwn, uniq := insertAll {} (uniq d.name),
                    jpp := (if jpb then jpParams d else {}) }
  let borrowed := insertAll cb d.borrowed
  let un (jb : List Var) := unownedVars stable (insertAll borrowed jb) d.body
  let jb := if borrow then (jpBorrow c0 d fun _ jb => un jb).2 else []
  let (d, c) := tailBorrows d { c0 with stable, unowned := un jb } cb
  let c := { c with derived := if borrow then derivedOf (defOk c.unowned stable) {} d.body else {} }
  let r := rcL c {} (releaseCaptures c d.body)
  let dead := (d.formals.map (·.x)).filter fun x => c.owned x && !r.1.contains x
  let body := Reuse.moveIncs {} (reuseBoxes {} (decs dead (r.2 {})))
  let all := d.params ++ Code.binders body
  let tls := Std.HashMap.ofList all
  let field (s : Var) (c j : Nat) (l : Ty) : Option Place.TL := do
    let t ← tls[s]?
    let k ← D.valueField? adts t.lay t.key c j
    return .stated k l
  let body := if borrow then (moveFields (Decl.tyMap { d with body }) sums field {} {} body).run' (all.foldl (fun n (x, _) => max n (x + 1)) (d.tabMax + 1)) else body
  { d with body := coalesce body }

def keyedUniq (uniq : Lean.Name → List Var) (keyed : Lean.Name → Option (Lean.Name × SpecFacts)) (params : Std.HashMap Lean.Name Decl)
    (n : Lean.Name) : List Var :=
  match keyed n with
  | some (b, f) =>
    let ps := ((params[b]?).map (·.formals.map (·.x))).getD []
    let us := uniq b
    us ++ (f.uniq.filterMap (ps[·]?)).filter (!us.contains ·)
  | none => uniq n

structure UniqReq (σ : Type) where
  seed : Lean.Name → Var → List Nat
  confirm : Program → StateM σ UniqSites
  uses : Program → Std.HashSet (Lean.Name × Nat)

structure Config (σ : Type) where
  modes : Bool
  reuse : Bool := true
  borrow : Bool := true
  fixed : Lean.Name → Bool := fun _ => true
  paramReset : Bool := true
  projOwn : Bool := false
  uniq : Lean.Name → List Var := fun _ => []
  jpb : Bool := true
  outside : Lean.Name → Bool := fun _ => false
  transfers : Std.HashSet (Lean.Name × Var) := {}
  inst : Lean.Name → Bool := fun _ => false
  uniq? : Option (UniqReq σ) := none

structure Batch (σ κ : Type) where
  private mk ::
  private source : Program
  private scope : OwnScope
  private config : Config σ
  private rewrite : Decl → κ → Code
  private prepare : Decl → Decl
  private originals : List (Decl × Thunk Decl)

def Config.batch {σ κ : Type} (cfg : Config σ) (p : Program) (rewrite : Decl → κ → Code) : Batch σ κ :=
  let consts := constsOf p
  let iops := iopsOf p
  let prepare := prepDecl p (Reuse.recordsOf p) (iops[·]?) (masksOf p) consts cfg.reuse cfg.fixed cfg.paramReset
  let scope : OwnScope := ⟨cfg.fixed, consts, cfg.projOwn, cfg.uniq, cfg.jpb, cfg.outside, cfg.transfers, cfg.inst⟩
  ⟨p, scope, cfg, rewrite, prepare, p.decls.map fun d => (d, Thunk.mk fun _ => prepare d)⟩

private def Batch.edited? {σ κ : Type} (b : Batch σ κ) (edits : Std.HashMap Lean.Name κ) (d : Decl) : Option Decl :=
  edits[d.name]?.map fun e => { d with body := b.rewrite d e }

def Batch.input {σ κ : Type} (b : Batch σ κ) (edits : Std.HashMap Lean.Name κ) : Program :=
  b.source.mapDecls fun d => (b.edited? edits d).getD d

inductive FinishSource where
  | original (position : Nat)
  | variant (base : Lean.Name) (facts : SpecFacts)
  deriving BEq, Hashable, ReflBEq, LawfulBEq

structure FinishKey (κ : Type) where
  edit : Option κ
  source : FinishSource
  borrowed : List Bool
  uniq : List Var
  hasFacts : Bool
  reads : List (Lean.Name × List Bool)
  deriving BEq, Hashable, ReflBEq, LawfulBEq

structure Batch.Cache {σ κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (_ : Batch σ κ) where
  private mk ::
  private decls : Std.HashMap (FinishKey κ) Decl := {}

def Batch.start {σ κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (b : Batch σ κ) : b.Cache := {}

private def Batch.finish {σ κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (batch : Batch σ κ) (edits : Std.HashMap Lean.Name κ) (r : Solved)
    (memo : batch.Cache) (cache := true) : List Decl × batch.Cache := Id.run do
  let s := batch.scope
  let bases := batch.source.declMap
  let masks := masksOf r.prog
  let ku := keyedUniq s.uniq (r.keyed[·]?) bases
  let finish := finishDecl s.consts masks (sumsOf r.prog) r.prog.adtMap r.prog.datas batch.config.borrow s.projOwn ku s.jpb
  if !cache then return (r.prog.decls.map finish, memo)
  let count := batch.source.decls.length
  let mut decls := #[]
  let mut rows := {}
  for d in r.prog.decls, i in [:r.prog.decls.length] do
    let source := match r.keyed[d.name]? with
      | some (base, facts) => if i < count then FinishSource.original i else .variant base facts
      | none => .original i
    let reads := (maskDeps d.body).map fun n => (n, masks.getD n [])
    let root := match source with | .original _ => d.name | .variant base _ => base
    let key : FinishKey κ := ⟨edits[root]?, source, d.formals.map (·.borrowed), ku d.name, d.facts.isSome, reads⟩
    let result := match memo.decls[key]? with
      | some old => old
      | none => finish d
    decls := decls.push result
    rows := rows.insert key result
  return (decls.toList, ⟨rows⟩)

structure Outcome (α : Type) where
  value : α
  log : Array String := #[]
  clash : Option HashClash := none

def Outcome.checked {α : Type} (r : Outcome α) : Except HashClash (α × Array String) :=
  match r.clash with
  | some e => .error e
  | none => .ok (r.value, r.log)

structure Preview (σ : Type) (input : Program) where
  private mk ::
  private base : Option Program
  private requests : Std.HashMap Lean.Name (Array OwnReq)
  confirm : StateM σ (Outcome Program)

namespace Preview

variable {σ : Type} {input : Program}

structure Worker (v : Preview σ input) (name : Lean.Name) where
  private mk ::
  decl : Decl
  private sites : Std.HashMap Var OwnReq

private def mayShadow (n : Lean.Name) : Bool := match n with
  | .str _ tag => tag.length == ({} : SpecFacts).tag.length
  | _ => false

def decl? (v : Preview σ input) (n : Lean.Name) : Option Decl := do
  guard (v.requests.isEmpty || !mayShadow n)
  (← v.base).decl? n

def worker? (v : Preview σ input) (n : Lean.Name) : Option (Worker v n) := do
  let d ← v.decl? n
  return ⟨d, (v.requests.getD n #[]).foldl (fun m r => m.insert r.site r) {}⟩

inductive Route where
  | direct (target : Lean.Name)
  | required (base : Lean.Name) (fixed : SpecFacts)
  | optional (base : Lean.Name) (positions : List Nat)

def Worker.find? {α : Type} {v : Preview σ input} {n : Lean.Name} (w : Worker v n) (chain : VarSet)
    (call : Var → Var → Route → Option α) (project : Var → α) : Option α :=
  w.decl.body.find? fun
    | .let site _ _ (.call g xs) _ => do
      let x ← xs.find? (chain.contains ·.var)
      let route := match w.sites[site]? with
        | none => Route.direct g
        | some r => match r.restrict (fun _ => false) with
          | some fixed => .required r.base fixed.facts
          | none => .optional r.base r.facts.uniq
      call site x.var route
    | .let _ _ _ (.proj _ x) _ | .let _ _ _ (.field _ x) _ | .let _ _ _ (.vfield _ _ x) _ =>
      if chain.contains x.var then some (project x.var) else none
    | _ => catchall% none

end Preview

@[nospecialize] def Batch.preview {σ κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (b : Batch σ κ) (edits : Std.HashMap Lean.Name κ) :
    Preview (σ × b.Cache) (b.input edits) :=
  let cfg := b.config
  let s := b.scope
  let q := b.source.withDecls <| b.originals.map fun (d, original) => match b.edited? edits d with
    | some d => b.prepare d
    | none => original.get
  let direct (r : Solved) (clash : Option HashClash := none) : Preview (σ × b.Cache) (b.input edits) :=
    ⟨if clash.isSome then none else some r.prog, {}, fun (st, memo) =>
      let (ds, memo) := b.finish edits r memo (!edits.isEmpty || !memo.decls.isEmpty)
      ({ value := r.prog.withDecls ds, clash }, st, memo)⟩
  if !cfg.borrow then direct { prog := q, routes := #[], keyed := {} } else
  let uniq? := cfg.uniq?
  let g := OwnGraph.of q
  let b0 := s.solveBase g q
  let plan := s.planRoutes cfg.modes g q b0 ((uniq?.map (·.uses q)).getD {}) ((uniq?.map (·.seed)).getD fun _ _ => [])
  let failed (clash : HashClash) := direct { prog := b0.prog, routes := #[], keyed := {} } (some clash)
  match h : plan.solve {} with
  | .error clash => failed clash
  | .ok first =>
    match uniq? with
    | none => direct first.1
    | some u =>
    if first.1.routes.all (·.facts.uniq.isEmpty) then direct first.1 else
    let check (r : Solved) : StateM (σ × b.Cache) (UniqSites × List Decl) := fun (st, memo) =>
      let (ds, memo) := b.finish edits r memo
      let (sites, st) := u.confirm (r.prog.withDecls ds) st
      ((sites, ds), st, memo)
    ⟨some b0.prog, plan.requests, fun state =>
      let (r, st, memo) := (plan.confirm ⟨first, h⟩ check).run state
      match r with
      | .ok (r, log, fin) =>
        let (ds, memo) := match fin with | some ds => (ds, memo) | none => b.finish edits r memo
        ({ value := r.prog.withDecls ds, log }, st, memo)
      | .error clash => (failed clash).confirm (st, memo)⟩

def Config.run {σ : Type} (cfg : Config σ) (p : Program) : StateM σ (Outcome Program) :=
  fun st =>
    let b := cfg.batch p fun d (_ : Unit) => d.body
    let (r, st, _) := (b.preview {}).confirm (st, b.start)
    (r, st)

def countsLog {σ : Type} (modes : Bool) (p : Program) (reuse borrow : Bool := true) (fixed : Lean.Name → Bool := fun _ => true) (paramReset : Bool := true) (projOwn : Bool := false)
    (uniq : Lean.Name → List Var := fun _ => []) (jpb : Bool := true)
    (outside : Lean.Name → Bool := fun _ => false) (transfers : Std.HashSet (Lean.Name × Var) := {}) (inst : Lean.Name → Bool := fun _ => false)
    (uniq? : Option (UniqReq σ) := none) : StateM σ (Outcome Program) :=
  let cfg : Config σ := { modes, reuse, borrow, fixed, paramReset, projOwn, uniq, jpb, outside, transfers, inst, uniq? }
  cfg.run p

def countsChecked (modes : Bool) (p : Program) (reuse borrow : Bool := true)
    (fixed : Lean.Name → Bool := fun _ => true) (paramReset : Bool := true) (projOwn : Bool := false)
    (uniq : Lean.Name → List Var := fun _ => []) (jpb : Bool := true)
    (outside : Lean.Name → Bool := fun _ => false) (transfers : Std.HashSet (Lean.Name × Var) := {}) (inst : Lean.Name → Bool := fun _ => false)
    (uniq? : Option (UniqReq Unit) := none) :
    Except HashClash (Program × Array String) :=
  ((countsLog modes p reuse borrow fixed paramReset projOwn uniq jpb outside transfers inst uniq?).run' ()).checked

def counts (modes : Bool) (p : Program) (reuse borrow : Bool := true) (fixed : Lean.Name → Bool := fun _ => true) (paramReset : Bool := true) (projOwn : Bool := false)
    (uniq : Lean.Name → List Var := fun _ => []) (jpb : Bool := true)
    (outside : Lean.Name → Bool := fun _ => false) (transfers : Std.HashSet (Lean.Name × Var) := {}) (inst : Lean.Name → Bool := fun _ => false)
    (uniq? : Option (UniqReq Unit) := none) : Program :=
  ((countsLog modes p reuse borrow fixed paramReset projOwn uniq jpb outside transfers inst uniq?).run' ()).value

def program (out : Outcome Program) : Except String (Program × Array String) := do
  let (p, log) ← out.checked.mapError HashClash.text
  return (← JpOwnership.program p, log)

def reuseBinders (c : Code) : List Var := c.collect fun
  | .let x _ _ (.reuse ..) _ => [x]
  | _ => []

structure ReuseTabs where
  records : Reuse.Records
  masks : Std.HashMap Lean.Name (List Bool)
  consts : Std.HashSet Lean.Name
  iops : Std.HashMap Lean.Name String

def ReuseTabs.of (p : Program) : ReuseTabs := { records := Reuse.recordsOf p, masks := masksOf p, consts := constsOf p, iops := iopsOf p }

def reusedAllocs (p : Program) (t : ReuseTabs) (fixed : Lean.Name → Bool := fun _ => true) (paramReset : Bool := true) (d : Decl) : VarSet :=
  insertAll {} (reuseBinders (prepDecl p t.records (t.iops[·]?) t.masks t.consts true fixed paramReset d).body)

def stripFrozen (p : Program) (word : Nat := 64) : Except String Program := do
  let onces := oncesOf p
  let cx := { Ownership.cxOf p with frozen := some (word, onces) }
  let ds ← p.decls.mapM fun d => do
    let fv := frozenIn cx.consts onces word d
    if fv.isEmpty then return d
    (JpOwnership.decl cx { d with body := stripCounts fv d.body }).mapError fun why => s!"leaner: after frozen: {d.name}: {why}"
  return p.withDecls ds

end Hpl.RC

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def frozen : Pass Unit Unit phC phC where
  name := "frozen"
  Params := Nat
  params c _ := c.flags.word
  run word _ prog := return (.out (← ofExcept (RC.stripFrozen prog word)), ())

end Hpl.Pipeline.Passes
