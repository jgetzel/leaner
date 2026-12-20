module

import Hpl.Front.CodeKit
public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
public import Hpl.Front.IRUtil
public import Hpl.Sem.Interp
public import Hpl.Sem.WP
public import Hpl.Pass.Imply
import Hpl.Pass.Nest
import Hpl.Pass.Place
import Hpl.Front.WalkP
import Gear.Dedup
import Gear.Graph
import Hpl.Pass.Hoist
open Gear

public section

section
namespace Hpl.Interp

abbrev RO {α : Type} (m : M α) : Prop := WP.Keeps St.heap m

end Hpl.Interp

namespace Hpl.NestHoist

structure Test where
  lets : List (Var × Place.TL × Bool × Expr)
  g : Var

end Hpl.NestHoist

namespace Hpl.Pass.NestHoist
open Hpl.Interp

inductive Scalar : Expr → Prop
  | nat {n : Nat} : n < 2 ^ 63 → Scalar (.lit (.nat n))
  | bool {b : Bool} : Scalar (.lit (.bool b))
  | int {ty : Ty} {n : Nat} : Scalar (.lit (.int ty n))
  | f64 {b : UInt64} : Scalar (.lit (.f64 b))
  | f32 {b : UInt32} : Scalar (.lit (.f32 b))
  | erased : Scalar (.lit .erased)
  | natBox {y : Operand} : Scalar (.natBox y)
  | natSmall {t : Ty} {y : Operand} : Scalar (.natSmall t y)
  | arith {op : ArithOp} {a b : Operand} : Scalar (.arith op a b)
  | natCmp {op : ArithOp} {a b : Operand} {sr : Bool} : Scalar (.natCmp op a b sr)
  | size {el : Ty} {a : Operand} : Scalar (.op (.arr .size el) [a])
  | usize {el : Ty} {a : Operand} : Scalar (.op (.arr .usize el) [a])
  | excl {a : Operand} : Scalar (.op (.excl .test) [a])

def ExclSpec (cx : Interp.Ctx) : Prop :=
  ∀ n d env t xs, Interp.RO (Interp.expr n cx d env t (.op (.excl .test) xs))


end Hpl.Pass.NestHoist
end

section
namespace Hpl.NestHoist

open Std (HashMap HashSet)

def slowJps (mo : Fresh.MadeMap) (c : Code) : HashSet JoinId := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .jp j [] _ (.let _ _ _ (.call g _) _, b) (_, k) => if Fresh.isSlowIn mo g then ((k ()).insert j).union (b ()) else (b ()).union (k ())
  | .jp _ _ _ (_, b) (_, k) => (b ()).union (k ())
  | .let _ _ _ _ (_, k) | .inc _ _ (_, k) | .dec _ (_, k) => k ()
  | .cases _ alts d => alts.foldl (fun s p => s.union (p.2.2 ())) ((d.map (·.2 ())).getD {})
  | .jmp .. | .ret .. | .unreachable => {}) () c

def jumpedTo (c : Code) : HashSet JoinId := Code.para (fun _ fc => match fc with
  | .jmp j _ => ({} : HashSet JoinId).insert j
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k
  | .jp _ _ _ b k => b.union k
  | .cases _ alts d => alts.foldl (fun s p => s.union p.2) (d.getD {})
  | .ret .. | .unreachable => {}) c

def dropJps (dead : HashSet JoinId) (c : Code) : Code := Code.walk (ρ := Unit) (fun _ c fc => match fc with
  | .jp j ps jc b k => if dead.contains j then k () else .jp j ps jc (b ()) (k ())
  | .let x t ct e k => .let x t ct e (k ())
  | .inc x n k => .inc x n (k ())
  | .dec x k => .dec x (k ())
  | .cases x alts d => .cases x (alts.map fun p => (p.1, p.2 ())) (d.map (· ()))
  | .jmp .. | .ret .. | .unreachable => c) () c

structure St where
  facts : Imply.F
  next : Var
  dmap : HashMap Var Operand := {}
  scal : HashSet Var
  pending : List (Var × Place.TL × Bool × Expr) := []
  tests : Array Test := #[]
  used : HashSet Nat := {}
  bad : Option String := none
  fuelOut : Bool := false

abbrev M := StateM St

structure Env where
  bits : Nat
  defs : HashMap Var (Place.TL × Bool × Expr)
  inv : HashMap Var Var
  chain : HashMap Var (Nat × Var)
  slow : HashSet JoinId
  jpInv : HashMap Var Var
  keys : HashMap Var Ty.Lean
  dbg : String := ""

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }

inductive Refusal where
  | fuelOut
  | kept (why : String)

def Refusal.why : Refusal → String
  | .fuelOut => "fuel-out"
  | .kept why => why

def noteFuelOut : M Unit := modify fun s => { s with fuelOut := true }

def resolveN (jpInv : HashMap Var Var) : Nat → Var → Option Var
  | 0, _ => none
  | n + 1, v => match jpInv[v]? with | some w => resolveN jpInv n w | none => some v

def resolve (en : Env) (v : Var) : Option Var := resolveN en.jpInv (en.jpInv.size + 1) v

def slice (en : Env) : Nat → Var → M (Option Operand)
  | 0, _ => do noteFuelOut; return none
  | fuel + 1, v => do
    if let some d := (← get).dmap[v]? then return some d
    if let some d := en.inv[v]? then return some (.of d)
    if let some w := en.jpInv[v]? then
      let r ← slice en fuel w
      if let some r' := r then modify fun s => { s with dmap := s.dmap.insert v r' }
      return r
    let some (ty, ct, e) := en.defs[v]? | return none
    let sub (a b : Operand) : Operand := { var := b.var, cast := a.cast.or b.cast }
    let put (e' : Expr) : M (Option Operand) := do
      let x ← fresh
      modify fun s => { s with pending := s.pending ++ [(x, ty, ct, e')], dmap := s.dmap.insert v (.of x) }
      return some (.of x)
    let sc (y : Var) : M Bool := do
      let st ← get
      let known : M Bool := match resolve en (st.facts.c y) with
        | some r => pure (st.scal.contains r)
        | none => do noteFuelOut; pure false
      let some (yt, _, ye) := en.defs[y]? | known
      match ye with
        | .op (.arr .size _) _ | .op (.arr .usize _) _ => return true
        | .conv cv _ => match cv.kind yt.key with
          | .natBox => return true
          | .box | .unbox | .rebox | .natSmall | .retag | .reshape => known
        | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. | .op .. => known
    match e with
    | .lit (.nat n) => if n ≤ Narrow.smallMaxOn en.bits then put (.lit (.nat n)) else return none
    | .lit (.str _) | .lit (.static _) | .lit (.boxed ..) => return none
    | .lit l@(.bool ..) | .lit l@(.int ..) | .lit l@(.f64 ..) | .lit l@(.f32 ..) | .lit l@(.erased ..) => put (.lit l)
    | .var y => do
      let some y' ← slice en fuel y | return none
      let a : Operand := { var := y'.var, cast := if ct then some ty.ty else (sub y y').cast }
      modify fun s => { s with dmap := s.dmap.insert v a }
      return some a
    | .conv cv y => match cv.kind ty.key with
      | .natBox => do
        let some y' ← slice en fuel y | return none
        put (.conv cv (sub y y'))
      | .natSmall => do
        unless ← sc y do return none
        let some y' ← slice en fuel y | return none
        put (.conv cv (sub y y'))
      | .box | .unbox | .rebox | .retag | .reshape => return none
    | .arith op a b => do
      let some a' ← slice en fuel a | return none
      let some b' ← slice en fuel b | return none
      put (.arith op (sub a a') (sub b b'))
    | .natCmp op a b sr => do
      let some a' ← slice en fuel a | return none
      let some b' ← slice en fuel b | return none
      put (.natCmp op (sub a a') (sub b b') sr)
    | .op (.arr op el) [a] =>
      if op matches .size | .usize then
        let some (i, da) := en.chain[a.var]? | return none
        modify fun s => { s with used := s.used.insert i }
        put (.op (.arr op el) [{ a with var := da }])
      else return none
    | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .mk .. | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. | .op .. => return none

def sliceFuel (en : Env) : Nat := en.jpInv.size + en.defs.size + 1

def takeTest (g : Var) : M Unit :=
  modify fun s => { s with tests := s.tests.push { lets := s.pending, g }, pending := [] }

def knownScalar (r : Var) : M Unit := modify fun s => { s with scal := s.scal.insert r }

def hoistGuard (en : Env) (g : Var) : M Bool := do
  let some (_, _, e) := en.defs[g]? | return false
  let saved := (← get).dmap
  modify fun s => { s with pending := [] }
  let finish (r : Option Operand) : M Bool := do
    match r with
    | some gd => takeTest gd.var; return true
    | none => modify fun s => { s with pending := [], dmap := saved }; return false
  match e with
  | .op (.excl .test) [v] =>
    let some (i, _) := en.chain[v.var]? | return false
    modify fun s => { s with used := s.used.insert i }
    return true
  | _ =>
    let r ← slice en (sliceFuel en) g
    if r.isSome then
      if let .natCmp .le a _ _ := e then
        match resolve en ((← get).facts.c a) with
        | some r => if en.inv.contains r then knownScalar r
        | none => noteFuelOut
      return ← finish r
    modify fun s => { s with pending := [], dmap := saved }
    let f := (← get).facts
    let some (strict, a, b, sr) := (match e with
      | .arith .lt a b => some (true, a, b, none)
      | .arith .le a b => some (false, a, b, none)
      | .natCmp .lt a b sr => some (true, a, b, some sr)
      | .natCmp .le a b sr => some (false, a, b, some sr)
      | _ => catchall% none) | return false
    let ca := f.c a
    let some (st, _, s) := f.rel.find? (fun (_, a', s') => a' == ca && (resolve en s').any en.inv.contains) | do
      if f.rel.any fun (_, a', s') => a' == ca && (resolve en s').isNone then noteFuelOut
      return false
    let some s := resolve en s | do noteFuelOut; return false
    unless (← get).scal.contains s do return false
    let some b' ← slice en (sliceFuel en) b | do modify fun s => { s with pending := [], dmap := saved }; return false
    let sd := en.inv[s]!
    let op : ArithOp := if strict && !st then .lt else .le
    let bo : Operand := { var := b'.var, cast := b.cast.or b'.cast }
    match sr with
    | some sr =>
      let x ← fresh
      modify fun q => { q with pending := q.pending ++ [(x, Place.TL.bool, false, Expr.natCmp op (Operand.of sd) bo sr)] }
      finish (some (.of x))
    | none =>
      let (su, x) := (← fresh, ← fresh)
      modify fun q => { q with pending := q.pending ++ [(su, Place.TL.natWord .usize, false, Expr.natSmall .usize (Operand.of sd)), (x, Place.TL.bool, false, Expr.arith op (Operand.of su) bo)] }
      finish (some (.of x))

def walk (en : Env) (c : Code) : M Code := Code.walkP (ρ := Unit) (fun _ c fc => match fc with
  | .let x t ct e (_, k) => do
    modify fun s => { s with facts := s.facts.bind (e.conv?.map fun (cv, _) => cv.kind t.key) x e }
    return .let x t ct e (← k ())
  | .jp j ps jc (b0, b) (_, k) => do
    let f := (← get).facts
    let b' ← if en.slow.contains j then pure b0 else b ()
    modify fun s => { s with facts := f }
    return .jp j ps jc b' (← k ())
  | .cases g alts d => do
    let toSlow (c : Code) := match c with | .jmp j [] => en.slow.contains j | _ => false
    let slowEdge := ((alts.lookup 0).any (toSlow ·.1)) || ((alts.lookup 0).isNone && d.any (toSlow ·.1))
    let other : M Code := do
      let f := (← get).facts
      let alts' ← alts.mapM fun p => do
        modify fun s => { s with facts := if p.1 == 1 then f.taken g else f }
        return (p.1, ← p.2.2 ())
      modify fun s => { s with facts := f }
      let d' ← match d with
        | some (_, a) => some <$> a ()
        | none => pure none
      return .cases g alts' d'
    match (alts.lookup 1).orElse fun _ => d with
    | some (_, tb) =>
      if slowEdge && alts.length ≤ 2 then
        let f := (← get).facts
        if f.decided g then
          let f' := f.taken g
          modify fun s => { s with facts := f' }
          return ← tb ()
        let ok ← hoistGuard en g
        if ok then
          let f' := f.taken g
          modify fun s => { s with facts := f' }
          let r ← tb ()
          return r
        modify fun s => { s with bad := s.bad <|> some s!"guard x_{g} is not invariant ({repr (en.defs[g.var]?.map (·.2.2))}){en.dbg}" }
        return c
      else other
    | none => other
  | .inc x n (_, k) => return .inc x n (← k ())
  | .dec x (_, k) => return .dec x (← k ())
  | .jmp .. | .ret .. | .unreachable => return c) () c


def jpInvOf (body : Code) : HashMap Var Var :=
  let js := body.jumpVars
  (Code.joins body).foldl (init := {}) fun m (j, ps) =>
    ps.zipIdx.foldl (init := m) fun m ((p, _), i) =>
      let others := ((js.filter (·.1 == j)).filterMap fun (_, xs) => xs[i]?).filter (· != p)
      match others with
      | v :: rest => if rest.all (· == v) then m.insert p v else m
      | [] => m

def seeded (bits : Nat) (t : Decl) (jpInv : HashMap Var Var) : Imply.F :=
  let rec root (v : Var) : Nat → Var | 0 => v | n + 1 => match jpInv[v]? with | some w => root w n | none => v
  let bounds := t.bounds
  jpInv.toList.foldl (fun f (p, _) => match bounds.lookup (root p 8) with | some b => f.setUb p b | none => f)
    (bounds.foldl (fun f (x, b) => f.setUb x b) { bits })

def fold (bits : Nat) (t : Decl) : Decl := { t with body := Imply.go (seeded bits t (jpInvOf t.body)) t.body }

def hoistDecl (bits : Nat) (mo : Fresh.MadeMap) (t : Decl) (disp : Decl) : Except Refusal (Decl × Array Test × Nat × List Var) := do
  let slow := slowJps mo t.body
  if slow.isEmpty then throw (.kept "no inlined dispatcher")
  let self := Version.selfTail t.name t.body
  unless t.formals.length ≤ disp.formals.length do throw (.kept "dispatcher arity mismatch")
  let aligned := (t.formals.zip disp.formals).zipIdx
  let inv : HashMap Var Var := aligned.foldl (init := {}) fun m ((p, q), i) =>
    if self.all (·[i]?.map (·.var) == some p.x) then m.insert p.x q.x else m
  let mut chainV : HashMap Var (Nat × Var) := {}
  let mut cands : List (Nat × Var) := []
  for ((p, q), i) in aligned do
    let (a, ty) := p.binder
    if (ty.lay == .obj || ty.lay matches .arr _) && !p.borrowed then
      let c := Hoist.chain a t.body
      if c.size > 1 && Hoist.writesChain c t.body then
        cands := cands ++ [(i, a)]
        for v in c.toList do chainV := chainV.insert v (i, q.x)
  if cands.isEmpty then throw (.kept "no array parameter with an in-place write")
  let jpInv := jpInvOf t.body
  let js := t.body.jumpVars
  let en : Env := { bits, defs := Hoist.defsT {} t.body, inv, chain := chainV, slow, jpInv, keys := t.keyMap, dbg := s!" jps={repr ((Code.joins t.body).map fun (jp : JoinId × List (Var × Place.TL)) => (jp.1, jp.2.map (·.1)))} jumps={repr js} params={repr (t.params.map fun (q : Var × Place.TL) => q.1)} inv={repr inv.toList} jpInv={repr jpInv.toList}" }
  let f0 := seeded bits t jpInv
  let (body, st) := (walk en t.body).run { facts := f0, next := disp.firstVar, scal := HashSet.ofList (t.bounds.map (·.1)) }
  if st.fuelOut then throw .fuelOut
  if let some why := st.bad then throw (.kept why)
  let dead := slow.toList.filter fun j => !(jumpedTo body).contains j
  unless dead.length == slow.size do throw (.kept "a guard of the inlined dispatcher stays")
  let body := (Code.dce (fun _ e => e matches .op (.excl .test) _) (dropJps (HashSet.ofList dead) body)).1
  let t2 := { t with body }
  let jps := Hoist.jpsOf body
  let mut guarded : HashSet Var := {}
  for (i, a) in cands do
    unless st.used.contains i do continue
    let c := Hoist.chain a body
    if let some why := Hoist.blocker mo t2 i c jps body then throw (.kept why.text)
    guarded := c.fold (·.insert ·) guarded
    let p := disp.formals[i]!
    if p.borrowed || Hoist.hasInc p.x disp.body then throw (.kept s!"the dispatcher adds a reference to x_{p.x}")
  let writes := Hoist.guardedWrites body guarded {} (t.writes.withoutSpare.current body)
  return ({ t2 with writes }, st.tests, st.next, cands.filter (st.used.contains ·.1) |>.map (·.1))

private def guardEntry (slow : JoinId) (wrap : Code → Code) (entry : Code) : Code :=
  let fallback : Code → Bool
    | .jmp j [] => j == slow
    | _ => false
  let guarded (c : Code) (more : Option Code) := match more with
    | some body => body
    | none => wrap c
  let extend := Code.walkP (ρ := Unit) (γ := Option Code) (fun _ _ fc => match fc with
    | .let x t ct e (_, k) => (k ()).map (.let x t ct e ·)
    | .inc x n (_, k) => (k ()).map (.inc x n ·)
    | .dec x (_, k) => (k ()).map (.dec x ·)
    | .cases .. =>
      let arms := fc.children
      if arms.any (fallback ·.1) && (arms.filter fun a => !fallback a.1).length == 1 then
        some (fc.map fun (c, k) => if fallback c then c else guarded c (k ())).embed
      else none
    | .jp .. | .jmp .. | .ret .. | .unreachable => none) () entry
  guarded entry extend

private structure Plan where
  worker : Decl
  dispatcher : Decl
  message : String

private def compatiblePlans (mo : Fresh.MadeMap) (ds : List Decl) (plans : Array Plan) : Array Plan := Id.run do
  let mut owner : HashMap Lean.Name Lean.Name := {}
  let mut blocked := []
  for h in plans do
    for d in [h.worker, h.dispatcher] do
      if let some w := owner[d.name]? then blocked := w :: h.worker.name :: blocked
      else owner := owner.insert d.name h.worker.name
  let bypassed (d : Decl) := d.body.callees.filter fun f =>
    owner[f]? == some f && !Hoist.guardedCaller mo f d.name
  for h in plans do
    blocked := bypassed h.worker ++ bypassed h.dispatcher ++ blocked
  let mut restored : Graph Lean.Name := {}
  for d in ds do
    let fs := bypassed d
    if fs.isEmpty then continue
    match owner[d.name]? with
    | none => blocked := fs ++ blocked
    | some w => restored := restored.insert w (fs ++ restored.getD w [])
  if blocked.isEmpty then return plans
  let rejected := restored.reach blocked
  return plans.filter fun h => !rejected.contains h.worker.name

private def install (p : Program) (plans : Array Plan) : Program :=
  if plans.isEmpty then p else
  let ds := plans.foldl (init := ({} : HashMap Lean.Name Decl)) fun ds h =>
    (ds.insert h.worker.name h.worker).insert h.dispatcher.name h.dispatcher
  p.mapDecls fun d => ds.getD d.name d

def program (bits : Nat) (p : Program) (facts : PassCache.Facts.Index) : Program × Array String := Id.run do
  let mut plans : Array Plan := #[]
  let mut log := #[]
  let nc := Nest.candidates p facts
  let G := Place.Types.ofProgram p
  let mo := Fresh.madeOf p.decls
  for d in p.decls do
    let some base := Hoist.fastBase? mo d.name | continue
    let some disp := p.decl? base | continue
    let some sj := Hoist.slowJp? mo base disp.body | continue
    unless disp.body.callsTo d.name do continue
    let t := fold bits (Nest.nestDecl G nc.1 nc.2 d).1
    if (slowJps mo t.body).isEmpty then continue
    match hoistDecl bits mo t disp with
    | .error why =>
      if why matches .fuelOut then log := log.push s!"fuel-out\tnest-hoist\t{d.name}"
      log := log.push s!"nest-hoist\t{d.name}\tkept\t{why.why}"
    | .ok (t2, tests, n, arrs) =>
      let .jp j ps jc slow entry := disp.body | continue
      let guardFast (k0 : Code) : Code :=
        let withTests := tests.toList.foldr (init := k0) fun tst k =>
          Code.wrapLets tst.lets (.cases (Operand.of tst.g) [(1, k)] (some (.jmp sj [])))
        arrs.foldr (init := withTests) fun i k =>
          let g := n + i
          .let g (.bool) false (.op (.excl .test) [Operand.of disp.formals[i]!.x]) (.cases (Operand.of g) [(1, k)] (some (.jmp sj [])))
      let disp2 := { disp with body := .jp j ps jc slow (guardEntry sj guardFast entry) }
      let message := s!"nest-hoist\t{d.name}\thoisted\ttests={tests.size}\tarrays={arrs.length}"
      plans := plans.push ⟨t2, disp2, message⟩
  if plans.isEmpty then return (p, log)
  plans := compatiblePlans mo p.decls plans
  return (install p plans, log ++ plans.map (·.message))

end Hpl.NestHoist
end

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def nestHoist : Pass Unit Unit phC phC :=
  withJpContracts {
    name := "nest-hoist"
    Params := Nat × PassCache.Facts.Index
    params c _ := (c.flags.word, c.facts.index)
    enabled c := !c.flags.off .nest && !c.flags.off .nesthoist
    finish := .snapS
    run prm _ p := do return (.out (← logged (NestHoist.program prm.1 p prm.2)), ()) }

end Hpl.Pipeline.Passes
