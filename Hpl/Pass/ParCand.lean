module

import Hpl.Front.CodeKit
import Gear.Graph
import Hpl.Pass.Nonblocking
import Hpl.Pass.ParCheck
import Hpl.Front.IRUtil
import Hpl.Front.Analysis
import Hpl.Pass.Report
import Hpl.Front.LeanWf
import Hpl.Front.Fresh
import Hpl.Front.PrimSym
import Gear.Dedup
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl.ParCand

open Lean

private def breakEvenT4 : Nat := 15000
private def breakEvenT16 : Nat := 60000
private def minBodyNs : Nat := 12

private def defsOf (c : Code) : List (Var × Expr) := c.letList.map fun (x, _, _, e) => (x, e)

private def unsignedOrNat (t : Num) : Bool := t == .nat || Prim.unsigned.contains t

private inductive ScalarOp where
  | arith (op : ArithOp)
  | prim (op : PrimOp)
  deriving BEq

private def ScalarOp.ofExpr? : Expr → Option (ScalarOp × Operand × Operand)
  | .arith op x y => some (.arith op, x, y)
  | .prim f [x, y] => (Prim.op? f).map fun op => (.prim op, x, y)
  | _ => catchall% none

private def ScalarOp.isAdd : ScalarOp → Bool
  | .arith .add | .prim (.int .add) => true
  | .prim (.num t .add) => unsignedOrNat t
  | _ => false

private def ScalarOp.assoc : ScalarOp → Bool
  | .arith op => (op matches .add | .mul)
  | .prim (.int op) => (op matches .add | .mul)
  | .prim (.num t op) => unsignedOrNat t && op.assoc
  | _ => false

private def ScalarOp.isFloatReduction : ScalarOp → Bool
  | .prim (.float _ op) => (op matches .add | .mul)
  | _ => false

private def ScalarOp.show : ScalarOp → String
  | .arith op => reprStr op
  | .prim op => (Prim.nameOf? op).map Name.toString |>.getD (reprStr op)

private inductive IndexExpr where
  | induction
  | invariant (v : Var)
  | opaqueVar (v : Var)
  | lit (n : Nat)
  | bin (op : ScalarOp) (lhs rhs : IndexExpr)
  deriving BEq

private def IndexExpr.show : IndexExpr → String
  | .induction => "i"
  | .invariant v => s!"x{v}"
  | .opaqueVar v => s!"?{v}"
  | .lit n => toString n
  | .bin op a b => s!"({a.show} {op.show} {b.show})"

private structure NormalIndex where
  key : IndexExpr
  inv : Bool
  aff : Bool

private def NormalIndex.bin (op : ScalarOp) (a b : NormalIndex) : NormalIndex :=
  ⟨.bin op a.key b.key, a.inv && b.inv, op.isAdd && ((a.aff && b.inv) || (a.inv && b.aff))⟩

private def nrm (defs : List (Var × Expr)) (invP : List Var) (ind : Var) (fuel : Nat) (v : Var) : NormalIndex :=
  if v == ind then ⟨.induction, false, true⟩
  else if invP.contains v then ⟨.invariant v, true, false⟩
  else match defs.lookup v with
    | none => ⟨.opaqueVar v, false, false⟩
    | some e =>
      let opq : NormalIndex := ⟨.opaqueVar v, false, false⟩
      if _h : fuel = 0 then opq else
      let r := fun y => nrm defs invP ind (fuel - 1) y
      match e with
      | .lit (.int _ n) | .lit (.nat n) => ⟨.lit n, true, false⟩
      | .var x => r x
      | .conv cv x => if cv.mode matches .copy then r x else opq
      | .arith op x y => NormalIndex.bin (.arith op) (r x) (r y)
      | .prim f [x, y] =>
        match Prim.op? f with
        | some op@(.num t _) => if unsignedOrNat t then NormalIndex.bin (.prim op) (r x) (r y) else opq
        | _ => opq
      | .call .. | .ctor .. | .proj .. | .pap .. | .ap .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .lit (.bool ..) | .lit (.f64 ..) | .lit (.f32 ..) | .lit (.erased ..) | .lit (.str ..) | .lit (.boxed ..) | .lit (.static ..) | .prim .. => opq
termination_by fuel

private def redOp? (defs : List (Var × Expr)) (a p : Var) : Option ScalarOp := do
  let (op, x, y) ← (defs.lookup a).bind ScalarOp.ofExpr?
  guard ((op.assoc || op.isFloatReduction) && ((x.var == p) != (y.var == p)))
  return op

private partial def litVal (defs : List (Var × Expr)) (v : Var) : Option Nat :=
  match defs.lookup v with
  | some (.lit (.int _ n)) | some (.lit (.nat n)) => some n
  | some (.var x) => litVal defs x
  | some (.conv cv x) => if cv.mode matches .copy then litVal defs x else none
  | none | some (.lit (.bool ..)) | some (.lit (.f64 ..)) | some (.lit (.f32 ..)) | some (.lit (.erased ..)) | some (.lit (.str ..)) | some (.lit (.boxed ..)) | some (.lit (.static ..)) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.proj ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk ..) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => none

private def incr? (defs : List (Var × Expr)) (invP : List Var) (a p : Var) : Bool :=
  let pos (v : Var) := (litVal defs v).any (· > 0) || (nrm defs invP p 4 v).inv
  ((defs.lookup a).bind ScalarOp.ofExpr?).any fun (op, x, y) =>
    op.isAdd && ((x.var == p && pos y) || (y.var == p && pos x))

private def tails (d : Decl) : List (List Var) :=
  (Nonblocking.order d.body).filterMap fun | .let x _ _ (.call g xs) (.ret y) => if x == y.var && g == d.name then some (xs.map (·.var)) else none | _ => none

private def uses (d : Decl) (p : Var) : Nat :=
  (Nonblocking.order d.body).foldl (init := 0) fun n c => n + match c with
    | .let _ _ _ e _ => ((Expr.vars e).filter (· == p)).length
    | .cases x .. => if x.var == p then 1 else 0
    | .jmp _ xs => (xs.filter (·.var == p)).length
    | .jp .. | .ret .. | .unreachable .. | .inc .. | .dec .. => 0

private inductive Role where
  | inv | ind | red (op : ScalarOp) | arr | carried
  deriving BEq

private def Role.show : Role → String
  | .inv => "inv" | .ind => "ind" | .red op => s!"red({op.show})" | .arr => "arr" | .carried => "carried"

private inductive Detail where
  | text (message : String)
  | floatReduction (v : Var) (role : Role)
  | crossIndex (v : Var) (keys : List IndexExpr)

private def Detail.show : Detail → String
  | .text message => message
  | .floatReduction v role => s!"x_{v} is a {role.show} reduction: reassociation changes the result"
  | .crossIndex v keys => s!"x_{v} is accessed at different indices ({", ".intercalate (keys.map IndexExpr.show)}): an iteration may read what another writes"

private inductive Acc where
  | read (idx : Var) | write (idx : Var) | size | bad (why : String)

private def arrSet (f : Name) : Bool := Prim.op? f matches some (.arr _ .set!) | some (.arr _ .set) | some (.arr _ .uset)
private def arrGet (f : Name) : Bool :=
  match Prim.op? f with
  | some (.arr c .get!) | some (.arr c .get) => c != .arr
  | some (.arr _ .uget) => true
  | _ => false

private def accessOf (_p : Program) (e : Expr) (t : Var) : Acc :=
  let tgt (xs : List Var) := xs.head? == some t
  match e with
  | .op (.arr op _) as =>
    let xs := as.map (·.var)
    match op with
    | .size | .usize => if tgt xs then .size else .bad "array-escape"
    | .get! | .get | .uget | .getBor! | .getBor | .ugetBor => if tgt xs && xs.length ≥ 2 then .read xs[1]! else .bad "array-escape"
    | .set! | .set | .uset => if tgt xs && xs.length ≥ 3 then .write xs[1]! else .bad "array-escape"
    | _ => .bad "array-order"
  | .prim f as =>
    let xs := as.map (·.var)
    if ParCheck.sizePrim f then (if tgt xs then .size else .bad "array-escape")
    else if (Prim.native? f).isSome then .bad "array-order"
    else if arrGet f && tgt xs && xs.length ≥ 2 then .read xs[1]!
    else if arrSet f && tgt xs && xs.length ≥ 3 then .write xs[1]!
    else .bad "array-order"
  | .op (.excl (.write (.arr _ o))) as =>
    let xs := as.map (·.var)
    if (o matches .set! | .set | .uset) && tgt xs && xs.length ≥ 3 then .write xs[1]! else .bad "array-order"
  | .lit .. | .var .. | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. => .bad "array-escape"
  | .op .. => catchall% .bad "array-order"

private structure Res where
  fn : Name
  cand : Bool
  reason : String
  detail : Detail
  roles : List (Var × Role)
  ind : Option Var
  trips : Option Nat
  bodyNs : Nat
  nested : Bool

private def extCost : Option ExtFn → Nat
  | none => 2
  | some ex => match ex.kind with
    | .standard _ | .inline _ => 2
    | .const .. => 0
    | .static .. => 2
    | .lean .. | .hpl .. | .cffi .. => 30

private def weight (p : Program) (key : Ty.Lean) (e : Expr) : Nat :=
  match e with
  | .lit _ | .var _ | .mk _ | .field .. | .vmk .. | .vfield .. | .proj .. => 0
  | .arith .. | .natCmp .. | .wide .. => 1
  | .op (.arr op _) _ => (match op with | .size | .usize => 0 | .get! | .get | .uget | .getBor! | .getBor | .ugetBor | .set! | .set | .uset => 2 | _ => 6)
  | .conv cv _ => match cv.kind key with
    | .unbox | .natSmall | .natBox | .retag => 0
    | .box => if Report.boxAllocs cv.held then 15 else 0
    | .rebox | .reshape => 5
  | .reset .. | .reuse .. => 5
  | .ctor _ s u ss _ => if s != 0 || u != 0 || ss != 0 then 15 else 0
  | .pap .. => 20
  | .ap .. => 40
  | .prim f _ => extCost (p.ext? f)
  | .call .. => 0
  | .op (.clo o@(.call _)) _ => extCost (some o.ext)
  | .op _ _ => catchall% 2

private def loopWork (p : Program) (d : Decl) (j : Analysis.Jp) : Nat := Id.run do
  unless j.body.jumpsTo j.j do return 0
  let step := j.body.jumpVars.filter (·.1 == j.j)
  let init := j.k.jumpVars.filter (·.1 == j.j)
  let defs := defsOf d.body
  let reps := j.ps.zipIdx.findSome? fun ((x, _), i) => do
    let [(_, args)] := init | none
    let n ← litVal defs (← args[i]?)
    let steps ← step.mapM fun (_, xs) => do
      let some (.arith .sub a b) := defs.lookup (← xs[i]?) | none
      guard ((nrm defs [] x 4 a).aff)
      litVal defs b
    let k ← steps.head?
    guard (k > 0 && steps.all (· == k))
    return (n + k - 1) / k
  return reps.getD 8 * (j.body.letList.foldl (fun n (_, t, _, e) => n + weight p t.key e) 0)

private def cost (p : Program) (d : Decl) (depth : Nat) (iter : Bool) (c : Code) (schedule := false) : Option Nat :=
  let callCost (g : Name) : Option Nat :=
    match p.decl? g with
    | none => some 20
    | some gd =>
      if h : depth ≥ 3 then some 20 else
      if Report.isLoopDecl gd then
        let it := cost p gd (depth + 1) true gd.body schedule
        some ((it.getD 20) * 8 + 10)
      else some ((cost p gd (depth + 1) false gd.body schedule).getD 20 + 5)
  let A : Analysis (Analysis.T Id (Option Nat)) Unit (Option Nat) (Option Nat) := {
    node := fun _ _ fc => match fc with
      | .let x _ _ (.call g _) (.ret y, _) =>
        pure (if x == y.var && g == d.name then (if iter then some 2 else none) else callCost g)
      | .let _ t _ e (_, k) => do
        let w := match e with | .call g _ => (callCost g).getD 20 | _ => weight p t.key e
        return (← k ()).map (· + w)
      | .inc _ _ (_, k) | .dec _ (_, k) => return (← k ()).map (· + 3)
      | .cases _ alts dflt => do
        let rs ← (alts.map (·.2.2) ++ dflt.toList.map (·.2)).filterMapM (· ())
        return rs.foldl (fun m x => some (match m with | some y => min x y | none => x)) none |>.map (· + 1)
      | .ret _ | .unreachable | .jp .. | .jmp .. => pure (if iter then none else some 0)
    jump := fun _ _ _ e => pure (e, e.getD none)
    jp := Analysis.back fun j b => if schedule then b.map (· + loopWork p d j) else b }
  (A.run () c).run' {}
termination_by 3 - depth

def chunkQuarterNs : Nat := (breakEvenT4 / 4) * 4

def iterationQuarterNs (p : Program) (d : Decl) : Nat :=
  let body := (p.decls.find? (fun g => g.madeAs .fast == some d.name && d.body.callsTo g.name)).getD d
  let units := (cost p body 0 true body.body true).getD 2
  if units < minBodyNs then 1 else min chunkQuarterNs units

private def litOf (d : Decl) (v : Var) : Option Nat := litVal (defsOf d.body) v

private def trips? (p : Program) (d : Decl) (indIdx : Nat) (ind : Var) (invP : List Var) : Option Nat := Id.run do
  let defs := defsOf d.body
  let mut bound : Option (Var × Bool) := none
  for c in Nonblocking.order d.body do
    if let .cases x .. := c then
      match defs.lookup x.var with
      | some (.arith op a b) | some (.natCmp op a b _) =>
        if (op == .lt || op == .le) && (nrm defs invP ind 8 a).aff && (nrm defs invP ind 8 b).inv then bound := some (b.var, op == .le)
      | none | some (.lit ..) | some (.var ..) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.proj ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.mk ..) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => pure ()
  let some (b, le) := bound | return none
  let calls := p.decls.filter (·.name != d.name) |>.flatMap fun c => (Nonblocking.order c.body).filterMap fun
    | .let _ _ _ (.call g xs) _ => if g == d.name then some (c, xs.map (·.var)) else none
    | _ => none
  let bvals : List Nat := match litOf d b with
    | some n => [n]
    | none => match d.formals.findIdx? (·.x == b) with
      | some j => calls.filterMap fun (c, xs) => xs[j]?.bind (litOf c)
      | none => []
  let svals := calls.filterMap fun (c, xs) => xs[indIdx]?.bind (litOf c)
  match bvals, svals with
  | bv :: _, sv :: _ => if bvals.all (· == bv) && svals.all (· == sv) && bvals.length == max calls.length 1 && svals.length == calls.length then
        return some ((bv + (if le then 1 else 0)) - sv) else return none
  | _, _ => return none

private def analyse (p : Program) (d : Decl) : Res := Id.run do
  let defs := defsOf d.body
  let ts := tails d
  let body := ((cost p d 0 true d.body).getD 2)
  let nested := (Nonblocking.order d.body).any fun | .let _ _ _ (.call g _) _ => g != d.name && (p.decl? g).any Report.isLoopDecl | _ => false
  let mk (cand : Bool) (reason : String) (detail : Detail) (roles : List (Var × Role)) (ind : Option Var) (trips : Option Nat) : Res :=
    { fn := d.name, cand, reason, detail, roles, ind, trips, bodyNs := body, nested }
  if (Nonblocking.order d.body).any (fun | .let x _ _ (.call g _) k => g == d.name && !(match k with | .ret y => y.var == x | _ => false) | _ => false) then
    return mk false "recursion" (.text "a call of the function itself that is not a tail call") [] none none
  let jpOf := Code.joins d.body
  let invP := (d.params.zipIdx.filter fun ((q, _), i) => ts.all fun xs => xs[i]? == some q).map (·.1.1)
  let mut roles : List (Var × Role) := []
  let mut arrs : List (Var × Std.HashSet Var) := []
  for ((q, _), i) in d.params.zipIdx do
    let args := ts.filterMap (·[i]?)
    if invP.contains q then roles := roles ++ [(q, .inv)]
    else if args.all (incr? defs invP · q) then roles := roles ++ [(q, .ind)]
    else if let some op := redOp? defs args.head! q then
      let ok := args.all (redOp? defs · q == some op) && uses d q == (dedup args).length
      roles := roles ++ [(q, if ok then .red op else .carried)]
    else
      let flows : List (Var × Var) := (Nonblocking.order d.body).flatMap fun c => match c with
        | .let x _ _ e _ => match e with
          | .var y => [(y.var, x)]
          | .op (.arr op _) (t :: _) => if op matches .set! | .set | .uset then [(t.var, x)] else []
          | .prim f (t :: _) => if arrSet f then [(t.var, x)] else []
          | .op (.excl (.write (.arr _ op))) (t :: _) => if op matches .set! | .set | .uset then [(t.var, x)] else []
          | .lit .. | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. | .prim .. | .op .. => catchall% []
        | .jmp j as => ((jpOf.lookup j |>.getD []).zip as).map fun ((r, _), a) => (a.var, r)
        | .jp .. | .cases .. | .ret .. | .unreachable .. | .inc .. | .dec .. => []
      let dset := Graph.reach (flows.foldl (fun g (a, x) => g.insert a (g.getD a [] ++ [x])) {}) [q]
      if args.all dset.contains && !args.isEmpty then
        roles := roles ++ [(q, .arr)]
        arrs := arrs ++ [(q, dset)]
      else roles := roles ++ [(q, .carried)]
  let indIdx? := roles.findIdx? (·.2 == .ind)
  let ind := indIdx?.bind fun i => (roles[i]?).map (·.1)
  let trips := match indIdx?, ind with | some i, some v => trips? p d i v invP | _, _ => none
  let reject (reason : String) (detail : Detail) := mk false reason detail roles ind trips
  let rej (reason message : String) := reject reason (.text message)
  let region := ParCheck.checkEntry p d.name (capture := false)
  for id in [DiagId.parEffect, .parClosure, .parCall] do
    if let some e := region.find? (·.id == id) then return rej id.text e.msg
  let some iv := ind | return rej "no-index" "no parameter is incremented by a positive constant at every tail call"
  if let some (q, _) := roles.find? (·.2 == .carried) then
    return rej "carried" s!"x_{q} depends on the previous iteration and is no reduction or indexed array"
  if let some (q, r) := roles.find? (fun (_, r) => match r with | .red op => op.isFloatReduction | _ => false) then
    return reject "float-reduction" (.floatReduction q r)
  for (q, dset) in arrs do
    let mut keys : List IndexExpr := []
    for c in Nonblocking.order d.body do
      match c with
      | .let _ _ _ e _ =>
        let hit := (Expr.vars e).filter dset.contains
        if hit.isEmpty then continue
        if let .call g _ := e then if g == d.name then continue
        if let .var _ := e then continue
        let t := hit.head!
        let idxOk (idx : Var) : Option IndexExpr :=
          let n := nrm defs invP iv 8 idx
          if n.aff then some n.key else none
        match accessOf p e t with
        | .size => pure ()
        | .read idx | .write idx =>
          match idxOk idx with
          | some k => keys := keys ++ [k]
          | none => return rej "write-index" s!"x_{q} is accessed at an index that is not the loop index plus an invariant ({idx})"
        | .bad why => return rej why s!"x_{q} is used by an operation that depends on the order of iterations"
      | _ => pure ()
    if let k :: ks := keys then
      unless ks.all (· == k) do
        return reject "cross-index" (.crossIndex q keys.eraseDups)
  let exitSites := (Report.findingsOf (Report.Prog.of p) d).filter (·.loc == .exit) |>.map (·.site) 
  if let some e := region.find? (fun e => e.id == .parCount && !e.site.any exitSites.contains) then return rej "par.count" e.msg
  if body < minBodyNs then return rej "cheap-body" s!"about {body} ns per iteration: memory-bound, a parallel split never won below {minBodyNs} ns"
  if let some t := trips then
    if t * body < breakEvenT4 then return rej "cheap-total" s!"{t} iterations of about {body} ns is under the {breakEvenT4} ns break-even of 4 chunks"
  let shape := match (roles.any (·.2 == .arr), roles.any fun (_, r) => match r with | .red _ => true | _ => false) with
    | (true, true) => "map+reduce" | (true, false) => "map" | (false, true) => "reduce" | _ => "none"
  return mk true shape (.text "") roles ind trips

private def rolesText (rs : List (Var × Role)) : String := ",".intercalate (rs.map fun (x, r) => s!"x_{x}:{r.show}")

private def ceilDiv (a b : Nat) : Nat := (a + b - 1) / max b 1

def render (posOf : Name → String) (p : Program) (json : Bool) (shows : Decl → Bool := fun _ => true) : Array String := Id.run do
  let mut out := #[]
  for d in p.decls do
    unless Report.isLoopDecl d && !d.isSlow && shows d do continue
    let r := analyse p d
    let pos := posOf d.name
    let kind := if r.cand then "par.candidate" else "par.reject"
    let t4 := ceilDiv breakEvenT4 r.bodyNs
    let t16 := ceilDiv breakEvenT16 r.bodyNs
    let trips := r.trips.map toString |>.getD "?"
    let detail := r.detail.show
    out := out.push <|
      if json then (Json.mkObj ([("record", Json.str kind), ("pos", Json.str pos), ("fn", Json.str d.name.toString),
          (if r.cand then ("shape", Json.str r.reason) else ("reason", Json.str r.reason)),
          ("index", r.ind.map (fun v => Json.str s!"x_{v}") |>.getD Json.null),
          ("trips", r.trips.map (Json.num ·) |>.getD Json.null), ("body_ns", Json.num r.bodyNs), ("nested_loop", Json.bool r.nested),
          ("min_trips_t4", Json.num t4), ("min_trips_t16", Json.num t16),
          ("params", Json.mkObj (r.roles.map fun (x, ro) => (s!"x_{x}", Json.str ro.show)))] ++
          (if r.cand then [] else [("detail", Json.str detail)]))).compress
      else s!"{pos} {kind} {d.name} {if r.cand then "shape=" else "reason="}{r.reason} index={r.ind.map (s!"x_{·}") |>.getD "-"} trips={trips} body_ns={r.bodyNs} nested_loop={r.nested} min_trips_t4={t4} min_trips_t16={t16} params={rolesText r.roles}{if r.cand then "" else s!" detail={detail.replace "\n" " "}"}"
  return out

end Hpl.ParCand
