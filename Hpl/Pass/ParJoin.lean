module

public import Hpl.Pass.PassM
public import Hpl.Pass.UniqueTypes
import Leaner.Annot.Ext
import Hpl.Pass.Facts
import Hpl.Front.IRUtil
import Hpl.Front.WalkP
import Hpl.Front.Par

public section

namespace Hpl.ParJoin

open Lean Std

private def pure? : Expr → Bool
  | .lit _ | .var _ | .proj .. | .ctor .. | .mk _ | .field .. | .vmk .. | .vfield .. | .arith .. | .natCmp .. | .wide .. => true
  | .conv c _ => (c.mode matches .copy)
  | .prim _ [] => true
  | .call .. | .pap .. | .ap .. | .op .. | .reset .. | .reuse .. | .prim .. => false

private def projRets (i : Nat) (k : Ty.Lean) (c : Code) : StateM Var Code :=
  Code.rewriteM (Code.Hooks.toRewrite { ret := fun _ x => do let z ← get; set (z + 1); return .let z (.stated k .obj) false (.proj (.obj i) x) (.ret (.of z)) }) () c

private def fold (ds : HashMap Var Expr) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ z t ct e _ k => match e with
    | .proj s x =>
      let (e, ct) : Expr × Bool := match ds[x.var]? with
        | some (.ctor _ _ _ _ fs) => match fs.find? (·.1 == s) with | some (_, y) => (.var y, false) | none => (e, ct)
        | _ => (e, ct)
      .let z t ct e k
    | _ => .let z t ct e k }) () c

private def sameLeaf : Code → Code → Bool
  | .jmp j xs, .jmp j' ys => j == j' && xs.map (·.var) == ys.map (·.var)
  | .ret x, .ret y => x.var == y.var
  | .let .., _ | .jp .., _ | .jmp .., _ | .cases .., _ | .ret .., _ | .unreachable .., _ | .inc .., _ | .dec .., _ => false

private def slice (live : HashMap JoinId (List Bool) := {}) (c : Code) : Code × HashSet Var × HashSet JoinId :=
  Code.walk (ρ := HashMap JoinId (List Bool)) (fun live _ fc => match fc with
  | .let x t ct e k =>
    let (k', u, js) := k live
    if !u.contains x then (k', u, js) else (.let x t ct e k', (Expr.vars e).foldl (·.insert ·) u, js)
  | .jp j ps jc b k =>
    let (b', ub, jb) := b live
    let keep := ps.map fun pa => ub.contains pa.1
    let (k', u, js) := k (live.insert j keep)
    if !js.contains j then (k', u, js) else
    let ub := ps.foldl (fun s pa => s.erase pa.1) ub
    (.jp j ((ps.zip keep).filterMap fun pa => if pa.2 then some pa.1 else none) jc b' k', ub.fold (·.insert ·) u, jb.fold (·.insert ·) js)
  | .jmp j ys =>
    let ys := match live[j]? with
      | some keep => (ys.zip keep).filterMap fun pa => if pa.2 then some pa.1 else none
      | none => ys
    (.jmp j ys, ys.foldl (·.insert ·.var) {}, ({} : HashSet JoinId).insert j)
  | .cases x alts d =>
    let rs := alts.map fun pa => (pa.1, pa.2 live)
    let rd := d.map (· live)
    let leaves := rs.map (·.2.1) ++ (rd.map (·.1)).toList
    match rs, rd with
    | [(_, (a', u, js))], none => if u.contains x.var then (.cases x [(rs.head!.1, a')] none, u, js) else (a', u, js)
    | (_, (a', u, js)) :: _, _ => if leaves.all (sameLeaf a') then (a', u, js) else
      let u := rs.foldl (fun s (_, (_, u, _)) => u.fold (·.insert ·) s) ((rd.map (·.2.1)).getD {})
      let js := rs.foldl (fun s (_, (_, _, j)) => j.fold (·.insert ·) s) ((rd.map (·.2.2)).getD {})
      (.cases x (rs.map fun (t, (a, _, _)) => (t, a)) (rd.map (·.1)), u.insert x.var, js)
    | _, _ =>
      let u := rs.foldl (fun s (_, (_, u, _)) => u.fold (·.insert ·) s) ((rd.map (·.2.1)).getD {})
      let js := rs.foldl (fun s (_, (_, _, j)) => j.fold (·.insert ·) s) ((rd.map (·.2.2)).getD {})
      (.cases x (rs.map fun (t, (a, _, _)) => (t, a)) (rd.map (·.1)), u.insert x.var, js)
  | .ret x => (.ret x, ({} : HashSet Var).insert x.var, {})
  | .unreachable => (.unreachable, {}, {})
  | .inc x n k => let (k', u, js) := k live; (.inc x n k', u.insert x, js)
  | .dec x k => let (k', u, js) := k live; (.dec x k', u.insert x, js)) live c

private def merges (ok : List JoinId) (c : Code) : Bool := Code.walk (ρ := List JoinId) (fun ok _ fc => match fc with
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k ok
  | .jp j _ _ b k => b ok && k (j :: ok)
  | .jmp j _ => ok.contains j
  | .cases _ alts d => alts.all (·.2 ok) && d.all (· ok)
  | .unreachable => true
  | .ret .. => false) ok c

private def exposeLets (c : Code) : Code :=
  Code.walk (ρ := Code → Code) (fun wrap _ fc => match fc with
    | .let x t ct e k => .let x t ct e (k wrap)
    | .jp j ps jc b k => k (fun tail => wrap (.jp j ps jc (b id) tail))
    | _ => catchall% wrap (fc.map (· id)).embed) id c

private def spine (c : Code) : List Var × List (JoinId × List (Var × Place.TL) × List Var) :=
  Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let x _ _ _ (_, k) => let (ls, ds) := k (); (x :: ls, ds)
  | .cases _ [(_, (_, a))] none => a ()
  | .inc _ _ (_, k) | .dec _ (_, k) => k ()
  | .jp j ps _ (_, b) (k0, _) =>
    if merges [j] k0 then let (ls, ds) := b (); (ls, (j, ps, (Check.lets k0).map (·.1)) :: ds) else ([], [])
  | .jmp .. | .ret .. | .unreachable .. | .cases .. => ([], [])) () c

private def withTail (tail : Code) (c : Code) : Code := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let x t ct e (_, k) => .let x t ct e (k ())
  | .cases x [(t, (_, a))] none => .cases x [(t, a ())] none
  | .inc x n (_, k) => .inc x n (k ())
  | .dec x (_, k) => .dec x (k ())
  | .jp j ps jc (_, b) (k0, _) => if merges [j] k0 then .jp j ps jc (b ()) k0 else tail
  | .jmp .. | .ret .. | .unreachable .. | .cases .. => tail) () c

private def cut (js : List JoinId) (c : Code) : Code := Code.walk (ρ := Unit) (fun _ c fc => match fc with
  | .let x t ct e k => .let x t ct e (k ())
  | .jp j ps jc b k => if js.contains j then b () else .jp j ps jc (b ()) (k ())
  | .cases x alts d => .cases x (alts.map fun pa => (pa.1, pa.2 ())) (d.map (· ()))
  | .inc x n k => .inc x n (k ())
  | .dec x k => .dec x (k ())
  | .jmp .. | .ret .. | .unreachable .. => c) () c

private def jpParams (j : JoinId) (c : Code) : Option (List (Var × Place.TL)) := c.find? fun
  | .jp j' ps _ _ _ => if j == j' then some ps else none
  | _ => none

private def reader (x : Var) (c : Code) : Option Var := c.find? fun
  | .let y _ _ e _ => if (Expr.vars e).contains x then some y else none
  | .jmp _ ys => if ys.any (·.var == x) then some x else none
  | .cases y _ _ => if y.var == x then some x else none
  | .ret y => if y.var == x then some x else none
  | _ => catchall% none

private def retVar (c : Code) : Option Var := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .ret x => some x.var
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k ()
  | .jp _ _ _ b k => k () <|> b ()
  | .cases _ alts d => alts.findSome? (·.2 ()) <|> d.bind (· ())
  | .jmp .. | .unreachable .. => none) () c

private def diag (s : Name) (id : DiagId) (msg hint : String) : Diag :=
  { id, fn := s, site := some s!"{s}#0", msg, hint := some hint,
    other := some (s!"{s}@0", s!"{s} is the specialisation of LeanerPar.join at a call site"),
    fix := .remove s.toString none "LeanerPar.join" }

private def splitOne (d : Decl) (deep : List Var) : Except (List Diag) (Decl × Decl × Decl × String) := do
  let n := d.formals.length
  if n < 2 then throw [diag d.name .parJoinMixed "the join has fewer than two parameters (internal: no own values)" "report this"]
  let (a, _) := d.params[n - 2]!
  let (b, _) := d.params[n - 1]!
  let caps := d.params.take (n - 2)
  let bad := deep.filterMap fun x => if x == a then some ("a", x) else if x == b then some ("b", x) else none
  unless bad.isEmpty do
    throw (bad.map fun (w, x) => diag d.name .parJoinDeep s!"x_{x}, the join's `{w}`, is of a type that reaches a value the fork cannot make exclusive (a closure, thunk, task, reference or opaque value): the job's count operations on it could touch a cell another value holds"
      "give the job a value of numbers, strings, arrays and inductive types only")
  let d := { d with body := exposeLets d.body }
  let top := d.firstVar
  let ds := Version.lets {} d.body
  let some (_, [leftKey, rightKey]) := d.ret.key.spine?.filter (fun _ => d.ret.key.prod)
    | throw [diag d.name .parJoinMixed s!"missing product result type for `{d.ret.key.render}`" "report this"]
  let (b0, top) := (projRets 0 leftKey d.body).run top
  let ds0 := Version.lets ds b0
  let (c0, u0, _) := slice {} (fold ds0 b0)
  let (b1', top) := (projRets 1 rightKey d.body).run top
  let ds1 := Version.lets ds b1'
  let (c1, u1, _) := slice {} (fold ds1 b1')
  let mut errs : List Diag := []
  for (c, u, other, i) in [(c0, u0, b, 0), (c1, u1, a, 1)] do
    if u.contains other then
      let y := (reader other c).getD other
      errs := errs ++ [diag d.name .parJoinMixed s!"x_{y}, which component {i} of the join needs, reads x_{other}, the other job's own value: the two jobs would share it"
        "compute what both components need from the captured values only, or pass it as part of each job's own value"]
  unless errs.isEmpty do throw errs
  let l0 := Check.lets c0
  let l1 := Check.lets c1
  let shared := l0.filter fun (x, _, _) => l1.any (·.1 == x)
  let (spl, diamonds) := spine d.body
  let both (j : JoinId) : Bool := match jpParams j c0, jpParams j c1 with
    | some p0, some p1 => p0.any fun (q, _) => p1.any (·.1 == q)
    | _, _ => false
  let cuts := diamonds.filter fun (j, _, _) => both j
  let inCut := cuts.flatMap (·.2.2)
  let mut hoist : List (Var × Place.TL) := cuts.flatMap (·.2.1)
  for (x, t, e) in shared do
    if pure? e || inCut.contains x then continue
    if spl.contains x then hoist := hoist ++ [(x, t)]
    else errs := errs ++ [diag d.name .parJoinMixed s!"x_{x}, which both components of the join need, is computed under a branch: each job would compute it, and a panic in it would print twice"
      "compute it before the branch, or outside the join"]
  unless errs.isEmpty do throw errs
  let hs := hoist.map (·.1)
  let js := cuts.map (·.1)
  let capVars := caps.map (·.1)
  let jobCode (c : Code) : Code × List (Var × Place.TL) :=
    let (c', u, _) := slice {} (Code.dropLets (fun x _ => hs.contains x) (cut js c))
    (c', caps.filter (u.contains ·.1))
  let (c0, caps0) := jobCode c0
  let (c1, caps1) := jobCode c1
  let lent := capVars ++ hs
  let job (i : Nat) (key : Ty.Lean) (cs : List (Var × Place.TL)) (own : Var × Place.TL) (body : Code) : Decl :=
    let formals := (cs ++ [own]).map fun (x, tl) =>
      let p := (d.formals.find? (·.x == x)).getD { x, tl }
      { p with tl, borrowed := tl.lay.isObj && lent.contains x }
    let hint := match d.ret.want with
      | some (.struct _ { fields := fs, .. }) =>
        (fs[i]?.map fun (_, t) => d.ret.annotation.map fun _ => t).getD .absent
      | _ => .absent
    { d with name := Par.jobTags[i]!.name d.name, formals, body, ret := (Place.TL.stated key .obj).annotate hint,
             made := (d.name, Par.jobTags[i]!) :: d.made }
  let j0 := job 0 leftKey (caps0 ++ hoist) d.params[n - 2]! c0
  let j1 := job 1 rightKey (caps1 ++ hoist) d.params[n - 1]! c1
  let r0 := top
  let r1 := top + 1
  let pr := top + 2
  let tail := Code.let r0 (j0.ret.produced j0.ret.lay) false (.call j0.name (j0.params.map (Operand.of ·.1)))
    (.let r1 (j1.ret.produced j1.ret.lay) false (.call j1.name (j1.params.map (Operand.of ·.1)))
      (.let pr { key := d.ret.key, ty := d.ret.ty, lay := .obj } false (.ctor 0 2 0 0 [(.obj 0, .of r0), (.obj 1, .of r1)]) (.ret (.of pr))))
  let sb := (slice {} (withTail tail d.body)).1
  let rv? := retVar d.body
  let fs : List (Slot × Operand) := match rv?.bind (ds[·]?) with | some (.ctor _ _ _ _ fs) => fs | _ => []
  let hintsOf (tab : List (Var × Place.Hint)) : List (Var × Place.Hint) :=
    (rv?.bind (tab.lookup ·)).toList.map (pr, ·) ++
      [(r0, Slot.Of.obj 0), (r1, Slot.Of.obj 1)].filterMap fun (r, s) => ((fs.lookup s).bind (tab.lookup ·.var)).map (r, ·)
  return (Decl.addAnnotations { d with body := sb } (hintsOf d.annotations.toList), j0, j1,
    s!"hoisted={hoist.length - (cuts.flatMap (·.2.1)).length}\tmerged={cuts.length}")

structure Out where
  diags : List Diag := []
  demands : List (Name × List Nat) := []
  jobs : List (Name × Made) := []
  ends : List (Name × List Nat) := []
  asked : Array Name := #[]
  deriving Inhabited

def program (joins : HashMap Name (Option (List (Bool × Bool)))) (p : Program) : Except String (Program × Array String × Out) := do
  let mut decls : List Decl := []
  let mut errs : List Diag := []
  let mut log : Array String := #[]
  let mut demands : List (Name × List Nat) := []
  let mut asked : Array Name := #[]
  for d in p.decls do
    unless Par.kind? d == some .join && (Par.job? d).isNone do
      decls := decls ++ [d]
      continue
    let base := d.origin
    let n := d.formals.length
    let own := (d.params.drop (n - 2)).map (·.1)
    asked := asked.push base
    let some facts := joins[base]? | throw s!"leaner: internal: ParJoin's question about `{base}` was not gathered before the passes (Hpl/Pass/ParJoin.lean)"
    let (deep, bad) : List Var × List Var := match (facts : Option (List (Bool × Bool))) with
      | some fs =>
        if fs.length < 2 || n < 2 then (own, own) else
        let ds : List (Var × Bool) := (fs.zip own).filterMap fun ((fl, w), x) => if fl then none else some (x, w)
        (ds.map (·.1), ds.filterMap fun (x, w) => if w then none else some x)
      | none => (own, own)
    match splitOne d bad with
    | .ok (s, j0, j1, st) =>
      decls := decls ++ [s, j0, j1]
      let pos := (own.zipIdx.filter fun (x, _) => deep.contains x).map fun (_, i) => n - 2 + i
      unless pos.isEmpty do demands := demands ++ [(d.name, pos)]
      let dw := String.join (pos.map fun i => if i + 1 == n then "b" else "a")
      log := log.push s!"join\t{d.name}\tsplit\t{j0.name}\t{j1.name}\t{st}\tdeep={if dw.isEmpty then "-" else dw}"
    | .error es =>
      decls := decls ++ [d]
      errs := errs ++ es
      log := log.push s!"join\t{d.name}\trefused\t{es.length} error(s)"
  let p0 : Program := p.withDecls decls
  let deepJobs : List (Name × Made) := demands.flatMap fun (s, pos) => match p0.decl? s with
    | some d => pos.filterMap fun i => Par.jobTags[i + 2 - d.formals.length]?.map (s, ·)
    | none => []
  let deepEnds : List (Name × List Nat) := demands.filterMap fun (s, pos) =>
    (p0.decl? s).map fun d => (s, pos.map (d.formals.length - 1 - ·))
  return (p0, log, { diags := errs, demands, jobs := deepJobs, ends := deepEnds, asked })

end Hpl.ParJoin

namespace Hpl.Pipeline.Passes
open Lean Hpl Leaner Hpl.Driver Hpl.Pipeline LogM

def join : Pass Unit ParJoin.Out {} {} where
  name := "join"
  Params := Std.HashMap Name (Option (List (Bool × Bool)))
  params c _ := c.joins
  enabled c := !c.flags.off .par
  finish := .snapS
  run joins _ p := do
    let (q, log, out) ← ofExcept (ParJoin.program joins p)
    tell log
    return (.out q, out)

end Hpl.Pipeline.Passes
