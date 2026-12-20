module

import Gear.Fix
public import Hpl.Pass.PassM
import Hpl.Front.Fresh
import Hpl.Front.TyIntern
import Hpl.Pass.Alias
import Hpl.Pass.Fields
import Hpl.Pass.LiveParams
import Hpl.Spec.Fuse
import Hpl.Front.IRUtil
import Hpl.Pass.Place
import Std.Data.HashMap.AdditionalOperations
open Gear

public section

namespace Hpl.Tuple

open Std (HashMap HashSet)
open Hpl.Version
open Hpl.Fields

private def tupleName (d : Decl) : Lean.Name :=
  if (d.madeAs .tuple).isSome then d.name else Made.tuple.name d.name

def nestAdt (adts : HashMap Ty.Key AdtInfo) : Ty → Bool
  | t@(.adt n) => n.prod && (fieldsOf (norm adts t)).isSome
  | _ => false

structure Sel where
  fn : HashSet (Lean.Name × Nat)
  jp : HashSet (Lean.Name × JoinId × Nat)

def hint (adts : HashMap Ty.Key AdtInfo) (ws : HashMap Var Ty) (x : Var) : Option Ty := (ws[x]?.map (norm adts)).filter (fieldsOf · |>.isSome)

def isT (ws : HashMap Var Ty) (x : Var) : Bool := ws[x]?.any (·.tupOnly)

private def indices (p : Program) : List (Decl × Fields.Index) :=
  p.decls.map fun d => (d, Fields.Index.of d.body .zero (params := some d.params))

private abbrev Frontier := HashMap (Lean.Name × Var) (List Ty)

private def select (p : Program) (info : List (Decl × Fields.Index)) (only : Option Frontier := none) : Sel := Id.run do
  let onlyT := only.isSome
  let adts : HashMap Ty.Key AdtInfo := p.adtMap
  let hint := hint adts
  let cand (d : Decl) (ws : HashMap Var Ty) (x : Var) :=
    (hint ws x).any fun t => only.all fun paths => (paths[(d.name, x)]?).any (!·.contains t)
  let mut s : Sel := { fn := {}, jp := {} }
  for (d, ix) in info do
    let ws := ix.hints
    if ix.callsRev.any (·.1 == d.name) then
      for ((x, _), i) in d.params.zipIdx do
        if cand d ws x then s := { s with fn := s.fn.insert (d.name, i) }
    for (j, i, x, _) in ix.jps do
      if cand d ws x then s := { s with jp := s.jp.insert (d.name, j, i) }
  repeat
    let mut fn' : HashSet (Lean.Name × Nat) := {}
    let mut jp' : HashSet (Lean.Name × JoinId × Nat) := {}
    for (d, ix) in info do
      let ws := ix.hints
      let up g i := s.fn.contains (g, i)
      let jpOk j i := s.jp.contains (d.name, j, i)
      let fits (retOk : Bool) (x : Var) (t : Ty) := !ix.cased.contains x && (ix.uses.getD x []).all (Use.ok (isT ws x || onlyT) up jpOk retOk (idxOf t · |>.isSome))
      for ((x, _), i) in d.params.zipIdx do
        if s.fn.contains (d.name, i) then
          if let some t := hint ws x then
            if fits true x t then fn' := fn'.insert (d.name, i)
      for (j, i, x, _) in ix.jps do
        if s.jp.contains (d.name, j, i) then
          if let some t := hint ws x then
            if fits false x t then jp' := jp'.insert (d.name, j, i)
    if fn'.size == s.fn.size && jp'.size == s.jp.size then break
    s := { fn := fn', jp := jp' }
  return s

private def callsUnpacked (s : Sel) (ix : Fields.Index) : Bool :=
  ix.callsRev.any fun (g, xs) => xs.zipIdx.any fun (_, i) => s.fn.contains (g, i)

def fieldVars (c : Code) : List (Var × Nat × Var) := c.collect fun
  | .let y _ _ (.proj (.obj i) x) _ => [(x.var, i, y)]
  | .let x _ _ (.ctor 0 _ 0 0 fs) _ => fs.filterMap (fun | (.obj i, y) => some (x, i, y.var) | _ => none)
  | _ => catchall% []

def structName : Ty → Option Ty.Key
  | .struct n .. => some n
  | _ => none

private def canonicalAliases (adts : HashMap Ty.Key AdtInfo) (d : Decl) : Decl :=
  let pinned := Thunk.mk fun _ => HashSet.ofList (d.uniq ++ d.frees ++ d.resets)
  d.collapseAliases fun x t _ src =>
    !pinned.get.contains x &&
    src.hint.any (fun h => (fieldsOf (norm adts h)).isSome && t.hint.all (· == h)) &&
    (t.annotate src.annotation).semantic.beq src.semantic

def papsOf (c : Code) : List Lean.Name := c.collect fun
  | .let _ _ _ (.pap g ..) _ => [g]
  | _ => []

def aliasesOf (c : Code) : List (Var × Var) := c.collect fun
  | .let x _ _ (.var y) _ => [(x, y.var)]
  | _ => []

def flowHints (p : Program) : Program × Array String × HashSet (Lean.Name × Var) := Id.run do
  let adts : HashMap Ty.Key AdtInfo := p.adtMap
  let decls : HashMap Lean.Name Decl := p.declMap
  let paps : HashSet Lean.Name := p.decls.foldl (fun s d => (papsOf d.body).foldl (·.insert ·) s) {}
  let mut posVar : HashMap (Lean.Name × Option JoinId × Nat) Var := {}
  let wsOf : HashMap Lean.Name (HashMap Var Ty) := p.decls.foldl (fun m d => m.insert d.name d.hints) {}
  for d in p.decls do
    let ws := wsOf.getD d.name {}
    if d.internal && !paps.contains d.name then
      for ((x, t), i) in d.params.zipIdx do
        if t.lay == .obj && ws[x]?.isNone then posVar := posVar.insert (d.name, none, i) x
    for (j, i, x, t) in jpParams d.body do
      if t.lay == .obj && ws[x]?.isNone then posVar := posVar.insert (d.name, some j, i) x
  if posVar.isEmpty then return (p, #[], {})
  let posOf : HashMap (Lean.Name × Var) (Lean.Name × Option JoinId × Nat) := posVar.fold (fun m k x => m.insert (k.1, x) k) {}
  let mut srcs : HashMap (Lean.Name × Option JoinId × Nat) (List (Lean.Name × Var)) := {}
  let mut bad : HashSet Lean.Name := {}
  for d in p.decls do
    for (g, xs) in d.body.callVars do
      if (decls[g]?).any (·.params.length != xs.length) then bad := bad.insert g
      for (y, i) in xs.zipIdx do
        if posVar.contains (g, none, i) then srcs := srcs.insert (g, none, i) ((d.name, y) :: srcs.getD (g, none, i) [])
    for (j, xs) in d.body.jumpVars do
      for (y, i) in xs.zipIdx do
        if posVar.contains (d.name, some j, i) then srcs := srcs.insert (d.name, some j, i) ((d.name, y) :: srcs.getD (d.name, some j, i) [])
  let als : HashMap Lean.Name (HashMap Var Var) := p.decls.foldl (init := {}) fun m d =>
    m.insert d.name ((aliasesOf d.body).foldl (fun a (x, y) => a.insert x y) {})
  let rec root (a : HashMap Var Var) (y : Var) : Nat → Var
    | 0 => y
    | n + 1 => match a[y]? with | some z => root a z n | none => y
  let own (f : Lean.Name) (y : Var) : Option Ty := (wsOf[f]?).bind fun ws => if (hint adts ws y).isSome then ws[y]? else none
  let ty (asg : HashMap (Lean.Name × Option JoinId × Nat) Ty) (f : Lean.Name) (y : Var) : Option Ty :=
    let a := als.getD f {}
    let r := root a y (a.size + 1)
    own f r <|> (posOf[(f, r)]?).bind (asg[·]?)
  let mut asg : HashMap (Lean.Name × Option JoinId × Nat) Ty := {}
  for (k, _) in posVar.toList do
    if k.2.1.isNone && bad.contains k.1 then continue
    if let some t := (srcs.getD k []).findSome? fun (f, y) => ty {} f y then asg := asg.insert k t
  let prune (a : HashMap (Lean.Name × Option JoinId × Nat) Ty) : HashMap (Lean.Name × Option JoinId × Nat) Ty :=
    (a.toList.filter fun (k, t) => !(srcs.getD k []).all fun (f, y) => ty a f y == some t).foldl (fun a (k, _) => a.erase k) a
  asg := Fix.shrink (·.size) prune asg
  if asg.isEmpty then return (p, #[], {})
  let mut log := #[]
  for (k, t) in asg.toList do
    log := log.push s!"tuple\t{k.1}\thint\tx_{posVar.getD k 0}\t{t.show}"
  let decls := p.decls.map fun d =>
    let hs := asg.toList.filterMap fun (k, t) => if k.1 == d.name then (posVar[k]?).map (·, t) else none
    d.inferWants hs
  let added := asg.toList.foldl (fun s (k, _) => match posVar[k]? with | some x => s.insert (k.1, x) | none => s) {}
  return (p.withDecls decls, log.qsort (· < ·), added)

private def round (p : Program) (info : List (Decl × Fields.Index)) (s : Sel) (frontier : Frontier := {}) :
    Except String (Program × Array String × Frontier) := do
  let mut log := #[s!"tuple\tselect\tfn={s.fn.size}\tjp={s.jp.size}"]
  if s.fn.isEmpty && s.jp.isEmpty then return (p, log, {})
  let adts : HashMap Ty.Key AdtInfo := p.adtMap
  let sn (ws : HashMap Var Ty) (x : Var) : Option Ty.Key := (ws[x]?.map (norm adts)).bind structName
  let G := Place.Types.ofProgram p
  let nestedOf (d : Decl) (ws : HashMap Var Ty) : HashMap (Ty.Key × Nat) Ty :=
    (fieldVars d.body).foldl (init := {}) fun m (x, i, y) =>
      match sn ws x, ws[y]? with
      | some n, some t => if t.tupOnly then m.insert (n, i) t else m
      | _, _ => m
  let info := info.map fun (d, ix) =>
    (d, ix, Thunk.mk fun _ => ix.hints.map fun _ t => norm adts t, Thunk.mk fun _ => nestedOf d ix.hints)
  let wants (ix : Fields.Index) (tys : HashMap Var Ty) (nested : Thunk (HashMap (Ty.Key × Nat) Ty)) (x : Var) (t : Place.TL) : Except String (List Want) :=
    let ty := tys.getD x .obj
    let field (i : Nat) := (structName ty).bind fun n => nested.get[(n, i)]?
    wantsOf p.datas (ix.reads x) t.key ty (G.partTy t (Place.structCtor ty)) field (nestAdt adts)
  let calls : HashMap Lean.Name (Lean.Name × List (Nat × List Want)) ← info.foldlM (init := {}) fun m (d, ix, tys, nested) => do
    let pos ← d.params.zipIdx.filterMapM fun ((x, t), i) => do
      unless s.fn.contains (d.name, i) do return none
      return match ← wants ix tys.get nested x t with | [] => none | ws => some (i, ws)
    return if pos.isEmpty then m else m.insert d.name (tupleName d, pos)
  let mut out := #[]
  let mut next : Frontier := {}
  for (d, ix, tys, nested) in info do
    let pos := ((calls[d.name]?).map (·.2)).getD []
    let jpPos : HashMap JoinId (List Nat) := ix.jps.foldl (init := {}) fun m (j, i, _, _) =>
      if s.jp.contains (d.name, j, i) then m.insert j (i :: m.getD j []) else m
    if pos.isEmpty && jpPos.isEmpty && !callsUnpacked s ix then
      out := out.push d; continue
    let tys := tys.get
    let jps : HashMap JoinId (List (Nat × List Want)) ← ix.jps.foldlM (init := {}) fun m (j, i, x, t) => do
      if !(jpPos.getD j []).contains i || !tys.contains x then return m
      return match ← wants ix tys nested x t with
      | [] => m
      | ws => m.insert j ((i, ws) :: m.getD j [])
    let c : Fields.Ctx := { calls, jps, tys }
    let ((body, u?), st) := (do
      if pos.isEmpty then return (← Fields.rw c {} d.body, none)
      let (ps, fields) ← splitFormals d.formals pos
      let ub ← Fields.rw c { fields } d.body
      let w ← wrapper c d
      return (w, some (ps, ub)) : N (Code × Option (List Decl.Param × Code))).run { next := Decl.firstVar d }
    if st.failed then throw s!"leaner: tuple: failed to rebuild split fields in `{d.name}`"
    let owner := if pos.isEmpty then d.name else tupleName d
    for (x, v) in st.nested do
      if let some t := tys[x]? then
        next := next.insert (owner, v) (t :: frontier.getD (d.name, x) [])
    let copy := (d.madeAs .tuple).isSome
    if u?.isNone || !copy then out := out.push (Decl.putWants { d with body } st.utys)
    if let some (formals, ub) := u? then
      let made := if copy then d.made else (d.name, Made.tuple) :: d.made
      let u : Decl := Decl.putWants { name := owner, made, formals, ret := d.ret,
                                      body := ub, internal := d.internal, shapes := d.shapes } st.utys
      out := out.push u
      let xs := ",".intercalate (pos.map fun (i, _) => s!"x_{d.formals[i]!.x}")
      log := log.push s!"tuple\t{d.name}\tunpacked\t{xs}\tinto {owner}"
    for (j, ps) in jpPos.toList do
      log := log.push s!"tuple\t{d.name}\tjp {j}\tunpacked\tparams {ps}"
  return (p.withDecls out.toList, log, next)

def program (p : Program) : Except String (Program × Array String) := do
  let (p, hlog, added) := flowHints p
  let p := p.mapDecls (canonicalAliases p.adtMap)
  let info := indices p
  let (p, log, frontier) ← round p info (select p info)
  let mut p := p
  let mut log := hlog ++ log
  let mut frontier := frontier
  while !frontier.isEmpty do
    let info := indices p
    let sel := select p info (some frontier)
    if sel.fn.isEmpty && sel.jp.isEmpty then break
    let (p', l, next) ← round p info sel frontier
    p := p'
    log := log ++ l
    frontier := next
  if !added.isEmpty then p := (p.mapDecls fun d =>
    let base := (d.madeAs .tuple).getD d.name
    let gone (x : Var) := added.contains (base, x)
    d.keepWants fun x _ => !gone x)
  let tp := Fuse.totalPrims p.exts (fun _ => false)
  let dead (_ : Var) (e : Expr) := match e with
    | .prim f _ => tp.contains f
    | _ => catchall% Fuse.totalExpr tp e
  let q ← p.mapDeclsM fun d => do
    if !d.body.any (fun c => c matches .jp _ (_ :: _) ..) then return d
    let some d := LiveParams.prune? dead d | throw s!"leaner: tuple: invalid join scope or arity in `{d.name}`"
    return d
  return (q, log)

end Hpl.Tuple

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def tuplePass : Pass Unit Unit {} {} where
  name := "tuple-pass"
  label := "tuple"
  enabled c := !c.flags.off .tuple
  run _ _ p := return (.out (← logged (← checkedAround p Tuple.program)), ())

def tupleHints : Pass Unit Unit {} {} where
  name := "tuple-hints"
  run _ _ p := return (.out (p.mapDecls fun d => { d.mapTL (fun _ t => t.keepHint (!·.tupOnly)) with ret := d.ret.keepHint (!·.tupOnly) }), ())

end Hpl.Pipeline.Passes
