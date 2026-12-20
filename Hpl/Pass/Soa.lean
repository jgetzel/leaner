module

import Hpl.Front.Analysis
import Hpl.Front.CodeKit
public import Hpl.Pass.OwnFrag
public import Hpl.Pass.RcCheck
public import Hpl.Front.AbiLayout
public import Hpl.Pass.PassM
import Hpl.Pass.Unbox.Analysis
import Hpl.Pass.VersionBase
import Hpl.Front.IRUtil
import Hpl.Front.Import.Layout

public section

namespace Hpl.Soa

open Std (HashMap HashSet)

inductive Mode where
  | off | auto | all
  deriving BEq, Inhabited

private def leaves : Ty → List (String × Ty × Nat)
  | .struct _ { fields := fs, .. } => fs.zipIdx.flatMap fun q =>
      match q.1.2 with
      | .struct .. => (leaves q.1.2).map fun (p, lt, _) => (s!".f{q.2}{p}", lt, q.2)
      | t => [(s!".f{q.2}", t, q.2)]
  | _ => []

def planes (wordBytes : Nat) (t : Ty) : List (String × Ty × Nat × Nat) :=
  let ls := (leaves t).toArray.insertionSort (fun a b => a.2.1.bytesOn wordBytes > b.2.1.bytesOn wordBytes) |>.toList
  (ls.foldl (fun (acc, off) (p, lt, f) => (acc ++ [(p, lt, f, off)], off + lt.bytesOn wordBytes)) ([], 0)).1

def defs (c : Code) (m : HashMap Var Expr := {}) : HashMap Var Expr := c.defs m

def readAt : Expr → Option (Ty × Var × Var)
  | .op (.arr .get! e) [_, a, i] | .op (.arr .getBor! e) [_, a, i] => some (e, a, i)
  | .op (.arr .get e) [a, i] | .op (.arr .uget e) [a, i] | .op (.arr .getBor e) [a, i] | .op (.arr .ugetBor e) [a, i] => some (e, a, i)
  | _ => none

def writeAt : Expr → Option (Ty × Var × Var × Var)
  | .op (.arr .set! e) [a, i, v] | .op (.arr .set e) [a, i, v] | .op (.arr .uset e) [a, i, v] => some (e, a, i, v)
  | _ => none


mutual
def unchanged (ds : HashMap Var Expr) (e : Ty) (a i v : Var) (fuel : Nat := 8) (jas : HashMap Var (List Var) := {}) : List Nat :=
  match fuel, ds[v]? with
  | f + 1, some (.mk fs) => fs.zipIdx.filterMap fun (z, k) =>
      match ds[z.var]? with
      | some (.field k' w) => match ds[w.var]?.bind readAt with
        | some (e', a0, i0) => if k' == k && e' == e && i0 == i && holds ds e k a a0 f jas then some k else none
        | none => none
      | _ => none
  | f + 1, none => match jas[v]? with
    | some (x :: xs) => xs.foldl (fun u y => u.filter ((unchanged ds e a i y f jas).contains ·)) (unchanged ds e a i x f jas)
    | _ => []
  | _, _ => []
termination_by structural fuel

def holds (ds : HashMap Var Expr) (e : Ty) (k : Nat) (a a0 : Var) (fuel : Nat) (jas : HashMap Var (List Var) := {}) : Bool :=
  a == a0 || match fuel, ds[a]?.bind writeAt with
    | f + 1, some (e', a1, i1, v1) => e' == e && (unchanged ds e a1 i1 v1 f jas).contains k && holds ds e k a1 a0 f jas
    | _, _ => false
termination_by structural fuel
end

private def selves (d : Decl) : List Lean.Name :=
  d.name :: d.made.filterMap fun (n, s) => if s == .slow || s == .fast then some n else none

structure AccessIndex where
  defs : HashMap Var Expr := {}
  uses : HashMap Var Nat := {}
  fields : HashMap Var (Array (Nat × Var)) := {}
  ops : Array (Var × Expr) := #[]
  tails : Array (List Var) := #[]

private def AccessIndex.collect (d : Decl) (loop : Bool) (js : HashSet JoinId) : AccessIndex :=
  let fs := selves d
  d.body.foldScoped .altsFirst { jpBody := fun active j _ _ => active || js.contains j } (fun active ix c =>
    let ix := { ix with defs := c.defStep ix.defs, uses := c.countStep ix.uses }
    match c with
    | .let z _ _ (.field k x) _ =>
      { ix with fields := ix.fields.alter x.var fun xs => some ((xs.getD #[]).push (k, z)) }
    | .let z _ _ e@(.op (.arr ..) _) _ => if active then { ix with ops := ix.ops.push (z, e) } else ix
    | .let z _ _ (.call g xs) (.ret y) =>
      if z == y.var && fs.contains g then { ix with tails := ix.tails.push (xs.map (·.var)) } else ix
    | _ => catchall% ix) loop {}

def AccessIndex.of (d : Decl) : AccessIndex := .collect d true {}

def AccessIndex.usedFields (ix : AccessIndex) (y : Var) (skip : HashSet Var) : Option (List Nat) := do
  let fields := ix.fields.getD y #[]
  guard (fields.size == ix.uses.getD y 0)
  let mut seen : HashSet Nat := {}
  let mut used := []
  for (k, z) in fields do
    unless skip.contains z || seen.contains k do
      seen := seen.insert k
      used := k :: used
  return used

private def AccessIndex.readsPath (ix : AccessIndex) (skip : HashSet Var) (x : Var) : List Nat → Bool
  | [] => true
  | k :: ks =>
    let fs := ix.fields.getD x #[]
    fs.size != ix.uses.getD x 0 ||
      fs.any fun (i, y) => i == k && !skip.contains y && ix.readsPath skip y ks

private def AccessIndex.sparse (ix : AccessIndex) (skip : HashSet Var) (x : Var) (t : Ty) (used : Nat) : Bool :=
  match t with
  | .struct _ r =>
    if r.fields.all (·.2.isScalar) then 2 * used <= r.fields.length else
    let paths := t.leafPaths
    2 * paths.countP (fun (p, _) => ix.readsPath skip x p) <= paths.length
  | _ => false

private def indParams (ps : List (Var × Place.TL)) (ds : HashMap Var Expr) (ts : Array (List Var)) : List Var :=
  let lit (v : Var) : Bool := match ds[v]? with
    | some (.lit (.int _ n)) | some (.lit (.nat n)) => n > 0
    | none | some (.lit (.bool _)) | some (.lit (.f64 _)) | some (.lit (.f32 _)) | some (.lit (.erased)) | some (.lit (.str _)) | some (.lit (.boxed ..)) | some (.lit (.static _)) | some (.var ..) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.proj ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk ..) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => false
  let step (q a : Var) (down : Bool) : Bool :=
    let advances (x y : Var) := (x == q && lit y) || (!down && y == q && lit x)
    match ds[a]? with
    | some (.arith .add x y) => !down && advances x.var y.var
    | some (.arith .sub x y) => down && advances x.var y.var
    | some (.prim f [x, y]) => match Prim.op? f with
      | some (.num t op) => [Num.nat, .usize, .u64, .u32].contains t &&
          op == (if down then .sub else .add) && advances x.var y.var
      | _ => false
    | none | some (.lit ..) | some (.var ..) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.proj ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk ..) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => false
  if ts.isEmpty then [] else
  ps.zipIdx.flatMap fun ((q, _), k) =>
    let next := ts.toList.filterMap (·[k]?)
    if next.length == ts.size && [false, true].any (fun down => next.all (step q · down)) then q :: next else []

private def streamCode (fs : List Lean.Name) (expr : Var → Expr → Bool) (isArr : Var → Bool) (c : Code) : Bool := !c.any fun
  | .let x _ _ (.call g _) (.ret y) => !(x == y.var && fs.contains g)
  | .let x _ _ e _ => !expr x e
  | .inc x _ _ | .dec x _ => !isArr x
  | _ => catchall% false

private def streams (ty : HashMap Var Ty) (keys : HashMap Var Ty.Lean) (fs : List Lean.Name) (ind : List Var) (body : Code) : Bool :=
  let isArr (x : Var) : Bool := match ty[x]? with | some (.arr _) => true | _ => false
  let touches (e : Expr) : Bool := match readAt e, writeAt e with
    | some (_, _, i), _ | _, some (_, _, i, _) => ind.contains i
    | none, none => false
  let expr (x : Var) : Expr → Bool
    | .lit _ | .var _ | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .wide .. | .ctor .. => true
    | e@(.conv cv _) => match cv.kind (keys.getD x .anyTy) with
      | .unbox | .natSmall | .natBox => true
      | .box => !cv.src.holds
      | .rebox | .retag | .reshape => touches e
    | .prim _ xs => xs.all fun x => (ty[x.var]?.map Ty.isScalar).getD false
    | .op (.arr .size _) _ | .op (.arr .usize _) _ => true
    | e@(.call ..) | e@(.proj ..) | e@(.pap ..) | e@(.ap ..) | e@(.op (.arr ..) _) | e@(.reset ..) | e@(.reuse ..) => touches e
    | .op _ xs => xs.all fun x => (ty[x.var]?.map Ty.isScalar).getD false
  streamCode fs expr isArr body

private def streamIndices (d : Decl) (ix : AccessIndex) (js : HashSet JoinId) : List Var :=
  let ty := Thunk.mk fun _ => d.tyMap
  let keys := Thunk.mk fun _ => d.keyMap
  let check (fs : List Lean.Name) (ind : List Var) (body : Code) :=
    if !ind.isEmpty && streams ty.get keys.get fs ind body then ind else []
  let outer := check (selves d) (indParams d.params ix.defs ix.tails) d.body
  if js.isEmpty then outer else
  outer ++ d.body.collect fun
    | .jp j ps _ b _ => if js.contains j then check [] (indParams ps ix.defs (Version.jumps j b).toArray) b else []
    | _ => []


private inductive Site where
  | read (ty : Ty) (x i : Var)
  | write (ty : Ty) (x : Var) (unchanged : Nat)

private def sites (p : Program) (ok : Ty → Bool) : List (Ty × Lean.Name × Var × String × Bool) := Id.run do
  let (loops, _) := Unbox.loopy p
  let mut out := #[]
  for d in p.decls do
    let loop := loops.contains d.name
    unless d.body.any (fun | .let _ _ _ (.op (.arr _ (.struct ..)) _) _ => true | _ => false) do continue
    let js := d.body.recursiveJps
    if !loop && js.isEmpty then continue
    let ix := if loop then AccessIndex.of d else AccessIndex.collect d false js
    let jas := Thunk.mk fun _ => Version.jpArgs d.body
    let ind := Thunk.mk fun _ => streamIndices d ix js
    let nf (e : Ty) := match e with | .struct _ { fields := fs, .. } => fs.length | _ => 0
    let mut skip : HashSet Var := {}
    let mut hits : Array Site := #[]
    let mut updates : HashSet Ty := {}
    for (x, e) in ix.ops do
      if let some (t, a, i, v) := writeAt e then
        let fields := match ix.defs[v]? with
          | some (.mk fs) => if ix.uses.getD v 0 == 1 then fs else []
          | _ => []
        let keep := ok t
        if fields.isEmpty && !keep then continue
        let u := unchanged ix.defs t a i v (jas := jas.get)
        for k in u do
          if let some z := fields[k]? then
            if ix.uses.getD z.var 0 == 1 then skip := skip.insert z.var
        if keep && !u.isEmpty then
          updates := updates.insert t
          hits := hits.push (.write t x u.length)
      else if let some (t, _, i) := readAt e then
        if ok t then hits := hits.push (.read t x i)
    for hit in hits do
      match hit with
      | .write t x n => out := out.push (t, d.name, x, s!"writes {nf t - n} of {nf t} fields", true)
      | .read t x i =>
        let streamed := ind.get.contains i
        match ix.usedFields x skip with
        | some fs =>
          if fs.length < nf t || !streamed then
            let benefit := fs.length < nf t && (streamed || updates.contains t || ix.sparse skip x t fs.length)
            out := out.push (t, d.name, x, s!"reads {fs.length} of {nf t} fields", benefit)
        | none => unless streamed do out := out.push (t, d.name, x, "reads the whole element", false)
  return out.toList

private def arrElems (p : Program) : List Ty :=
  let tys := p.decls.flatMap fun d => (d.formals.map (·.tl.lay)) ++ [d.ret.lay] ++ go d.body
  tys.foldl (fun acc t => match t with
    | .arr e@(.struct ..) => if acc.contains e then acc else acc ++ [e]
    | _ => acc) []
where
  go (c : Code) : List Ty := c.collect fun
    | .let _ t _ e _ => t.lay :: (match e with | .op (.arr _ el) _ => [.arr el] | .conv cv _ => (match cv.layKind with | .box | .unbox => [cv.held] | .reshape => [cv.src, cv.dst] | .rebox | .natSmall | .natBox | .retag => []) | .lit .. | .var .. | .call .. | .prim .. | .op .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. => [])
    | .jp _ ps _ _ _ => ps.map (·.2.lay)
    | _ => catchall% []

private def allTys (p : Program) : List Ty :=
  p.decls.flatMap (fun d => (d.formals.map (·.tl.lay)) ++ [d.ret.lay] ++ go d.body) ++
    p.exts.flatMap (fun e => match e.kind with | .hpl _ ps r => r :: ps | _ => []) ++ p.flats.flatMap fun s => s.ret :: .obj :: s.params
where
  go (c : Code) : List Ty := c.collect fun
    | .let _ t _ e _ => t.lay :: (match e with | .conv cv _ => (match cv.layKind with | .box | .unbox => [cv.held] | .reshape => [cv.src, cv.dst] | .rebox | .natSmall | .natBox | .retag => []) | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => [])
    | .jp _ ps _ _ _ => ps.map (·.2.lay)
    | _ => catchall% []

private def sigElems (all : List Ty) (t : Ty) : List Ty := Ty.fold {} { adt := false, sum := false } (fun acc u => match u with
  | .arr e => acc ++ [e]
  | .adt _ | .sum _ => acc ++ all
  | .struct .. | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => acc) [] t

def adopted (p : Program) (adopt : Ty → Option Bool) (t : Ty) : Bool :=
  adopt t == some true && (Import.Layout.planarWhy? (Import.Layout.cArrays p.exts p.callbacks) t).isNone

def program (p : Program) (mode : Mode) (adopt : Ty → Option Bool := fun _ => none) : Program × Array String := Id.run do
  let elems := arrElems p
  let elems := elems ++ ((allTys p).flatMap (Abi.deepElems p [])).eraseDups.filter fun t => !elems.contains t && adopted p adopt t
  if mode == .off && !elems.any (adopted p adopt) then return (p, #[])
  let cArr := Import.Layout.cArrays p.exts p.callbacks ++ (p.exts.flatMap fun e => match e.kind with
      | .hpl _ ps r => (r :: ps).flatMap (sigElems elems)
      | _ => []).filter (!adopted p adopt ·)
  let ok (t : Ty) := (Import.Layout.planarWhy? cArr t).isNone
  let ss := if mode != .auto then [] else sites p ok
  let mut soa := []
  let mut log := #[]
  for t in elems do
    let name := (Ty.arr t).show
    if let some why := Import.Layout.planarWhy? cArr t then
      log := log.push s!"soa\t{name}\tkept\t{why}"
    else if adopt t == some true then
      soa := soa ++ [t]; log := log.push s!"soa\t{name}\tplanes\tadopted"
    else if adopt t == some false then
      log := log.push s!"soa\t{name}\tkept\tadopted"
    else if mode == .off then
      log := log.push s!"soa\t{name}\tkept\t--disable soa"
    else if mode == .all then
      soa := soa ++ [t]; log := log.push s!"soa\t{name}\tplanes\tall"
    else
      let mine := ss.filter (·.1 == t)
      match mine.find? (!·.2.2.2.2), mine.find? (·.2.2.2.2) with
      | some (_, f, x, what, _), _ => log := log.push s!"soa\t{name}\tkept\t{f}\tx_{x}\t{what}"
      | none, some (_, f, x, what, _) => soa := soa ++ [t]; log := log.push s!"soa\t{name}\tplanes\t{f}\tx_{x}\t{what}"
      | none, none => log := log.push s!"soa\t{name}\tkept\tno loop reads or writes a strict subset of its fields"
  return (p.mapTys (Ty.markPlanar (soa.map (·.key))), log)

end Hpl.Soa

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure SoaP where
  checkOwn : Bool
  unbox : Bool
  soaAll : Bool
  gates : Gates
  planar : List (String × Bool)

def soa : Pass Unit Unit phC phC :=
  let ks : List Knob := [.soa]
  { name := "soa"
    Params := SoaP
    params c _ := { checkOwn := c.flags.checkOwn, unbox := c.unbox, soaAll := c.flags.soaAll, gates := gates ks c, planar := c.pre.planar }
    run := fun prm _ prog => do
      if prm.checkOwn then
        let bad := RcCheck.program prog
        unless bad.isEmpty do
          throw (.msg s!"{"\n".intercalate (bad.toList.map fun (f, m) => s!"leaner: own\t{f}\t{m}")}\nhpl: {bad.size} ownership error(s) (Hpl/Pass/RcCheck.lean); nothing written")
        emit "own" ((OwnFrag.program prog).map (fun (f, m) => s!"frag\t{f}\t{m}") ++ (RcCheck.linNotes prog).map fun (f, m) => s!"lin\t{f}\t{m}")
      let pl := Std.HashMap.ofList prm.planar
      return (.out (← logged (Soa.program prog (if prm.gates.off .soa || !prm.unbox then .off else if prm.soaAll then .all else .auto) (Abi.adopt pl))), ()) }

end Hpl.Pipeline.Passes
