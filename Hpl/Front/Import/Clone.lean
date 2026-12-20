module

import Hpl.Base.Fail
import Hpl.Front.MapLoop
import Hpl.Front.IRUtil
import Hpl.Front.LcnfWalk
import Hpl.Front.CodeKit
import Hpl.Front.Par
import Gear.Fix
public import Gear.Graph
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.NeverExtractAttr
public import Hpl.Front.AbiLayout
public import Hpl.Front.Spec.Key
import Leaner.Annot.Ext
import Hpl.Front.Import.Code
public import Hpl.Front.Import.Monad
import Hpl.Front.Import.Lty
import Hpl.Front.Import.Layout
import Hpl.Front.Rep
import Hpl.Front.Boundary
import Gear.Dedup
public import Hpl.Front.Import.Ty
import Gear.Fresh
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.LCNF.PhaseExt

open Leaner
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Import

def cloneName (taken : Std.HashSet Name) (g : Name) : Name := Fresh.pick taken (Made.lib.name g)



def layoutMax : Nat := 8


def nameRuled : List Name := Prim.namesOf [.arr .arr .append, .arr .arr .reverse, .arr .arr .extract]
def lateLib : List Name := nameRuled.map Prim.redArg
def lateInst : List (Name × Name) := [(Prim.redArg ``List.reverse, Prim.redArg ``List.reverse), (`Array.toList, `Array.toListImpl)]

def hplOwnLib (g : Name) : Bool := [`Hpl, `LeanerPar, `LeanerSimd].contains g.getRoot

def nativeLib (_native rules : Bool) (g : Name) : Bool :=
  (rules && nameRuled.contains g) ||
  ((Prim.defOp g).isSome && !nameRuled.contains (Prim.base g)) ||
  [`Array.foldl, `Float32.ofScientific].contains g || hplOwnLib g

def readByName (native rules : Bool) (g : Name) : Bool :=
  nativeLib native rules g || (rules && lateLib.contains g) || lateInst.any (·.1 == g)

def mapPrims (f : Name → List Operand → Option Hpl.Expr) (c : Hpl.Code) : Hpl.Code := c.rewriteLets fun _ e => match e with
  | .prim g xs => f g xs
  | _ => none

@[inline] private def collectPrims {α : Type} (f : Name → List Operand → α) (c : Hpl.Code) : List α := c.collect fun
  | .let _ _ _ (.prim g xs) _ => [f g xs]
  | _ => []

def primCalls (c : Hpl.Code) : List (Name × List Var) := collectPrims (fun g xs => (g, xs.map (·.var))) c

def prims (c : Hpl.Code) : List Name := collectPrims (fun g _ => g) c

def callSites (c : Hpl.Code) : List (Name × List Var) := c.calls.map fun (g, xs) => (g, xs.map (·.var))

def mapCalls (f : Name → List Operand → Option Hpl.Expr) (c : Hpl.Code) : Hpl.Code := c.rewriteLets fun _ e => match e with
  | .call g xs => f g xs
  | _ => none

def papCalls (c : Hpl.Code) : List Name := c.collect fun
  | .let _ _ _ (.pap g ..) _ => [g]
  | _ => []

def papSites (c : Hpl.Code) : List (Name × List Var) := c.collect fun
  | .let _ _ _ (.pap g _ _ xs) _ => [(g, xs.map (·.var))]
  | _ => []

def mapPapsWith (f : Name → String → Nat → List Operand → Option Hpl.Expr) (c : Hpl.Code) : Hpl.Code := c.rewriteLets fun _ e => match e with
  | .pap g s n xs => f g s n xs
  | _ => none

def mapPaps (f : Name → List Var → Option Name) : Hpl.Code → Hpl.Code :=
  mapPapsWith fun g s n xs => (f g (xs.map (·.var))).map fun r => .pap r s n xs

def ownLay (t : Place.TL) : Option Ty := t.want <|> if t.lay == .obj then none else some t.lay

def ownLays (d : Hpl.Decl) : Std.HashMap Var Ty := d.slotMap ownLay

def anyAt (p e : Lean.Expr) : List Lean.Expr :=
  match p, e.consumeMData with
  | .const n _, e => if n == ``lcAny then [e] else []
  | .app f x, .app g y => anyAt f g ++ anyAt x y
  | .forallE _ d b _, .forallE _ d' b' _ => anyAt d d' ++ anyAt b b'
  | .mdata _ p, e => anyAt p e
  | _, _ => []

def letsOf (c : Hpl.Code) : List (Var × Hpl.Expr) := c.letList.map fun (x, _, _, e) => (x, e)


private structure CopyReturn where
  decl : Nat
  vars : List Var
  callees : List Nat
  deriving Inhabited

private def copyReturns (copies : Std.HashSet Name) (ds : Array Hpl.Decl) : Array CopyReturn := Id.run do
  let mut idx : Std.HashMap Name Nat := {}
  for d in ds, i in [:ds.size] do idx := idx.insert d.name i
  let mut nodes := #[]
  for d in ds, i in [:ds.size] do
    unless copies.contains d.name && d.ret.lay == .obj && d.ret.want.isSome do continue
    let vars := dedup d.body.rets
    if vars.isEmpty then continue
    let defs := d.body.defs
    let some callees := vars.mapM (fun x => do
      let some (.call n _) := defs[x]? | none
      idx[n]?) | continue
    nodes := nodes.push ⟨i, vars, callees⟩
  return nodes

private def copyBinders (copies : Std.HashSet Name) (ds : Array Hpl.Decl) : Std.HashMap Name (Array (Nat × List Var)) := Id.run do
  let mut callers := {}
  for d in ds, i in [:ds.size] do
    let calls := d.body.fold (fun m c => match c with
      | .let x _ _ (.call g _) _ =>
        if copies.contains g then m.alter g fun xs => some (x :: xs.getD []) else m
      | _ => m) ({} : Std.HashMap Name (List Var))
    for (g, xs) in calls do
      callers := callers.alter g fun cs => some ((cs.getD #[]).push (i, xs.reverse))
  return callers

private structure CopyHints where
  ret : Option Ty := none
  writes : Std.HashMap Var Ty := {}
  deriving Inhabited

private def CopyHints.assign (h : CopyHints) (xs : List Var) (u : Ty) : CopyHints :=
  { h with writes := xs.foldl (fun m x => m.insert x u) h.writes }

private def CopyHints.apply (h : CopyHints) (d : Hpl.Decl) : Hpl.Decl :=
  let d := if h.writes.isEmpty then d else d.mapTL fun x t => match h.writes[x]? with
    | some u => t.annotate (.inferred u)
    | none => t
  match h.ret with
  | some u => d.inferRet u
  | none => d

def retsFromCopies (copies : Std.HashSet Name) (ds : Array Hpl.Decl) : Array Hpl.Decl := Id.run do
  if copies.isEmpty then return ds
  let nodes := copyReturns copies ds
  if nodes.isEmpty then return ds
  let readers := Fix.readersOf nodes.size fun i => nodes[i]!.callees
  let binders := Thunk.mk fun _ => copyBinders copies ds
  let wants := ds.map fun d => Thunk.mk fun _ => d.wants
  let want (hs : Array CopyHints) (i : Nat) := hs[i]!.ret <|> ds[i]!.ret.want
  let step (s : Array CopyHints × Std.TreeSet Nat compare) := Id.run do
    let mut (hs, dirty) := s
    let mut next := {}
    for _ in [:nodes.size] do
      let some i := dirty.min? | break
      dirty := dirty.erase i
      let node := nodes[i]!
      let g := node.decl
      let some u := node.callees.head?.bind (want hs) | continue
      let old := want hs g
      unless old != some u && node.callees.all (fun j => want hs j == some u) do continue
      hs := hs.modify g fun h => { h.assign node.vars u with ret := some u }
      for (j, vars) in binders.get.getD ds[g]!.name #[] do
        let xs := vars.filter fun x => (hs[j]!.writes[x]? <|> wants[j]!.get[x]?) == old
        unless xs.isEmpty do hs := hs.modify j fun h => h.assign xs u
      for j in readers.getD g #[] do
        if i < j then dirty := dirty.insert j else next := next.insert j
    return Fix.Step.ofChanged (hs, next) (!next.isEmpty)
  let dirty := (List.range nodes.size).foldl (fun q i => q.insert i) ({} : Std.TreeSet Nat compare)
  let (hs, _) := (Fix.iterate step (ds.size + 1) (Array.replicate ds.size {}, dirty)).settled.1
  return ds.zipWith (fun d h => h.apply d) hs

abbrev Inst := Array (Option (Ty × Lean.Expr))

private def Inst.hasCallback (a : Inst) : Bool :=
  a.any fun arg => arg.any fun (t, e) => t == .obj && e.isForall

private def unboundedCallback (i : Layout.Inputs) (l : Layout.State) (f : Layout.Facts)
    (md : Compiler.LCNF.Decl .pure) (a : Inst) : CoreM (Bool × Layout.State × Layout.Facts) := do
  unless a.hasCallback do return (false, l, f)
  let slot (p t : Lean.Expr) : StateT (Layout.State × Layout.Facts) CoreM Bool := do
    if p == t || (p.find? (·.isConstOf ``lcAny)).isNone || (t.find? (·.isConstOf ``lcAny)).isSome then return false
    let (l, f) ← get
    let (r, l, f) ← Layout.of i l f t
    set (l, f)
    return r.any fun u => Boundary.Placement.lay .slot u != u &&
      Rep.imageCostOf l.adts u != .bounded
  let rec changed : Lean.Expr → Lean.Expr → StateT (Layout.State × Layout.Facts) CoreM Bool
    | .forallE _ p b _, .forallE _ t u _ => do
      if ← slot p t then return true
      changed b u
    | p, t => slot p t
  let go : StateT (Layout.State × Layout.Facts) CoreM Bool := do
    for (p, x) in (md.params.filter (·.type != .const ``lcVoid [])).zip a do
      if let some (.obj, t) := x then
        unless t.isForall do continue
        if ← changed p.type.consumeMData t then return true
    return false
  go.run (l, f)

inductive Nullary where
  | ctor
  | arr
  deriving BEq

structure CloneSites where
  wants : Std.HashMap Var Ty := {}
  keys : Std.HashMap Var Ty.Lean := {}
  projs : Std.HashMap Var Var := {}
  nullaries : Std.HashMap Var Nullary := {}
  prims : Array (Name × List Var) := #[]
  paps : Array (Var × Name × List Var) := #[]
  calls : Array (Name × List Var) := #[]

def CloneSites.of (d : Hpl.Decl) : CloneSites :=
  let want (m : Std.HashMap Var Ty) (x : Var) (t : Place.TL) :=
    match ownLay t with | some w => m.insertIfNew x w | none => m
  let wants := d.params.foldl (fun m p => want m p.1 p.2) {}
  d.body.fold (fun ix c =>
    let ix := { ix with wants := c.binderStep want ix.wants }
    match c with
    | .let x _ _ (.proj _ y) _ => { ix with projs := ix.projs.insert x y.var }
    | .let x _ _ (.ctor _ 0 0 0 []) _ => { ix with nullaries := ix.nullaries.insert x .ctor }
    | .let x _ _ (.prim g xs) _ =>
      { ix with prims := ix.prims.push (g, xs.map (·.var))
                nullaries := if Prim.emptyOf? g == some .arr then ix.nullaries.insert x .arr else ix.nullaries }
    | .let x _ _ (.pap g _ _ xs) _ => { ix with paps := ix.paps.push (x, g, xs.map (·.var)) }
    | .let _ _ _ (.call g xs) _ => { ix with calls := ix.calls.push (g, xs.map (·.var)) }
    | _ => catchall% ix) { wants, keys := d.keyMap }

private def CloneSites.objectTypes (ix : CloneSites) (exts : Std.HashMap Name ExtFn)
    (closures : Std.HashMap Var Lean.Expr) : Std.HashMap Var Lean.Expr := Id.run do
  let mut types := closures
  for (g, xs) in ix.prims do
    let some ext := exts[g]? | continue
    unless ext.kind matches .lean _ do continue
    let some (ps, r) := ext.keys | continue
    unless r.openVar do continue
    for p in ps, x in xs do
      unless p.openVar && !ix.wants.contains x && !types.contains x do continue
      let some k := ix.keys[x]? | continue
      if k.anyHead || k.openVar || k.opaqueKey then continue
      let some e := k.expr? | continue
      unless e.isForall do types := types.insert x e
  return types

private structure ResultRequest where
  result : Lean.Expr
  args : Inst

private def CloneSites.resultRequest? (ix : CloneSites) (types : Std.HashMap Var Lean.Expr) (sig : List Ty.Lean × Ty.Lean)
    (md : Compiler.LCNF.Decl .pure) (xs : List Var) : Option ResultRequest := do
  let (ps, r) := sig
  guard r.openVar
  let lps := md.params.filter (·.type != .const ``lcVoid [])
  guard (lps.size == xs.length && ps.length == xs.length)
  let vars := r.varsTo []
  let keys := (ps.zip xs).map fun (p, x) => do
    guard (p.openVar && (p.varsTo []).any vars.contains)
    let k ← ix.keys[x]?
    guard (!k.anyHead && !k.openVar && !k.opaqueKey)
    return k
  let boxed := (keys.zip xs).map fun (k, x) => do
    guard k.isSome
    let e ← types[x]?
    guard !e.isForall
    return e
  guard (boxed.any (·.isSome))
  let σ ← Ty.Lean.substitution? ps r keys none true
  let result := r.inst σ
  guard (!result.openVar && !result.anyHead && !result.opaqueKey)
  let args ← (lps.zip boxed.toArray).mapM fun (p, k) => do
    let some e := k | return none
    guard (Shape.instOf p.type e)
    return some (Ty.obj, e)
  return ⟨← result.expr?, args⟩

private def ResultRequest.inst? (req : ResultRequest) (adts : Std.HashMap Ty.Key AdtInfo)
    (result : Option Ty) (inputs : Array (Option Ty)) (key : Option Inst) : Option Inst := Id.run do
  let some t := result | return key
  if inputs.any (·.isSome) then return key
  if Rep.imageCostOf adts t != .walk then return key
  return some (match key with
    | some a => a.zipWith (fun x y => x <|> y) req.args
    | none => req.args)

def instArgs? (i : Layout.Inputs) (l : Layout.State) (f : Layout.Facts) (ix : CloneSites) (md : Compiler.LCNF.Decl .pure) (xs : List Var) (clo : Std.HashMap Var Lean.Expr := {})
    (pap callbacks : Bool := false) : CoreM (Option Inst × Layout.State × Layout.Facts) := do
  let lps := md.params.filter (·.type != .const ``lcVoid [])
  unless lps.size == xs.length || (pap && xs.length < lps.size) do return (none, l, f)
  let poly (p : Compiler.LCNF.Param .pure) := (p.type.find? (·.isConstOf ``lcAny)).isSome
  let lay (p : Compiler.LCNF.Param .pure) (x : Var) (t : Ty) : StateT (Layout.State × Layout.Facts) CoreM (Option (Ty × Lean.Expr)) := do
    let pt := p.type.consumeMData
    if !poly p || pt.isForall then return none
    let some e := (ix.keys[x]?).bind (·.expr?) | return none
    unless Shape.instOf pt e && e != pt do return none
    for s in anyAt pt e do
      let (l, f) ← get
      let (r, l, f) ← Layout.of i l f s
      set (l, f)
      if r.any fun u => Boundary.Placement.lay .slot u != u then return some (t, e)
    return none
  let projs := ix.projs
  let rec root (fuel : Nat) (x : Var) : Var := match fuel, projs[x]? with
    | 0, _ | _ + 1, none => x
    | n + 1, some y => root n y
  let ws := ix.wants
  let held (x : Var) : Bool :=
    let r := root projs.size x
    r == x || (ws[r]?).any (· != .obj)
  let (inst, l, f) ← ((lps.toList.zip xs).toArray.mapM fun (p, x) => do
    if let some t := (ws[x]?).filter fun _ => held x then
      if let some n ← lay p x t then return some n
    return match clo[x]? with
      | some e => if poly p && p.type.consumeMData.isForall && e.isForall && Shape.instOf p.type e && e != p.type.consumeMData then
          some (.obj, e) else none
      | none => none).run (l, f)
  let inst := inst ++ Array.replicate (lps.size - xs.length) none
  if inst.any (·.any (·.1 != .obj)) then return (some inst, l, f)
  return (if callbacks && inst.hasCallback then some inst else none, l, f)

def redArgSrc (env : Environment) (g : Name) : Name :=
  if (env.find? g).isSome then g else Prim.base g

def effectfulFn (env : Environment) (g : Name) (unknown := true) : Bool :=
  let io : List Name := [``IO.RealWorld, ``IO, ``EIO, ``BaseIO, ``ST, ``EST, ``EStateM, ``ST.Ref]
  match env.find? (redArgSrc env g) with
  | some ci => (ci.type.find? fun e => io.any e.isConstOf).isSome
  | none => unknown

def blocksHoist (env : Environment) (g : Name) : Bool :=
  hasNeverExtractAttribute env (redArgSrc env g) || effectfulFn env g (unknown := false)

def pureFn (env : Environment) (g : Name) : Bool :=
  (env.find? (redArgSrc env g)).isSome && !hasNeverExtractAttribute env (redArgSrc env g) && !effectfulFn env g

def cloData? (f : Name) (fuel : Nat := 4) : CoreM Bool := do
  let env ← getEnv
  match fuel with
  | 0 => return false
  | fuel + 1 =>
  if !isLocal env f || isExtern env f || hasInitAttr env f || (Compiler.getImplementedBy? env f).isSome || effectfulFn env f then return false
  let some d ← getMonoDecl? f | return false
  let .code c := d.value | return false
  if !d.params.isEmpty then return false
  Lcnf.walk (γ := CoreM Bool) (fun clo _ fc => match fc with
    | .ret _ => pure clo
    | .let decl k => do
      match decl.value with
      | .const g _ args =>
        if hasNeverExtractAttribute env (redArgSrc env g) then return false
        if (env.find? g) matches some (.ctorInfo _) then return ← k clo
        let some s ← impureSig? g | k clo
        if args.size < s.params.size then return ← k true
        if s.params.isEmpty && args.isEmpty && (← cloData? g fuel) then return ← k true
        k clo
      | _ => k clo
    | .fun .. | .jp .. | .jmp .. | .cases .. | .unreach _ => pure false) false c
termination_by fuel


def readCopies (to : Std.HashMap Name Name) (c : Hpl.Code) : Hpl.Code := c.rewriteLets fun _ e => match e with
  | .prim g [] => to[g]?.map (.call · [])
  | _ => none

def dataConsts (inp : ImportIn) (t : ImportTables) (ds : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables) := do
  let mut taken := inp.hpl
  for d in ds do taken := taken.insert d.name
  let mut t := t
  let mut exts := exts
  let mut ds := ds
  let mut done : Std.HashMap Name (Option Name) := {}
  for _ in [0:5] do
    let isConst (g : Name) := exts[g]?.any (·.kind matches .const ..)
    let reads := ds.foldl (fun s d => (primCalls d.body).foldl (fun s (g, xs) => if xs.isEmpty && isConst g && !done.contains g then s.insert g else s) s) ({} : NameSet)
    if reads.isEmpty then break
    let fns : NameSet := ds.foldl (·.insert ·.name) {}
    for f in reads.toList.mergeSort (·.toString < ·.toString) do
      done := done.insert f none
      unless exts[f]?.any (·.ret == .obj) do continue
      unless ← cloData? f do continue
      let some md ← getMonoDecl? f | continue
      let n := Fresh.pick taken (Made.data.name f)
      let (r, t') ← importDeclE inp t md (name := n) (made := [(f, .data)])
      t := t'
      let .ok (decl, _, es) := r | continue
      unless decl.ret.lay == .obj && (decl.body.calls.map (·.1)).all fns.contains do continue
      exts ← match mergeExts n exts es with
        | .ok m => pure m
        | .error e => e.throw
      taken := taken.insert n
      ds := ds.push { decl with once := true, internal := true, ret := decl.ret.annotate .absent }
      done := done.insert f (some n)
  let to : Std.HashMap Name Name := done.fold (fun m f n? => match n? with | some n => m.insert f n | none => m) {}
  if to.isEmpty then return (ds, exts, t)
  return (ds.map fun d => { d with body := readCopies to d.body }, exts, t)

def arrSig? (i : Layout.Inputs) (rb : Std.HashMap Name Name) (l : Layout.State) (f : Layout.Facts) (g : Name) (nested := false) : CoreM (Option Ty × Layout.State × Layout.Facts) := do
  let rec arrows : Lean.Expr → List Lean.Expr
    | .forallE _ d b _ => d :: arrows b
    | t => [t]
  let g := unrefined rb g
  let ts ← match ← monoDecl? g with
    | some d => pure (d.params.toList.map (·.type) ++ [resultType d.params.size d.type])
    | none => try pure (arrows (← getOtherDeclMonoType g)) catch _ => pure []
  let mut l := l
  let mut f := f
  for t in ts do
    let (r, l', f') ← Layout.of i l f t
    l := l'
    f := f'
    if let some u := r.filter (fun u => u.hasArr || (nested && u.holdsArr l.adts)) then return (some u, l, f)
  return (none, l, f)

def planInterfaces (cx : ImportCx) (sel : Abi.Selection) (rb : Std.HashMap Name Name) (ds : List Hpl.Decl) (exts : Std.HashMap Name ExtFn) (callbacks : List Callback)
    (refining final : Bool) : CoreM Abi.Selection := do
  if sel.index.layouts.isEmpty then return sel
  let c := cx.cfg
  let mut uses := {}
  for d in ds do
    for (n, arity) in Abi.interfaceSites sel.flat d.body do
      let some e := exts[n]? | continue
      unless e.kind matches .lean _ do continue
      if arity.any (· != e.params.length) then continue
      let g := rb.getD n n
      if sel.copyKeys.contains g.toString && readByName c.native c.nameRules g then continue
      uses := sel.addUse uses g ((refining && arity.isNone) || g != n)
  let pinned := if uses.isEmpty then [] else Layout.cArrays exts.values callbacks
  return sel.plan uses final pinned

def compatibleRecord? (cx : ImportCx) (sel : Abi.Selection) (rb : Std.HashMap Name Name) (l : Layout.State) (f : Layout.Facts) (e : ExtFn) (refined : Bool) :
    CoreM (Option Abi.Worker × Layout.State × Layout.Facts) := do
  let .lean sym := e.kind | return (none, l, f)
  if sel.copyKeys.contains e.name.toString && readByName cx.cfg.native cx.cfg.nameRules e.name then return (none, l, f)
  let automatic := !refined && cx.cfg.cloneThreshold.isNone && !sel.copyKeys.contains e.name.toString
  if !refined then
    if let some w := sel.same[e.name.toString]? then
      unless sym == w.sym && (← Abi.monoSig e.name) == some w.mono do
        throwError "leaner: error[abi.stale] {w.file}: the interface of `{w.module}` has another symbol or signature for `{e.name}`; rebuild `{w.module}`"
      unless cx.cfg.unbox do return (some w, l, f)
      let (r, l, f) ← arrSig? cx.layout rb l f e.name automatic
      return (if r.isNone then some w else none, l, f)
  if l.memo.isNone then return (none, l, f)
  let ws := sel.workers.getD (if refined then Abi.refinedKey e.name else e.name.toString) #[]
  let planar (t : Ty) := (Abi.adopt sel.planar t).getD t.planar && (Layout.planarWhy? [] t).isNone
  let (r, l, f) ← Abi.sigPick cx.layout l f e.name e ws planar
  let some (w, _, _, utys, pick) := r | return (none, l, f)
  if automatic then
    unless (sel.index.arraysOf w).isEmpty do return (none, l, f)
    if let some (some u@(.sum _)) := utys.getLast? then
      if u.holdsArr l.adts then return (none, l, f)
  let ok := pick.all (·.isSome) && (Abi.converted utys pick).isEmpty
  return (if ok then some w else none, l, f)

private def recObjectFits (c : Hpl.Decl) (ws : Std.HashMap Var Ty) (keys : Thunk (Std.HashMap Var Ty.Lean))
    (i : Nat) (x : Var) (e : Lean.Expr) : Bool :=
  if e.isForall then c.params[i]?.any (·.1 == x)
  else !ws.contains x && keys.get[x]? == some (Ty.Lean.ofExpr e)

def recWhy (c : Hpl.Decl) (a : Array (Option (Ty × Lean.Expr))) : String := Id.run do
  let cws := ownLays c
  let keys := Thunk.mk fun _ => c.keyMap
  let lets := letsOf c.body
  let aps : Std.HashSet Var := lets.foldl (fun s (x, e) => match e with | .ap .. => s.insert x | _ => s) {}
  for (h, xs) in primCalls c.body do
    unless h == c.name.getPrefix do continue
    for ((n?, x), i) in (a.toList.zip xs).zipIdx do
      let some (t, e) := n? | continue
      if t == .obj then
        if recObjectFits c cws keys i x e then continue
        return s!": x_{x} does not match {e}"
      if cws[x]? == some t then continue
      let holds := match lets.lookup x with
        | some (.ctor _ _ _ _ fs) => fs.any (aps.contains ·.2.var)
        | some (.prim _ ys) => ys.any (aps.contains ·.var)
        | none | some (.lit ..) | some (.var ..) | some (.call ..) | some (.proj ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk ..) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op (.arr ..) _) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => false
        | some (.op _ ys) => ys.any (aps.contains ·.var)
      return s!": x_{x} is not {t.show}" ++ if holds then ", it holds a closure's result (of unknown layout)" else ""
  return ""

inductive KeepClass where
  | native | implementedBy | noLcnf | depth | disabled | layout | importer

def KeepClass.name : KeepClass → String
  | .native => "native" | .implementedBy => "implemented_by" | .noLcnf => "no_lcnf" | .depth => "depth"
  | .disabled => "disabled" | .layout => "layout" | .importer => "importer"

inductive KeepReason where
  | skipped (why : String)
  | failed (msg : String)
  | native
  | refinedElsewhere
  | disabled
  | implementedBy
  | noLcnf
  | recLayout (why : String)
  | interfaceRecord (nodes lim : Nat)
  | compiledUpstream
  | linkedLean
  | initDecl
  | initCalls (h : Name)
  | depth (n : Nat)
  | leanLayout
  | unknown
  deriving Inhabited, BEq, Repr

def KeepReason.text : KeepReason → String
  | .skipped w | .failed w => w
  | .native => "hpl handles it natively"
  | .refinedElsewhere => "the refined clone of another module, called by its interface record"
  | .disabled => "-Z disable=clone"
  | .implementedBy => "@[implemented_by]"
  | .noLcnf => "no mono-phase LCNF"
  | .recLayout w => "its recursive call passes another layout than the instantiated copy takes" ++ w
  | .interfaceRecord n lim => s!"called: it has an interface record and {n} nodes (copied up to {lim}, -Z clone-threshold)"
  | .linkedLean => "called: the linked Lean entry needs no specialization or unbounded conversion"
  | .compiledUpstream => "called: the defining module provides a compatible entry and the call needs no local body"
  | .initDecl => "is filled by an [init] declaration (Lean's initialiser runs it)"
  | .initCalls h => s!"a constant whose initialiser calls `{h}` (Lean's initialiser runs it once)"
  | .depth n => s!"beyond -Z clone-depth={n}"
  | .leanLayout => "passes Lean's layout to an instantiated copy"
  | .unknown => "?"

def KeepReason.cls : KeepReason → KeepClass
  | .native => .native
  | .implementedBy => .implementedBy
  | .noLcnf => .noLcnf
  | .depth _ => .depth
  | .disabled => .disabled
  | .recLayout _ | .leanLayout => .layout
  | .linkedLean | .skipped _ | .failed _ | .refinedElsewhere | .interfaceRecord .. | .compiledUpstream | .initDecl | .initCalls _ | .unknown => .importer

def KeepReason.worker : KeepReason → Bool
  | .interfaceRecord .. | .compiledUpstream | .refinedElsewhere => true
  | .linkedLean | .skipped _ | .failed _ | .native | .disabled | .implementedBy | .noLcnf | .recLayout _ | .initDecl | .initCalls _
  | .depth _ | .leanLayout | .unknown => false

def KeepReason.delayed (r : KeepReason) : Bool := r == .linkedLean || r == .compiledUpstream

def keptLine (k : Array (Name × KeepReason)) : String :=
  let m : Std.HashMap String Nat := k.foldl (fun m (_, r) => m.insert r.cls.name (m.getD r.cls.name 0 + 1)) {}
  let cs := m.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  s!"kept-lib\tn={k.size}\t" ++ " ".intercalate (cs.toList.map fun (c, n) => s!"{c}={n}")

structure CloneOut where
  log : Array String × Array Name := (#[], #[])
  kept : Array (Name × KeepReason) := #[]
  abi : Array String := #[]
  lateCopies : Std.HashMap Name Name := {}
  lateInstCopies : Std.HashMap Name (Array (Name × Array (Option Ty))) := {}

def higherOrder (env : Environment) (d : Compiler.LCNF.Decl .pure) : Bool :=
  d.params.any fun p => let t := p.type.consumeMData; t.isForall || t.getAppFn.constName?.any (isClass env ·)

def copiesWhole : CoreM Bool := do
  let env ← getEnv
  return env.contains `main && (env.getModuleIdxFor? `main).isNone

def Subst.csimpActive (s : Subst) (h : Name) : Bool :=
  s.csimpCopies.contains h && !s.csimpSkip.any (·.1 == h)

def localMono? (s : Subst) (n : Name) : CoreM (Option (Compiler.LCNF.Decl .pure)) := do
  if s.csimpActive n then
    if let some c := s.csimpCopies[n]? then
      if let some d ← getMonoDecl? c then return some { d with name := n }
  getMonoDecl? n

def Subst.csimpImported (s : Subst) (n : Name) : Bool :=
  match s.csimpMade[n]? with
  | some h => s.csimpCopies[h]? != some n && s.csimpActive h
  | none => true

def instKey (a : Inst) : Array (Option (Ty × Option Lean.Expr)) := a.map (·.map fun (t, e) => (t, if t == Ty.obj then some e else none))

def instLays (a : Inst) : Inst := a.map (·.filter fun (t, e) => t != Ty.obj || !e.isForall)

def instMerge (a b : Inst) : Option Inst :=
  if a.size != b.size || instKey (instLays a) != instKey (instLays b) then none else
  (a.zip b).mapM fun (x, y) => match x, y with
    | some (.obj, e), some (.obj, e') => if e == e' then some x else none
    | some (.obj, _), none => some x
    | none, some (.obj, _) => some y
    | _, _ => some x

structure CloneCx where
  inp : ImportIn
  decls : Array Hpl.Decl
  taken : Std.HashSet Name
  env : Environment
  copy : Bool
  modes : Bool
  callbacks : Bool
  native : Bool
  rules : Bool
  skip : Array (Name × String)
  depth : Nat
  sel : Abi.Selection
  copyMax : Nat
  rb : Std.HashMap Name Name
  byName : Std.HashMap Name Hpl.Decl

def CloneCx.make (sel : Abi.Selection) (rb : Std.HashMap Name Name) (inp : ImportIn) (decls : Array Hpl.Decl) : CoreM CloneCx := do
  let taken := inp.hpl
  let c := inp.cx.cfg
  let env ← getEnv
  let copyMax := c.cloneThreshold.getD Inline.threshold
  return {
    inp, decls, taken, env, copy := c.copy, modes := c.modes, callbacks := c.copy && c.cloneArr, native := c.native, rules := c.nameRules, skip := inp.subst.cloneSkip,
    depth := c.cloneDepth.getD 1000000000, sel, copyMax, rb,
    byName := decls.foldl (fun m d => m.insert d.name d) {} }

def CloneCx.nativeLib (x : CloneCx) (exts : Std.HashMap Name ExtFn) (g : Name) : Bool :=
  Hpl.Import.nativeLib x.native x.rules g && !exts[g]?.any (·.kind matches .const ..)

def CloneCx.localFits (x : CloneCx) (hd : Hpl.Decl) (a : Inst) : Bool :=
  let hint (d : Hpl.Decl) (i : Nat) := (d.params[i]?).bind fun (_, pt) => pt.want
  let base := x.byName[x.rb.getD hd.name hd.name]?
  !a.toList.zipIdx.any fun (n?, i) => n?.isNone && (hint hd i).any (fun t => t != .obj && base.all (hint · i != some t))

abbrev Clos := Std.HashMap Name (Std.HashMap Var Lean.Expr)
abbrev Nuls := Std.HashMap Name (Std.HashMap Var Nullary)

structure CloneSt where
  tables : ImportTables
  objectTypes : Clos := {}
  nullaries : Nuls := {}
  exts : Std.HashMap Name ExtFn
  pairs : Array (Name × Name) := #[]
  layerPairs : Array (Name × Name) := #[]
  layerSeen : Std.HashSet (Name × Name) := {}
  tagLog : Array String := #[]
  why : Std.HashMap Name KeepReason := {}
  clones : Array Hpl.Decl := #[]
  next : Array Hpl.Decl := #[]
  tried : NameSet := {}
  insts : Std.HashMap Name (Array Inst) := {}
  opens : Std.HashMap (Name × Nat) (Array Bool) := {}
  made : Std.HashMap Name (Array (Option Inst × Name)) := {}
  keyed : Std.HashMap Name SpecKey := {}
  clash : Array Name := #[]
  keysTried : Std.HashMap Name Nat := {}
  used : Std.HashSet Name := {}
  localG : NameSet := {}
  manyKeys : NameSet := {}
  plainWant : NameSet := {}
  plainTried : NameSet := {}
  nulKeys : Std.HashSet (Name × Nat) := {}
  freeMade : Std.HashMap Name (Array Bool) := {}
  inferredAt : Std.HashMap Name (Array Bool) := {}
  cloParams : Std.HashMap Name (List (Var × Lean.Expr)) := {}
  papped : NameSet := {}
  out : CloneOut := {}
  required : Std.HashSet Name := {}
  calls : Graph Name := {}

def CloneSt.pair (s : CloneSt) (f g : Name) : CloneSt :=
  if s.layerSeen.contains (f, g) then s else
    { s with layerPairs := s.layerPairs.push (f, g), layerSeen := s.layerSeen.insert (f, g) }

def CloneSt.blocked (s : CloneSt) (g : Name) : Bool :=
  s.tried.contains g && !s.made.contains g && !(s.why[g]?.any fun r => r.worker || r.delayed)

def CloneSt.keep (s : CloneSt) (g : Name) (r : KeepReason) : CloneSt := { s with why := s.why.insert g r }

def CloneSt.ok (s : CloneSt) : NameSet := s.made.fold (fun s g _ => s.insert g) {}

def CloneSt.register (s : CloneSt) (g : Name) (c : Hpl.Decl) (a? : Option Inst) (free : Option (Array Bool)) (inf : Array Bool) : CloneSt :=
  { s with
    clones := s.clones.push c, next := s.next.push c, made := s.made.insert g ((s.made.getD g #[]).push (a?, c.name)),
    used := s.used.insert c.name, inferredAt := s.inferredAt.insert c.name inf,
    freeMade := match free with | some f => s.freeMade.insert c.name f | none => s.freeMade }

abbrev CloneM := ReaderT CloneCx (StateT CloneSt CoreM)

def layoutM {α : Type} (x : Layout.Inputs → Layout.State → Layout.Facts → CoreM (α × Layout.State × Layout.Facts)) : CloneM α := do
  let t := (← get).tables
  let (a, l, f) ← x (← read).inp.cx.layout t.layout t.facts
  modify fun s => { s with tables := { s.tables with layout := l, facts := f } }
  return a

def candidates (d : Hpl.Decl) (ix : CloneSites) (clo : Std.HashMap Var Lean.Expr) : CloneM (Array (Name × List Var × Bool)) := do
  let x ← read
  let candidate (g : Name) (xs : List Var) : CloneM Name := do
    unless x.callbacks && xs.any clo.contains do return g
    let some base := x.rb[g]? | return g
    let some md ← monoDecl? base | return g
    let some a ← layoutM fun i l f => instArgs? i l f ix md xs clo (callbacks := true) | return g
    return if a.hasCallback then base else g
  let mut cands : Array (Name × List Var × Bool) := #[]
  for (g0, xs) in ix.prims do
    let g := (lateInst.lookup g0).getD g0
    if (g != g0 || (← get).exts[g]?.any (·.kind matches .lean _ | .const ..)) && !(← isLocalM (unrefined x.rb g)) then
      let g ← candidate g xs
      modify (·.pair d.name g)
      if (← get).blocked g || x.nativeLib (← get).exts g || (x.rules && lateLib.contains g) then continue
      cands := cands.push (g, xs, false)
  for (_, g, xs) in ix.paps do
    if isExtern x.env g || (cFfiAttr.getParam? x.env g).isSome || (← isLocalM (unrefined x.rb g)) then continue
    modify fun s => { s.pair d.name g with papped := s.papped.insert g }
    unless (← get).blocked g || x.nativeLib (← get).exts g || (x.rules && lateLib.contains g) do cands := cands.push (g, xs, true)
  for (h, xs) in ix.calls do
    let g := x.rb.getD h h
    if (← get).blocked g then continue
    unless ← isLocalM g do continue
    let some hd := x.byName[h]? | continue
    let some md ← monoDecl? g | continue
    let some a ← layoutM fun i l f => instArgs? i l f ix md xs clo | continue
    let open_ := a.toList.zipIdx.any fun (n?, i) => n?.any (·.1 != .obj) &&
      (hd.params[i]?).any fun (_, pt) => pt.lay == .obj && pt.want.isNone
    unless open_ && x.localFits hd a do continue
    modify fun s => { s with localG := s.localG.insert g }
    modify (·.pair d.name g)
    cands := cands.push (g, xs, false)
  return cands

def addKey (ix : CloneSites) (types : Std.HashMap Var Lean.Expr) : Name × List Var × Bool → CloneM Unit
  | (g, xs, isPap) => do
    let x ← read
    let some md ← monoDecl? g | return
    let key ← layoutM fun i l f => instArgs? i l f ix md xs types (pap := isPap) (callbacks := x.callbacks)
    let sig := (← get).exts[g]?.bind (·.keys)
    let req := if x.copy && x.inp.cx.cfg.cloneArr && !isPap then sig.bind (ix.resultRequest? types · md xs) else none
    let key ← match req with
      | none => pure key
      | some req => do
        let result ← layoutM fun i l f => Layout.of i l f req.result
        let inputs ← req.args.filterMap id |>.mapM fun (_, e) => layoutM fun i l f => Layout.of i l f e
        pure (req.inst? (← get).tables.layout.adts result inputs key)
    let some a := key | modify fun s => { s with plainWant := s.plainWant.insert g }
    let s ← get
    let keys := s.insts.getD g #[]
    let nulPos := (a.toList.zip xs).any fun (n?, x) => n?.any (·.1 != .obj) && ix.nullaries.contains x
    let nulAt (i : Nat) := if nulPos then s.nulKeys.insert (g, i) else s.nulKeys
    match keys.findIdx? (instKey · == instKey a) with
    | some i => set { s with nulKeys := nulAt i }
    | none =>
      match (keys.zipIdx.toList.drop (s.keysTried.getD g 0)).findSome? (fun (b, i) => (instMerge a b).map (·, i)) with
      | some (m, i) => set { s with insts := s.insts.insert g (keys.set! i m), nulKeys := nulAt i }
      | none =>
        if keys.size >= layoutMax then set { s with manyKeys := s.manyKeys.insert g }
        else
          let lps := md.params.filter (·.type != .const ``lcVoid [])
          let opened : Array Bool := (lps.toList.zip xs).toArray.mapIdx fun i (p, x) =>
            a[i]?.all (·.isNone) && p.type.isApp && (p.type.find? (·.isConstOf ``lcAny)).isSome && ix.nullaries.contains x
          set { s with insts := s.insts.insert g (keys.push a), nulKeys := nulAt keys.size, opens := s.opens.insert (g, keys.size) opened }

structure Pick where
  d : Compiler.LCNF.Decl .pure
  limit : Option Nat
  linked : Bool
  keys : Array Inst
  todo : List (Option Nat)

def pick (g : Name) : CloneM (Option Pick) := do
  let x ← read
  let s ← get
  let again := s.tried.contains g
  let staysPrim := lateInst.any (·.2 == g) || lateLib.contains g || x.nativeLib s.exts g
  let wasLinked := s.why[g]? == some .linkedLean
  let plainDue := !s.localG.contains g && (s.plainWant.contains g || staysPrim) &&
    (wasLinked || !s.plainTried.contains g) && !(s.made.getD g #[]).any (·.1.isNone)
  if again && (s.blocked g || (s.keysTried.getD g 0 >= (s.insts.getD g #[]).size && !plainDue)) then return none
  set { s with tried := s.tried.insert g }
  let keep (r : KeepReason) : CloneM (Option Pick) := do modify (·.keep g r); return none
  if let some (_, r) := x.skip.find? (·.1 == g) then return ← keep (.skipped r)
  if x.nativeLib s.exts g && hplOwnLib g then return ← keep .native
  if x.rb.contains g then return ← keep .refinedElsewhere
  unless x.copy do return ← keep .disabled
  if (Compiler.getImplementedBy? x.env g).isSome then return ← keep .implementedBy
  let some d ← monoDecl? g | keep .noLcnf
  let specialized := s.insts.contains g || higherOrder x.env d
  let papped := s.papped.contains g
  let cfg := x.inp.cx.cfg
  let copy := x.sel.copyKeys.contains g.toString
  let same := x.sel.same.contains g.toString
  let needsBody := specialized || staysPrim || s.required.contains g || (papped && same)
  if again && s.why[g]?.any (·.delayed) && !needsBody && !(wasLinked && papped) then return none
  let offer ← match s.exts[g]? with
    | some e => layoutM fun _ l f => compatibleRecord? x.inp.cx x.sel x.rb l f e false
    | none => pure none
  let mut limit := none
  if let some w := offer then
    if copy then
      if !specialized && !papped then limit := some x.copyMax
    else if cfg.cloneThreshold.isSome then limit := cfg.cloneThreshold
    else if !needsBody && (!cfg.inline || !w.preferSource) && (same || !x.sel.index.foreignLayouts.contains w.module) then
      return ← keep .compiledUpstream
  let keys := s.insts.getD g #[]
  let todo := if keys.isEmpty then (if (again && !plainDue) || s.localG.contains g then [] else [none]) else
    ((List.range keys.size).drop (s.keysTried.getD g 0)).map some ++ (if plainDue then [none] else [])
  modify fun s => { s with keysTried := s.keysTried.insert g keys.size }
  let linked := x.sel.leanEntry?.any fun entry =>
    !needsBody && !papped && !copy && !d.inlineable && !s.localG.contains g &&
    !same && !x.sel.workers.contains g.toString && !x.sel.shapes.contains g &&
    s.exts[g]?.any (·.kind matches .lean _) && entry g
  return some { d, limit, linked, keys, todo }

private def checkInst (g : Name) (fixed : Array (Option Lean.Expr)) : LeanM Unit := do
  let some (ps, r) ← signatureKeys? g fixed.size | return
  unless ps.any (·.hasVar) do return
  let args ← (ps.zip fixed.toList).mapM fun (p, s) => do
    let some t := s | return none
    if !p.hasVar || Shape.erasedValue t then return none
    return some (← runtimeKey t)
  unless (Ty.Lean.substitution? ps r args none true).isSome do
    throw (.cannot (toString g) m!"inconsistent clone arguments {repr args} for {repr ps}")

def instImportE (inp : ImportIn) (t : ImportTables) (d : Compiler.LCNF.Decl .pure) (cname : Name) (a : Inst) (opened : Array Bool) (free : Bool) :
    CoreM (Except Exception (Hpl.Decl × Array ExtFn × Inst) × ImportTables) := do
  let lps := d.params.filter (·.type != .const ``lcVoid [])
  let fixed := d.params.map fun p => match lps.zipIdx.find? (·.1.fvarId == p.fvarId) with
    | some (_, i) => match a[i]? with
      | some (some (_, e)) => some e
      | _ => if free || opened[i]?.getD false then none else some p.type
    | none => some p.type
  let prepared ← try
      checkInst d.name fixed
      let types ← MapLoop.standaloneKeys d monoDecl?
      let shared ← sharedKeys d types
      let (sh, rs) ← Shape.infer #[d] #[] (fixed := ({} : Std.HashMap Name (Array (Option Lean.Expr))).insert d.name fixed)
        (shared := .ofList [(d.name, shared)]) (templates := ← shapeTemplates #[d])
      pure (Except.ok (types, shared, sh, rs))
    catch e => pure (Except.error e)
  match prepared with
  | .error e => return (.error e, t)
  | .ok (types, shared, sh, rs) =>
    let pinned := lps.zipIdx.filterMap fun (p, i) =>
      if free && (a[i]?.all (·.isNone)) && !(opened[i]?.getD false) then some p.fvarId else none
    let shd := pinned.foldl (·.erase ·) (sh.getD d.name {})
    match ← importDeclE inp t d (refine := shd) (rret := rs[d.name]?) (name := cname) (types := types) (shared := shared) (made := [(d.name, .lib)]) with
    | (.error e, t) => return (.error e, t)
    | (.ok (c, _, es), t) =>
      let a := a.mapIdx fun i n? => if n?.isSome || !(opened[i]?.getD false) then n? else
        match c.params[i]?, lps[i]? with
        | some (_, xt), some p => match xt.want, shd[p.fvarId]? with
          | some t, some e => some (t, e)
          | _, _ => none
        | _, _ => none
      return (.ok (c, es, a), t)

def instImport (inp : ImportIn) (t : ImportTables) (d : Compiler.LCNF.Decl .pure) (cname : Name) (a : Inst) (opened : Array Bool) (free : Bool) :
    CoreM ((Hpl.Decl × Array ExtFn × Inst) × ImportTables) := do
  match ← instImportE inp t d cname a opened free with
  | (.ok r, t) => pure (r, t)
  | (.error e, _) => throw e

def recOk (rb : Std.HashMap Name Name) (g : Name) (c : Hpl.Decl) (a : Inst) : Bool :=
  let cws := ownLays c
  let keys := Thunk.mk fun _ => c.keyMap
  !(primCalls c.body ++ callSites c.body).any fun (h, xs) => rb.getD h h == g &&
    !(a.size == xs.length && (a.toList.zip xs).zipIdx.all fun ((n?, x), i) => n?.all fun (t, e) =>
      if t == .obj then recObjectFits c cws keys i x e else cws[x]? == some t)

structure CloneImport where
  c : Hpl.Decl
  es : Array ExtFn
  a? : Option Inst
  fr : Bool
  inf : Array Bool
  key : Option SpecInst
  recorded : Option Inst

private def cloneImportSteps (x : CloneCx) (t : ImportTables) (g : Name) (d : Compiler.LCNF.Decl .pure) (cname : Name)
    (a? : Option Inst) (opened : Array Bool) (free : Bool) : CoreM (Except Exception CloneImport × ImportTables) := do
  match a? with
  | none =>
    let (r, t) ← importDeclE x.inp t d (name := cname) (made := [(g, .lib)])
    return (r.map fun (c, _, es) => { c, es, a? := none, fr := false, inf := #[], key := none, recorded := none }, t)
  | some a =>
    let imp (t : ImportTables) (a : Inst) (opened : Array Bool) (free : Bool) :
        CoreM (Except Exception ((Hpl.Decl × Array ExtFn × Inst) × SpecInst) × ImportTables) := do
      let (r, t) ← instImportE x.inp t d cname a opened free
      return (r.map fun res => (res, { args := res.2.2, opened, free }), t)
    let plain (t : ImportTables) (opened : Array Bool) :
        CoreM (Except Exception ((Hpl.Decl × Array ExtFn × Inst) × Bool × SpecInst) × ImportTables) := do
      let (r, t) ← imp t a opened false
      return (r.map fun (res, i) => (res, false, i), t)
    let inst (t : ImportTables) (opened : Array Bool) :
        CoreM (Except Exception ((Hpl.Decl × Array ExtFn × Inst) × Bool × SpecInst) × ImportTables) := do
      if !free then return ← plain t opened
      match ← imp t a opened true with
      | (.ok (res@(c, _, a'), i), t) => if recOk x.rb g c a' then return (.ok (res, true, i), t) else plain t opened
      | (.error _, t) => plain t opened
    match ← inst t opened with
    | (.error e, t) => return (.error e, t)
    | (.ok first, t) =>
      let ((c, _, a'), _, _) := first
      let redo := opened.any id && (!recOk x.rb g c a' ||
        (a.toList.zip a'.toList).any fun (n?, m?) => n?.isNone && m?.any (!·.1 matches .adt _ | .arr _))
      match ← (if redo then inst t #[] else pure (.ok first, t)) with
      | (.error e, t) => return (.error e, t)
      | (.ok ((c, es, a'), fr, i), t) =>
        if x.callbacks && a'.hasCallback && !recOk x.rb g c a' then
          let closures := a'.map (·.filter fun (t, e) => t == .obj && e.isForall)
          match ← imp t closures #[] false with
          | (.error e, t) => return (.error e, t)
          | (.ok ((c, es, args), i), t) =>
            return (.ok { c, es, a? := some args, fr := false, inf := #[], key := some i, recorded := some a' }, t)
        else
          let inf := (a.zip a').map fun (n?, m?) => n?.isNone && m?.isSome
          return (.ok { c, es, a? := some a', fr, inf, key := some i, recorded := some a' }, t)

private def cloneImport (x : CloneCx) (t : ImportTables) (g : Name) (d : Compiler.LCNF.Decl .pure) (cname : Name)
    (a? : Option Inst) (opened : Array Bool) (free : Bool) : CoreM (Except Exception CloneImport × ImportTables) := do
  match ← cloneImportSteps x t g d cname a? opened free with
  | (.ok c, t') => return (.ok c, t')
  | (.error e, _) => return (.error e, t)

private def scalarLiteral (d : Hpl.Decl) : Bool :=
  d.ret.want.any (fun t => (t matches .struct ..) && !t.holds) &&
    !d.body.any fun
      | .let _ _ _ (.lit _) _ | .let _ _ _ (.ctor _ 0 _ _ _) _ | .ret _ => false
      | _ => catchall% true

private def boundedEntry (adts : Std.HashMap Ty.Key AdtInfo) (d : Hpl.Decl) : Bool :=
  let bounded (t : Place.TL) := Rep.imageCostOf adts (t.hint.getD t.lay) == .bounded
  bounded d.ret && d.formals.all (bounded ·.tl)

def cloneAt (g : Name) (p : Pick) (k? : Option Nat) (todo : List (Option Nat)) : CloneM (List (Option Nat)) := do
  let x ← read
  if k?.isNone then modify fun s => { s with plainTried := s.plainTried.insert g }
  let cname := Made.lib.name g
  let d := p.d
  let s ← get
  let opened := s.opens.getD (g, k?.getD 0) #[]
  let free := !s.nulKeys.contains (g, k?.getD 0)
  let (r, t) ← cloneImport x s.tables g d cname (k?.bind (p.keys[·]?)) opened free
  modify fun s => { s with tables := t }
  match r with
  | .error e =>
    let msg := (← e.toMessageData.toString).replace "\n" " "
    modify (·.keep g (.failed (match Hpl.Fail.of? e with
      | some (.cannot fn w) => if fn == toString g then w.replace "\n" " " else msg
      | _ => msg)))
    return todo
  | .ok ci =>
    let c := ci.c
    let es := ci.es
    let a? := ci.a?
    let fr := ci.fr
    let inf := ci.inf
    let key := ci.key
    if let (some k, some a') := (k?, ci.recorded) then
      modify fun s => { s with insts := s.insts.insert g ((s.insts.getD g #[]).set! k a') }
    let sk : SpecKey := { head := g, inst := key }
    let name := sk.name .lib
    if let some k0 := (← get).keyed[name]? then
      if k0 != sk then modify fun s => { s with clash := s.clash.push name }
      return todo
    if (← get).used.contains name then
      modify fun s => { s with clash := s.clash.push name }
      return todo
    let c := { c with name }
    if let some a := a? then
      if !recOk x.rb g c a then
        let s ← get
        let more := !(s.localG.contains g || (s.made.getD g #[]).any (·.1.isNone) || todo.contains none)
        set (s.keep g (.recLayout (recWhy c a)))
        return if more then todo ++ [none] else todo
    if p.linked && !c.keepsCode x.modes && !c.fused && Inline.bodyCost c.body > Inline.threshold &&
        boundedEntry t.layout.adts c then
      modify (·.keep g .linkedLean)
      return todo
    if let some lim := p.limit then
      let nodes := Code.nodeCount c.body
      if nodes > lim then
        let required ← match x.callbacks, a? with
          | true, some a => layoutM fun i l f => unboundedCallback i l f d a
          | _, _ => pure false
        unless required do
          modify (·.keep g (.interfaceRecord nodes lim))
          return todo
    let mut c := { c with internal := true }
    if c.params.isEmpty && c.ret.lay == .obj then
      if hasInitAttr x.env (redArgSrc x.env g) then
        modify (·.keep g .initDecl)
        return todo
      let blocked := (prims c.body).find? (blocksHoist x.env)
      if (Lean.IR.findEnvDecl x.env g).all (·.params.isEmpty) then
        if let some h := blocked then
          modify (·.keep g (.initCalls h))
          return todo
      if !effectfulFn x.env g && blocked.isNone then
        c := { c with once := !scalarLiteral c }
    if let some a := a? then
      modify fun s => { s with cloParams := s.cloParams.insert c.name ((a.toList.zip c.params).filterMap fun (n?, x, _) => match n? with
        | some (.obj, e) => if e.isForall then some (x, e) else none
        | _ => none) }
    let free := if fr then some (((k?.bind (p.keys[·]?)).map (·.map (·.any (·.1 != .obj)))).getD #[]) else none
    match mergeExts name (← get).exts es with
    | .ok exts => modify fun s => { (s.register g c a? free inf) with exts, keyed := s.keyed.insert name sk }
    | .error e => e.throw
    return todo

def CloneSites.closures (rb : Std.HashMap Name Name) (ix : CloneSites) (d : Hpl.Decl) (known : List (Var × Lean.Expr)) : CoreM (Std.HashMap Var Lean.Expr) := do
  let mut m := {}
  if let some md ← getMonoDecl? (unrefined rb d.name) then
    let lps := md.params.toList.filter (·.type != .const ``lcVoid [])
    if lps.length == d.params.length then
      for (p, x, _) in lps.zip d.params do
        let t := p.type.consumeMData
        if t.isForall && (t.find? (·.isConstOf ``lcAny)).isNone then m := m.insert x t
  for (x, g, xs) in ix.paps do
    if let some md ← monoDecl? (unrefined rb g) then
      let t := Shape.resultType xs.length md.type
      if t.isForall then m := m.insert x t
  return known.foldl (fun m (x, e) => m.insert x e) m

private def bodyDemand (x : CloneCx) (d : Hpl.Decl) (ix : CloneSites) (required : Std.HashSet Name)
    (calls : Graph Name) (roots : List Name) : Graph Name × List Name :=
  let f := d.origin
  let refs := ix.calls.toList.map (·.1) ++ ix.prims.toList.map (·.1) ++ ix.paps.toList.map (·.2.1)
  let refs := refs.map fun g => x.rb.getD g g
  let calls := calls.insert f (refs ++ calls.getD f [])
  let root := d.noAlloc || d.nonblocking || d.fused || (x.modes && d.moded) || (Par.spec? f).isSome
  (calls, if required.contains f then refs ++ roots else if root then f :: roots else roots)

def layerStep (layer : Array Hpl.Decl) : CloneM (Array Hpl.Decl) := do
  modify fun s => { s with layerPairs := #[], layerSeen := {}, next := #[] }
  let x ← read
  let required := (← get).required
  let mut calls := (← get).calls
  let mut roots := []
  let track := x.sel.leanEntry?.isSome || x.inp.cx.cfg.cloneThreshold.isNone && !(x.sel.same.isEmpty && x.sel.workers.isEmpty)
  for d in layer do
    let ix := CloneSites.of d
    if track then (calls, roots) := bodyDemand x d ix required calls roots
    let clo ← ix.closures x.rb d ((← get).cloParams.getD d.name [])
    let exts := (← get).exts
    let types := if x.copy && x.inp.cx.cfg.cloneArr then ix.objectTypes exts clo else clo
    modify fun s => { s with objectTypes := s.objectTypes.insert d.name types, nullaries := s.nullaries.insert d.name ix.nullaries }
    for cand in ← candidates d ix clo do addKey ix types cand
  let fresh := (Graph.visit calls (roots.map (·, ())) required.contains).2
  let why := (← get).why
  let revisit := fresh.filter fun g => why[g]?.any (·.delayed)
  modify fun s => { s with pairs := s.pairs ++ s.layerPairs, calls, required := fresh.foldl (·.insert ·) required }
  let mut seen : Std.HashSet Name := {}
  for g in (← get).layerPairs.map (·.2) ++ revisit do
    if seen.contains g then continue
    seen := seen.insert g
    let some p ← pick g | continue
    let mut todo := p.todo
    while !todo.isEmpty do
      let k? := todo.head!
      todo ← cloneAt g p k? todo.tail
  return (← get).next

def lastPairs (layer : Array Hpl.Decl) : CloneM Unit := do
  let x ← read
  if !layer.isEmpty then
    let mut seen := Std.HashSet.ofArray (← get).pairs
    for d in layer do
      for g in prims d.body do
        if ((← get).exts[g]?.any (·.kind matches .lean _ | .const ..)) && !(← isLocalM (unrefined x.rb g)) && !seen.contains (d.name, g) then
          seen := seen.insert (d.name, g)
          modify fun s => { s with pairs := s.pairs.push (d.name, g) }
      for g in papCalls d.body do
        if isExtern x.env g || (cFfiAttr.getParam? x.env g).isSome || (← isLocalM (unrefined x.rb g)) || seen.contains (d.name, g) then continue
        seen := seen.insert (d.name, g)
        modify fun s => { s with pairs := s.pairs.push (d.name, g) }
  for (_, g) in (← get).pairs do
    unless (← get).tried.contains g do modify fun s => s.keep g (if x.nativeLib s.exts g then .native else .depth x.depth)

def argFits (clos : Clos) (nulsOf : Nuls) (d : Hpl.Decl) (ws : Std.HashMap Var Ty) (nul : Std.HashMap Var Nullary) (n? : Option (Ty × Lean.Expr)) (x : Var)
    (strict : Bool := false) (inferred : Bool := false) : Bool :=
  n?.all fun (t, e) => if t == .obj then
    (e.isForall || !ws.contains x) && ((clos.getD d.name {})[x]?) == some e
  else
    !(strict && (nulsOf.getD d.name {}).contains x) && match ws[x]? with
    | some u => u == t || (inferred && nul.contains x && u matches .arr _ && t matches .arr _)
    | none => inferred && (match nul[x]? with | some .ctor => (t matches .adt _) | some .arr => (t matches .arr _) | none => false)

def fitsKey (clos : Clos) (nulsOf : Nuls) (d : Hpl.Decl) (ws : Std.HashMap Var Ty) (nul : Std.HashMap Var Nullary) (a : Inst) (xs : List Var)
    (strict inferred : Array Bool) : Bool :=
  a.size == xs.length && (a.toList.zip xs).zipIdx.all fun ((n?, x), i) => argFits clos nulsOf d ws nul n? x (strict[i]?.getD false) (inferred[i]?.getD false)

def copyFor (s : CloneSt) (clos : Clos) (nulsOf : Nuls) (d : Hpl.Decl) (ws : Std.HashMap Var Ty) (nul : Std.HashMap Var Nullary) (g : Name) (xs : List Var) :
    Option (Option Inst × Name) :=
  let cs := s.made.getD g #[]
  let width (a? : Option Inst) := (a?.map fun a => (a.filter (·.isSome)).size).getD 0
  (cs.foldl (init := none) fun b (a?, n) => if !a?.any (fitsKey clos nulsOf d ws nul · xs (s.freeMade.getD n #[]) (s.inferredAt.getD n #[])) then b else
    match b with
    | some (b?, _) => if width a? > width b? then some (a?, n) else b
    | none => some (a?, n)) <|> cs.find? (·.1.isNone)

def redirectAll : CloneM (Array Hpl.Decl) := do
  let x ← read
  let s ← get
  let rb := x.rb
  let mut clos := s.objectTypes
  let mut nulsOf := s.nullaries
  for d in x.decls ++ s.clones do
    unless clos.contains d.name do
      let ix := CloneSites.of d
      let clo ← ix.closures rb d (s.cloParams.getD d.name [])
      clos := clos.insert d.name (if x.copy && x.inp.cx.cfg.cloneArr then ix.objectTypes s.exts clo else clo)
      nulsOf := nulsOf.insert d.name ix.nullaries
  let copyFor := copyFor s clos nulsOf
  let importedCopy (d : Hpl.Decl) (ws : Std.HashMap Var Ty) (g : Name) (xs : List Var) := do
    let base := rb.getD g g
    let (a?, n) ← copyFor d ws {} base xs
    guard (base == g || (x.callbacks && a?.any Inst.hasCallback))
    return (a?, n)
  let localCopy (d : Hpl.Decl) (ws : Std.HashMap Var Ty) (nul : Std.HashMap Var Nullary) (h : Name) (xs : List Var) :=
    let g := rb.getD h h
    if !s.localG.contains g then none else do
      let hd ← x.byName[h]?
      let (a?, n) ← copyFor d ws nul g xs
      let a ← a?
      if x.localFits hd a then some (a, n) else none
  let nilHints (d : Hpl.Decl) : Hpl.Decl := Id.run do
    let nul := nulsOf.getD d.name {}
    if nul.isEmpty then return d
    let mut ws := ownLays d
    let mut added : Std.HashMap Var Ty := {}
    for (g, xs, h?) in (primCalls d.body).map (fun (g, xs) => (g, xs, none)) ++ (callSites d.body).map (fun (h, xs) => (h, xs, some h)) do
      let a? : Option Inst := match h? with
        | some h => (localCopy d ws nul h xs).map fun ((a : Inst), (_ : Name)) => a
        | none => match copyFor d ws nul g xs with
          | some (some a, _) => some a
          | _ => none
      let some a := a? | continue
      for (n?, x) in a.toList.zip xs do
        if let some (t, _) := n? then
          let re := (ws[x]?).any fun u => u != t && nul.contains x && u matches .arr _ && t matches .arr _
          if t != .obj && ((ws[x]?).isNone || re) then
            ws := ws.insert x t; added := added.insert x t
    return CopyHints.apply { writes := added } d
  let papTo (d : Hpl.Decl) (ws : Std.HashMap Var Ty) (g : Name) (xs : List Var) : Option Name :=
    if !s.papped.contains g then none else
    ((s.made.getD g #[]).find? fun (a?, n) => a?.all fun a => xs.length < a.size && (a.toList.drop xs.length).all (·.isNone) &&
      (a.toList.zip xs).zipIdx.all fun ((n?, x), i) => argFits clos nulsOf d ws {} n? x ((s.freeMade.getD n #[])[i]?.getD false)).map (·.2)
  let redirect (d : Hpl.Decl) :=
    let ws := ownLays d
    let body := mapPrims (fun g xs => if x.nativeLib s.exts g || (x.rules && lateLib.contains g) || lateInst.any (·.1 == g) then none else
      (importedCopy d ws g (xs.map (·.var))).bind fun (a?, n) => if a?.isNone && lateInst.any (·.2 == g) then none else some (.call n xs)) d.body
    let body := mapCalls (fun h xs => (localCopy d ws {} h (xs.map (·.var))).map fun (_, n) => .call n xs) body
    { d with body := mapPaps (papTo d ws) body }
  return retsFromCopies (s.clones.foldl (·.insert ·.name) {}) ((x.decls ++ s.clones).map (redirect ∘ nilHints))

def report (out : Array Hpl.Decl) : CloneM Unit := do
  let x ← read
  let s ← get
  let ok := s.ok
  let lean : Std.HashSet (Name × Name) := out.foldl (init := {}) fun t d =>
    (prims d.body ++ (callSites d.body).map (fun (h, (_ : List Var)) => x.rb.getD h h)).foldl (fun t g =>
      if s.insts.contains g && ok.contains g && !lateInst.any (·.1 == g) then t.insert (d.name, g) else t) t
  let keyShow (a : Inst) :=
    ", ".intercalate (a.toList.filterMap (·.map fun ((t : Ty), e) => if t != Ty.obj then t.show else if e.isForall then s!"a closure {e}" else toString e))
  let names (g : Name) := ", ".intercalate ((s.made.getD g #[]).toList.map (toString ·.2))
  let recs := s.pairs.map fun (f, g) =>
    s!"clone\t{f}\t{g}\t" ++ if lean.contains (f, g) then
        s!"kept\tpasses Lean's layout; {names g} takes {" | ".intercalate ((s.made.getD g #[]).toList.filterMap (·.1.map keyShow))}" ++
          (if s.manyKeys.contains g then s!" (called with more than {layoutMax} layouts)" else "")
      else if ok.contains g then s!"cloned\tcalls {names g}" else s!"kept\t{(s.why.getD g .unknown).text}"
  let cloneLog := (if x.copy then (recs ++ s.tagLog).qsort (· < ·) else #[], ok.toArray)
  let libCopies : Std.HashMap Name Name := if x.rules then lateLib.foldl (fun m g => match (s.made.getD g #[])[0]? with
    | some (_, c) => m.insert g c
    | none => m) {} else {}
  let plainOf (g : Name) : Option Name := ((s.made.getD g #[]).find? (·.1.all (·.all Option.isNone))).map (·.2)
  let exts := s.exts.fold (init := s.exts) fun m n e => match e.kind with
    | .lean _ | .const .. => match plainOf ((lateInst.lookup n).getD n) with
      | some c => m.insert n { e with copy := some c }
      | none => m
    | .standard _ | .inline _ | .hpl .. | .static .. | .cffi .. => m
  modify fun s => { s with exts }
  let lateInstCopies : Std.HashMap Name (Array (Name × Array (Option Ty))) := lateInst.foldl (init := {}) fun m (n, g) =>
    match (s.made.getD g #[]).filterMap fun (a?, c) => a?.map fun a => (c, a.map (·.map (·.1))) with
    | #[] => m
    | cs => m.insert n cs
  let mut kept : Std.HashMap Name KeepReason := {}
  for (f, g) in s.pairs do
    if kept.contains g then continue
    if lean.contains (f, g) then kept := kept.insert g .leanLayout
    else if ok.contains g then continue
    else
      let r := s.why.getD g .unknown
      unless r.worker do kept := kept.insert g r
  let mut abi := #[]
  for (f, g) in s.pairs do
    if ok.contains g || x.nativeLib s.exts g then continue
    if let some t ← layoutM fun i l fa => arrSig? i x.rb l fa g then abi := abi.push s!"abi.convert\t{f}\t{g}\t{t.show}\tno copy: {(s.why.getD g .unknown).text}"
  modify fun s => { s with out := {
    log := cloneLog, kept := kept.toArray.qsort (fun a b => a.1.toString < b.1.toString), abi := abi.qsort (· < ·),
    lateCopies := libCopies, lateInstCopies } }

namespace TagResult

open Std (HashMap HashSet)

structure Flow where
  links : Graph Var := {}
  joins : HashMap JoinId (List Var) := {}
  calls : HashMap Var Name := {}
  scrutinees : HashSet Var := {}
  returned : List Var := []
  full : HashSet Var := {}
  deriving Inhabited

def Flow.link (s : Flow) (x : Var) (a : Operand) : Flow :=
  if a.cast.isSome then { s with full := (s.full.insert x).insert a.var } else
  let links := s.links.insert x (a.var :: s.links.getD x [])
  { s with links := links.insert a.var (x :: links.getD a.var []) }

def flow (targets : HashMap Name Hpl.Decl) (imports : HashMap Name Name) (d : Hpl.Decl) : Flow :=
  d.body.fold (fun s c => match c with
    | .let x t ct e _ =>
      let s := if ct || t.lay != .obj then { s with full := s.full.insert x } else s
      match e with
      | .var a => s.link x a
      | _ =>
        let s := { s with full := e.vars.foldl (·.insert ·) s.full }
        let target := match e with
          | .call g _ => some g
          | .prim g _ => imports[g]?
          | _ => catchall% none
        match target.bind (targets[·]?) with
        | some f => if f.ret.key == t.key then { s with calls := s.calls.insert x f.name } else { s with full := s.full.insert x }
        | none => if e matches .ctor .. then s else { s with full := s.full.insert x }
    | .jp j ps _ _ _ => { s with joins := s.joins.insert j (ps.map (·.1)) }
    | .jmp j xs => ((s.joins.getD j []).zip xs).foldl (fun s (x, a) => s.link x a) s
    | .cases a .. => if a.cast.isSome then { s with full := s.full.insert a.var } else { s with scrutinees := s.scrutinees.insert a.var }
    | .ret a => { s with full := if a.cast.isSome then s.full.insert a.var else s.full, returned := a.var :: s.returned }
    | .inc x .. | .dec x .. => { s with full := s.full.insert x }
    | .unreachable => s) ({ full := .ofList (d.params.map (·.1)) } : Flow)

structure Plan where
  decl : Hpl.Decl
  uses : Flow
  result : HashSet Var
  deriving Inhabited

def Plan.dependencies (p : Plan) (xs : HashSet Var) : List Name :=
  xs.toList.filterMap (p.uses.calls[·]?)

def Plan.rewrite (p : Plan) (tags : HashMap Name Name) (xs : HashSet Var) : Hpl.Decl :=
  let d := p.decl
  let body := d.body.map {
    bind := fun x t ct e k =>
      if !xs.contains x then .let x t ct e k else
      let e := match e with
        | .ctor i .. => Hpl.Expr.lit (.int .u64 i)
        | .call _ as | .prim _ as => .call tags[p.uses.calls[x]!]! as
        | _ => catchall% e
      .let x .u64 false e k
    jp := fun j ps jc b k => .jp j (ps.map fun (x, t) => (x, if xs.contains x then .u64 else t)) jc b k }
  { d with body, shapes := d.shapes.filter (!xs.contains ·.1) }

def compatible (e : ExtFn) (d : Hpl.Decl) : Bool :=
  e.keys == some d.keySig && e.ret == d.ret.lay && e.params.length == d.params.length &&
    (e.params.zip d.formals).all fun (p, q) => p.ty.sameRep q.tl.lay && p.borrow == q.borrowed

def plan (targets : HashMap Name Hpl.Decl) (imports : HashMap Name Name) (d : Hpl.Decl) : Option Plan := do
  let worker := targets.contains d.name
  guard (worker || d.body.any fun
    | .let _ _ _ (.call g _) _ => targets.contains g
    | .let _ _ _ (.prim g _) _ => imports.contains g
    | _ => catchall% false)
  let (body, live) := d.body.dce fun _ e => e matches .proj .. | .var _
  let d := { d with body, shapes := d.shapes.filter (live.contains ·.1) }
  let uses := flow targets imports d
  let result := Graph.reach uses.links uses.returned
  return { decl := d, uses, result }

def specialize (ds : Array Hpl.Decl) : CloneM (Array Hpl.Decl) := do
  let x ← read
  let s ← get
  let adts := s.tables.layout.adts
  let limit := layoutMax * min x.copyMax Inline.threshold
  let mut targets : HashMap Name Hpl.Decl := {}
  for d in ds do
    let some t@(.sum _) := d.ret.want | continue
    if t.holdsArr adts && d.ret.key.explicit && d.ret.lay == .obj && !d.once && !d.entry && !d.cinline &&
        !(x.modes && d.moded) && !d.noAlloc && !d.nonblocking && d.body.nodeCount ≤ limit then
      targets := targets.insert d.name d
  if targets.isEmpty then return ds
  let mut imports : HashMap Name Name := {}
  for (h, g) in x.rb do
    let some e := s.exts[h]? | continue
    let some (_, n) := (s.made.getD g #[]).find? (·.1.isNone) | continue
    let some d := targets[n]? | continue
    if compatible e d then imports := imports.insert h n
  let mut plans : HashMap Name Plan := {}
  let mut deps : Graph Name := {}
  for d in ds do
    let some p := plan targets imports d | continue
    plans := plans.insert d.name p
    if targets.contains d.name && !p.result.isEmpty && !p.result.toList.any p.uses.full.contains then
      deps := deps.insert d.name (p.dependencies p.result)
  let mut sites : HashMap Name (HashSet Var) := {}
  let mut tags : HashMap Name Name := {}
  let mut taken := ds.foldl (·.insert ·.name) x.taken
  for d in ds do
    let some p := plans[d.name]? | continue
    let mut seen := p.result
    let mut narrow : HashSet Var := {}
    for v in p.uses.calls.keys do
      if seen.contains v then continue
      let component := (Graph.reach p.uses.links [v]).toList
      seen := component.foldl (·.insert ·) seen
      if component.any p.uses.full.contains || !component.any p.uses.scrutinees.contains then continue
      let needed := (Graph.reach deps (component.filterMap (p.uses.calls[·]?)) tags.contains).toList
      unless needed.all deps.contains do continue
      let cost := needed.foldl (fun n g => n + targets[g]!.body.nodeCount) 0
      if cost > limit then continue
      for g in needed do
        let (n, used) := Fresh.take taken (Made.ctorTag.name g)
        taken := used
        tags := tags.insert g n
      narrow := component.foldl (·.insert ·) narrow
    unless narrow.isEmpty do sites := sites.insert d.name narrow
  if tags.isEmpty then return ds
  let mut out := #[]
  let mut copies := #[]
  let mut replaced : HashSet (Name × Name) := {}
  let mut tagLog := #[]
  for d in ds do
    let xs := sites.getD d.name {}
    if xs.isEmpty then out := out.push d
    else
      let p := plans[d.name]!
      let q := p.rewrite tags xs
      out := out.push q
      let kept := prims q.body ++ papCalls q.body
      for (v, _, _, e) in p.decl.body.letList do
        let some g := p.uses.calls[v]? | continue
        unless xs.contains v do continue
        if let .prim h _ := e then
          unless kept.contains h do replaced := replaced.insert (d.name, h)
        tagLog := tagLog.push s!"clone\t{d.name}\t{g}\tcloned\ttag result x_{v} calls {tags[g]!}"
    if let some name := tags[d.name]? then
      let p := plans[d.name]!
      let c := p.rewrite tags (p.result.fold (·.insert ·) xs)
      copies := copies.push { c with name, made := (d.name, .ctorTag) :: d.made, internal := true, ret := .u64, retHead := ``UInt64 }
  modify fun s => { s with pairs := s.pairs.filter (!replaced.contains ·), tagLog }
  return out ++ copies

end TagResult

def cloneRun : CloneM (Array Hpl.Decl) := do
  let x ← read
  let mut layer := x.decls
  for _ in [0:x.depth] do
    layer ← layerStep layer
    if layer.isEmpty then break
  lastPairs layer
  let out ← redirectAll
  let out ← if x.copy then TagResult.specialize out else pure out
  report out
  return out

def cloneLib (sel : Abi.Selection) (rb : Std.HashMap Name Name) (inp : ImportIn) (t : ImportTables) (decls : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables × CloneOut) := do
  let x ← CloneCx.make sel rb inp decls
  let (out, s) ← (cloneRun.run x).run { exts, used := x.taken, tables := t }
  unless s.clash.isEmpty do
    throwError s!"leaner: library copies with different specialisation keys share a name: {s.clash.toList}"
  return (out, s.exts, s.tables, s.out)

end Hpl.Import
