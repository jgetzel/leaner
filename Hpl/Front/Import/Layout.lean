module

import Leaner.Annot.Ext
public import Hpl.Base.Options
import Hpl.Front.LeanWf
import Hpl.Front.Shape
import Lean.Compiler.LCNF.MonoTypes
import Lean.Structure
public import Hpl.Front.IR.Decl
public import Hpl.Front.Import.Ty
import Hpl.Front.Import.Lty
import Hpl.Front.Rep
public import Hpl.Front.Layout.Of
public import Gear.Layout
import Std.Data.HashMap.AdditionalOperations

open Leaner

public section

open Lean Compiler.LCNF

namespace Hpl.Import


def keyOf? (t : Lean.Expr) : Option Ty.Key :=
  (leanTypeOf? t).bind fun lt => if lt.render == toString t then some (.lean lt) else none

structure Layout.Inputs where
  pol : Hpl.Options.LayoutPolicy
  tgt : Gear.Layout.Data
  unboxed : Name → Bool
  cAbi : Name → Bool

namespace Layout

inductive Err where
  | need (q : Query)
  | fail (e : Exception)

inductive Ask where
  | ty (t : Lean.Expr) (depth : Nat)
  | tuple (t : Lean.Expr)

def cArrays (exts : List ExtFn) (callbacks : List Callback) : List Ty :=
  exts.flatMap (fun e => match e.kind with
      | .cffi _ _ args _ _ => args.filterMap fun | .arr _ t _ _ => some t | _ => none
      | _ => []) ++
    callbacks.flatMap (·.args.filterMap fun | .arr _ t _ _ => some t | _ => none)

def planarWhy? (cArr : List Ty) : Ty → Option String
  | t@(.struct ..) =>
    let ls := t.leaves
    if t.cAbi?.isSome then some "@[c_layout]: C sees the element layout"
    else if cArr.contains t then some "passed to C as a pointer"
    else if !ls.all Ty.isScalar then some "a field is not a scalar"
    else if ls.length < 2 then some "fewer than two scalar fields"
    else none
  | _ => some "not a struct"

def binders : Lean.Expr → List (String × Lean.Expr)
  | .forallE n d b _ => (n.eraseMacroScopes.toString, d) :: binders b
  | .mdata _ b => binders b
  | _ => []


def Inputs.ctx (i : Inputs) (f : Facts) : Hpl.Layout.Ctx :=
  { tgt := i.tgt, pol := { flags := i.pol }, decls := .ofFacts f i.unboxed i.cAbi }

private def entryIn (cx : Hpl.Layout.Ctx) (s : State) (a : Ask) : Except Err Hpl.Layout.Entry × State :=
  let query : Hpl.Layout.OfM Hpl.Layout.Entry := match a with
    | .ty t _ => Hpl.Layout.Of.query t
    | .tuple t => do return { lay := ← Hpl.Layout.Of.tuple t }
  let (r, lay) := query.runIn cx s.lay
  match r with
  | .ok l => (.ok l, { s with lay })
  | .error (.need q) => (.error (.need q), s)
  | .error (.fail msg) => (.error (.fail (.error .missing m!"{msg}")), s)

private def placement (result : Except Err Hpl.Layout.Entry × State) := (result.1.map (·.lay), result.2)

def decide (i : Inputs) (f : Facts) (s : State) (a : Ask) := placement (entryIn (i.ctx f) s a)

private def repEntry (cx : Hpl.Layout.Ctx) (s : State) : Ty.Lean → Except Err Hpl.Layout.Entry × State
  | .sized n t =>
    let (r, s) := repEntry cx s t
    (r.map (fun e => { e with lay := e.lay.map fun | .arr a => if Ty.fixedOk s.adts n a then Ty.fixed n a else .arr a | u => u }), s)
  | .bounded b t => match b.lay? with
    | some l => (.ok { lay := some l }, s)
    | none => repEntry cx s t
  | k => match k.expr? with
    | some e => entryIn cx s (.ty e 0)
    | none => (.ok { lay := none }, s)

def repIn (cx : Hpl.Layout.Ctx) (s : State) (k : Ty.Lean) := placement (repEntry cx s k)

def rep (i : Inputs) (f : Facts) := repIn (i.ctx f)


def attempt {α : Type} (x : CoreM α) : CoreM (Except Exception α) := do
  try return .ok (← x) catch e => return .error e

def recHolderScan (c : Name) : CoreM (Option Name) := do
  let env ← getEnv
  if toolchainDecl env c then return none
  let names : Array Name ← match env.getModuleIdxFor? c with
    | some i => pure env.header.moduleData[i]!.constNames
    | none => pure (env.constants.map₂.foldl (fun a n _ => a.push n) #[])
  let holds (ty : Lean.Expr) : Bool := Id.run do
    let mut t := ty
    repeat
      let .forallE _ d b _ := t | break
      if d.getAppFn.constName? == some c then return true
      t := b
    return false
  return names.find? fun n =>
    match env.find? n with
    | some (.inductInfo iv) => iv.isRec && n != c && iv.ctors.any fun k => (env.find? k).any (holds ·.type)
    | _ => false

def ctorBinders? (env : Environment) (c : Name) : Option (Name × List (String × Bool)) :=
  match env.find? c with
  | some (.ctorInfo cv) => some (cv.induct, ((binders cv.type).drop cv.numParams).map fun (n, d) => (n, (cScalar? d).any (·.2)))
  | _ => none

def fetch (f : Facts) : Query → CoreM Facts
  | .ty t => do if f.tys.contains t then return f else return { f with tys := f.tys.insert t (← tyOf? t) }
  | .trivial c => do
    if f.trivial.contains c then return f
    return { f with trivial := f.trivial.insert c (← attempt (hasTrivialImpureStructure? c)) }
  | .ind c => do
    if f.inds.contains c then return f
    let env ← getEnv
    let ind : Option Ind := match env.find? c with
      | some (.inductInfo iv) => some { iv, impl := implCells env iv, toolchain := toolchainDecl env c }
      | _ => none
    return { f with inds := f.inds.insert c ind }
  | .ctor c => do if f.ctors.contains c then return f else return { f with ctors := f.ctors.insert c (← attempt (ctorLayout c)) }
  | .fields t c => do
    if f.fields.contains (t, c) then return f
    return { f with fields := f.fields.insert (t, c) (← attempt (Shape.fieldShapes t c)) }
  | .binders c => do
    if f.binders.contains c then return f
    return { f with binders := f.binders.insert c (ctorBinders? (← getEnv) c) }
  | .recHolder c => do
    if f.recHolders.contains c then return f
    return { f with recHolders := f.recHolders.insert c (← recHolderScan c) }
  | .params c => do
    if f.params.contains c then return f
    let ps := match ← attempt (Shape.fieldTemplate c) with
      | .ok (some (_, _, fs)) => some (fs.toList.map Shape.isParamField)
      | .ok none | .error _ => none
    return { f with params := f.params.insert c ps }

def close (i : Inputs) (t : Lean.Expr) : Nat → Facts → CoreM Facts
  | 0, f => pure f
  | fuel + 1, f => do
    if f.tys.contains t then return f
    let f ← fetch f (.ty t)
    unless f.tys[t]? == some (some .obj) do return f
    let .const c _ := t.getAppFn | return f
    let args := t.getAppArgs
    if c == ``Array then
      let #[e] := args | return f
      return ← close i e fuel f
    if c == ``Int || opaqueTypes.contains c then return f
    let f ← fetch f (.trivial c)
    if let some (.ok (some info)) := f.trivial[c]? then
      let f ← fetch f (.fields t info.ctorName)
      let some (.ok (some fs)) := f.fields[(t, info.ctorName)]? | return f
      let some e := fs[info.fieldIdx]? | return f
      return ← close i e fuel f
    let f ← fetch f (.ind c)
    let some (some ind) := f.inds[c]? | return f
    if ind.iv.numIndices != 0 || args.size != ind.iv.numParams || ind.impl then return f
    let mut f := f
    if i.pol.sum && i.pol.recField && 2 ≤ ind.iv.ctors.length && !ind.iv.isRec then f ← fetch f (.recHolder c)
    for ctor in ind.iv.ctors do
      f ← fetch f (.ctor ctor)
      f ← fetch f (.binders ctor)
      f ← fetch f (.params ctor)
      f ← fetch f (.fields t ctor)
      let (some (.ok l), some (.ok (some fs))) := (f.ctors[ctor]?, f.fields[(t, ctor)]?) | continue
      unless fs.size == l.fieldInfo.size do continue
      for (fi, ft) in l.fieldInfo.zip fs do
        match fi with
        | .erased | .void | .spilled .. => pure ()
        | _ => f ← close i ft fuel f
    return f

def gather (i : Inputs) (f : Facts) : Query → CoreM Facts
  | .ty t => close i t 40 f
  | q => fetch f q

partial def run (i : Inputs) (l : State) (f : Facts) (a : Ask) : CoreM (Option Ty × State × Facts) := do
  let rec loop (f : Facts) : CoreM (Option Ty × State × Facts) := do
    match decide i f l a with
    | (.ok r, l') => return (r, l', f)
    | (.error (.fail e), _) => throw e
    | (.error (.need q), _) => loop (← gather i f q)
  loop f

def of (i : Inputs) (l : State) (f : Facts) (t : Lean.Expr) (depth : Nat := 0) (tuple : Bool := false) : CoreM (Option Ty × State × Facts) :=
  run i l f (if tuple then .tuple t else .ty t depth)

partial def repAll (i : Inputs) (f : Facts) (ks : List Ty.Lean) : CoreM (List (Ty.Lean × Hpl.Layout.Result) × Facts) := do
  let rec one (f : Facts) (s : State) (k : Ty.Lean) : CoreM (Hpl.Layout.Result × State × Facts) := do
    match repEntry (i.ctx f) s k with
    | (.ok r, s') => return ({ rep := some r.lay, sum? := r.sum? }, s', f)
    | (.error (.fail _), _) => return ({ rep := none }, s, f)
    | (.error (.need q), _) => one (← gather i f q) s k
  let mut f := f
  let mut s : State := { memo := some {} }
  let mut out := #[]
  for k in ks do
    let (r, s', f') ← one f s k
    s := s'
    f := f'
    out := out.push (k, r)
  return (out.toList, f)

end Layout

partial def cStruct (i : Layout.Inputs) (n : Name) : CoreM Ty := do
  let env ← getEnv
  let err {α} (m : MessageData) : CoreM α := throwError m!"leaner: @[c_layout] structure `{n}`: {m}"
  let some (.inductInfo iv) := env.find? n | err "not an inductive type; put @[c_layout] on a structure"
  let [ctor] := iv.ctors | err "has several constructors; a C struct is one structure"
  if iv.isRec || iv.numIndices != 0 then err "is recursive or indexed; a C struct is neither"
  unless iv.numParams == 0 do err "has parameters; give it none (a C struct has one layout)"
  let some (.ctorInfo cv) := env.find? ctor | err "no constructor"
  let fields ← Meta.MetaM.run' <| Meta.forallTelescope cv.type fun xs _ => xs.toList.filterMapM fun x => do
    let d ← x.fvarId!.getDecl
    if (← Meta.isProp d.type) || (← Meta.whnfD d.type).isSort then return none
    return some (d.userName.eraseMacroScopes.toString, d.type)
  let mut out := #[]
  for (fname, ft) in fields do
    if let some (ty, sg) := cScalar? ft then out := out.push (fname, ty, sg); continue
    if let .const m [] := ft then
      if cLayoutAttr.hasTag env m then
        let inner ← cStruct i m
        let (some st, _) ← Layout.of i {} {} ft | err m!"internal: no layout for `{m}`"
        unless keyOf? ft == some inner.key do err m!"internal: `{m}` named {inner.key}"
        out := out.push (fname, st, false); continue
    err m!"field `{fname} : {ft}` has no C representation; give it one of {cTypesNote}"
  let (some st@(.struct _ { fields := fs, .. }), _) ← Layout.of i {} {} (.const n []) | err "internal: hpl did not unbox it"
  unless fs.length == out.size && (fs.zip out.toList).all (fun ((_, a), (_, b, _)) => a == b) &&
      st.cAbi?.map (·.members) == some (out.toList.map fun (f, _, sg) => (f, sg)) do
    err m!"internal: hpl's fields {fs.map (·.2.show)} differ from the declared ones"
  return st

def cStructs (i : Layout.Inputs) : CoreM (List Ty) := do
  let env ← getEnv
  let mut ns := cLayoutAttr.ext.getState env |>.toList
  for i in [0:env.header.moduleNames.size] do
    ns := ns ++ (cLayoutAttr.ext.getModuleEntries env i).toList
  ns.mergeSort (·.toString < ·.toString) |>.mapM (cStruct i)

end Hpl.Import
