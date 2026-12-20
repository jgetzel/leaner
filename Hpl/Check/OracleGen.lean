module

public import Hpl.Sem.Interp
public import Hpl.Front.Import.Ty
public import Hpl.Front.Shape
import Hpl.Front.Import.Program
public import Lean.Compiler.LCNF.ToImpureType

public import Lean.Compiler.LCNF.ToImpureType
import Lean.Compiler.LCNF.MonoTypes
import Lean.Compiler.LCNF.Types

public section

open Lean Compiler.LCNF Meta

namespace Hpl.Oracle
open Interp

abbrev G := StateRefT UInt64 CoreM

private def rnd {m : Type → Type} [MonadStateOf UInt64 m] : m UInt64 := modifyGetThe UInt64 fun s =>
  let s' := s * 6364136223846793005 + 1442695040888963407
  ((s' ^^^ (s' >>> 29)) * 0xBF58476D1CE4E5B9, s')
def below {m : Type → Type} [Monad m] [MonadStateOf UInt64 m] (n : Nat) : m Nat := do return ((← rnd) >>> 11).toNat % n

def le (n : Nat) (v : UInt64) : List UInt8 := (List.range n).map fun i => (v >>> (8 * i).toUInt64).toUInt8

def boxOV (t : Ty) (v : OV) : OV :=
  match t, v with
  | .bool, .int n | .u8, .int n | .u16, .int n | .u32, .int n => .box n.toNat
  | .u64, .int n | .usize, .int n => .ctor 0 [] (le 8 n)
  | .f64, .f64 b => .ctor 0 [] (le 8 b)
  | .f32, .f32 b => .ctor 0 [] (le 4 b.toUInt64)
  | .obj .., v | .int .., v | .struct .., v | .arr .., v | .adt .., v | .sum .., v | .u128 .., v | .bool .., v | .u8 .., v | .u16 .., v | .u32 .., v | .u64 .., v | .usize .., v | .f64 .., v | .f32 .., v => v

private def intOV (n : Int) : OV := if i31 n then .box (n % 2 ^ 32).toNat else .bint n

def genScalar {m : Type → Type} [Monad m] [MonadStateOf UInt64 m] (t : Ty) : m OV := do
  match t with
  | .int =>
    let edges : List Int := [0, 1, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 62 - 1, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64]
    let k ← below (2 * edges.length + 4)
    let sgn : Int := if (← below 2) == 0 then 1 else -1
    if k < 2 * edges.length then return intOV ((if k % 2 == 0 then edges[k / 2]! else edges[k / 2]! + 1) * sgn)
    let bits ← below 70
    return intOV (sgn * (((← rnd).toNat : Int) % 2 ^ (1 + bits)))
  | .f64 =>
    let xs : List Float := [0.0, -0.0, 1.0, 0.5, -2.5, 3.0e10, 1.0e308, 0.0 / 0.0, 1.0 / 0.0, 7.0, 1.0e-3]
    let k ← below (xs.length + 4)
    let x := xs.getD k ((← below 2000).toFloat / 16.0 - 60.0)
    return .f64 x.toBits
  | .f32 =>
    let xs : List Float32 := [0.0, -0.0, 1.0, 0.5, -2.5, 3.0e10, 0.0 / 0.0, 1.0 / 0.0, 7.0]
    let k ← below (xs.length + 4)
    let x := xs.getD k ((← below 2000).toFloat32 / 16.0 - 60.0)
    return .f32 x.toBits
  | .bool => return .int (← below 2).toUInt64
  | t@(.u8 ..) | t@(.u16 ..) | t@(.u32 ..) | t@(.u64 ..) | t@(.usize ..) | t@(.obj ..) | t@(.struct ..) | t@(.arr ..) | t@(.adt ..) | t@(.sum ..) | t@(.u128 ..) =>
    let w := 8 * t.bytes
    let max := 2 ^ w - 1
    let n ← match ← below 10 with
      | 0 => pure 0 | 1 => pure 1 | 2 => pure max | 3 => pure (max - 1) | 4 => pure (2 ^ (w - 1))
      | 5 | 6 => pure ((← rnd).toNat % (max + 1))
      | _ => below 20
    return .int (mask t n.toUInt64)

def genNat {m : Type → Type} [Monad m] [MonadStateOf UInt64 m] : m OV := do
  let n ← match ← below 12 with
    | 8 => pure (2 ^ 63 - 1) | 9 => pure (2 ^ 63) | 10 => pure (2 ^ 64 + (← below 5)) | 11 => below 1000
    | _ => below 20
  return if n < 2 ^ 63 then .box n else .nat n

def genChar {m : Type → Type} [Monad m] [MonadStateOf UInt64 m] : m OV := do
  let edges : List Nat := [0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF]
  let n ← match ← below 10 with
    | 0 | 1 | 2 => pure (edges.getD (← below edges.length) 0)
    | 3 => pure (0x80 + (← below 0x780))
    | 4 => pure (0x800 + (← below 0xD000))
    | 5 => pure (0xE000 + (← below 0x102000))
    | _ => pure (0x20 + (← below 0x5F))
  return .int (Char.ofNat n).val.toUInt64

def hintArg (t : Option Lean.Expr) (c : Name) (n i : Nat) : Option Lean.Expr := do
  let t := (← t).consumeMData.headBeta
  guard (t.isAppOfArity c n)
  t.getArg! i

def fieldHints (t : Option Lean.Expr) (ctor : Name) (n : Nat) : CoreM (Array (Option Lean.Expr)) := do
  let unknown := Array.replicate n none
  let some t := t.map (·.consumeMData.headBeta) | return unknown
  let some (.ctorInfo cv) := (← getEnv).find? ctor | return unknown
  let .const c us := t.getAppFn | return unknown
  let args := t.getAppArgs
  unless c == cv.induct && args.size == cv.numParams && us.length == cv.levelParams.length do return unknown
  try
    let fs := getParamTypes (← instantiateForall (cv.instantiateTypeLevelParams us) args)
    return if fs.size == n then fs.map some else unknown
  catch _ => return unknown

def genStr {m : Type → Type} [Monad m] [MonadStateOf UInt64 m] : m OV := do
  let cs := ['a', 'b', 'z', ' ', '0', 'é', '✓', '\n']
  let n ← below 6
  let mut s := ""
  for _ in [0:n] do s := s.push (cs.getD (← below cs.length) 'a')
  return .str s

def noGenPrefixes : List Name := [`Std, `Lean, ``Thunk, ``Task, ``Subtype, ``Fin]

def noGen (t : Lean.Expr) : G α := throwError "oracle-nogen: no input generator for `{t}`"

structure GenFacts where
  ty : Std.HashMap Lean.Expr (Except String (Option Ty)) := {}
  trivial : Std.HashMap Name (Except String (Option (Name × Nat))) := {}
  ind : Std.HashMap Name (Option (List Name × Bool)) := {}
  fields : Std.HashMap (Lean.Expr × Name) (Except String (Option (Array Lean.Expr))) := {}
  layout : Std.HashMap Name (Except String CtorLayout) := {}
  hints : Std.HashMap (Option Lean.Expr × Name × Nat) (Array (Option Lean.Expr)) := {}
  deriving Inhabited

structure CaseInputs where
  roots : Array Name := #[]
  cases : Array (Name × Option (Except String (List (List OV)))) := #[]
  gen : GenFacts := {}
  clo : Std.HashMap Name (Option (List (Lean.Expr × Option Lean.Expr))) := {}
  deriving Inhabited

inductive GenErr where
  | noGen (t : Lean.Expr)
  | msg (s : String)
  | missing (what : String)

abbrev GR := ExceptT GenErr (StateM UInt64)

private def noGenR {α : Type} (t : Lean.Expr) : GR α := throw (.noGen t)

private def look {α : Type} (x : Option (Except String α)) (what : String) : GR α :=
  match x with
  | some (.ok a) => pure a
  | some (.error e) => throw (.msg e)
  | none => throw (.missing what)

private def genTypedScalar (F : GenFacts) (t : Lean.Expr) (base : Option Lean.Expr) (s : Ty) : GR OV := do
  if s == .u32 && base.any (·.consumeMData.headBeta.isConstOf ``Char) then return ← genChar
  if let .const c _ := t.consumeMData.getAppFn then
    if let some (ctors, ok) := F.ind[c]?.join then
      if ctors.length > 1 then
        unless ok do noGenR t
        return .int (← below ctors.length).toUInt64
  genScalar s

mutual
partial def genF (F : GenFacts) (t : Lean.Expr) (depth : Nat) (base : Option Lean.Expr := none) : GR OV := do
  let t := t.consumeMData
  if t.isConstOf ``lcErased || t.isConstOf ``lcAny then return .box 0
  match ← look F.ty[t]? s!"the type {t}" with
  | some s => if s != .obj then return ← genTypedScalar F t base s
  | none => noGenR t
  let .const c _ := t.getAppFn | noGenR t
  let args := t.getAppArgs
  if c == ``Nat then return ← genNat
  if c == ``Int then return ← genScalar .int
  if c == ``ST.Ref && args.size == 2 then return .mref (← genObjF F args[1]! (depth + 1) (hintArg base ``ST.Ref 2 1))
  if c == ``Std.Legacy.Range then
    return .ctor 0 [.box (← below 5), .box (← below 12), .box (1 + (← below 3))] []
  if c == ``String then return ← genStr
  let len ← below (if depth > 1 then 2 else 5)
  if c == ``Array && args.size == 1 then
    return .arr (← (List.range len).mapM fun _ => genObjF F args[0]! (depth + 1) (hintArg base ``Array 1 0))
  if c == ``ByteArray then return .sarr "UInt8" (← (List.range len).mapM fun _ => genScalar .u8)
  if c == ``FloatArray then return .sarr "Float" (← (List.range len).mapM fun _ => genScalar .f64)
  if Import.opaqueTypes.contains c || noGenPrefixes.any (·.isPrefixOf c) then noGenR t
  if let some (ctorName, fieldIdx) ← look F.trivial[c]? s!"the trivial structure {c}" then
    let some fs ← look F.fields[(t, ctorName)]? s!"the fields of {ctorName} in {t}" | noGenR t
    let some f := fs[fieldIdx]? | noGenR t
    let some hs := F.hints[(base, ctorName, fs.size)]? | throw (.missing s!"the hints of {ctorName}")
    return ← genF F f depth hs[fieldIdx]!
  let some ind := F.ind[c]? | throw (.missing s!"the inductive {c}")
  let some (allCtors, ok) := ind | noGenR t
  if !ok then noGenR t
  let rec mentions (e : Lean.Expr) : Bool := (e.find? (·.isConstOf c)).isSome
  let mut ctors := allCtors
  if depth ≥ 3 then
    let mut flat := []
    for ctor in allCtors do
      let some fs ← look F.fields[(t, ctor)]? s!"the fields of {ctor} in {t}" | noGenR t
      unless fs.any mentions do flat := flat ++ [ctor]
    if flat.isEmpty then noGenR t
    ctors := flat
  let ctor := ctors[← below ctors.length]!
  let ⟨info, layout⟩ ← look F.layout[ctor]? s!"the layout of {ctor}"
  let some fts ← look F.fields[(t, ctor)]? s!"the fields of {ctor} in {t}" | noGenR t
  unless fts.size == layout.size do noGenR t
  let some hs := F.hints[(base, ctor, fts.size)]? | throw (.missing s!"the hints of {ctor}")
  if info.size == 0 && info.usize == 0 && info.ssize == 0 then return .box info.cidx
  let mut objs := Array.replicate info.size (OV.box 0)
  let mut data := Array.replicate (info.usize * 8 + info.ssize) (0 : UInt8)
  for ((fi, ft), h) in (layout.zip fts).zip hs do
    match fi with
    | .erased | .void | .spilled .. => pure ()
    | .object i _ => objs := objs.set! i (← genObjF F ft (depth + 1) h)
    | .usize i =>
      let .int n ← genScalar .usize | noGenR t
      for (b, j) in (le 8 n).zipIdx do data := data.set! ((i - info.size) * 8 + j) b
    | .scalar _ off ity =>
      let some st := Import.ofImpure? ity | noGenR t
      let v ← genTypedScalar F ft h st
      let bits := match v with | .int n => n | .f64 b => b | .f32 b => b.toUInt64 | _ => 0
      for (b, j) in (le st.bytes bits).zipIdx do data := data.set! (info.usize * 8 + off + j) b
  return .ctor info.cidx objs.toList data.toList

partial def genObjF (F : GenFacts) (t : Lean.Expr) (depth : Nat) (base : Option Lean.Expr) : GR OV := do
  let t := t.consumeMData
  let v ← genF F t depth base
  if v matches .box _ then return v
  match ← look F.ty[t]? s!"the type {t}" with
  | some s => return boxOV s v
  | none => return v
end

private def ask {α : Type} (x : CoreM α) : CoreM (Except String α) := do
  try return .ok (← x) catch e => return .error (← e.toMessageData.toString)

def GenFacts.collect (F : GenFacts) (todo : List (Lean.Expr × Option Lean.Expr)) : CoreM GenFacts := do
  let mut F := F
  let mut todo := todo
  let mut seen : Std.HashSet (Lean.Expr × Option Lean.Expr) := {}
  while true do
    let (t, base) :: rest := todo | break
    todo := rest
    let t := t.consumeMData
    if seen.contains (t, base) then continue
    seen := seen.insert (t, base)
    if t.isConstOf ``lcErased || t.isConstOf ``lcAny then continue
    let ty ← match F.ty[t]? with
      | some q => pure q
      | none => do let q ← ask (liftM (Import.tyOf? t)); F := { F with ty := F.ty.insert t q }; pure q
    let .ok (some s) := ty | continue
    let .const c _ := t.getAppFn | continue
    let ind? : Option (List Name × Bool) ← match F.ind[c]? with
      | some i => pure i
      | none => do
        let env ← getEnv
        let i := match env.find? c with
          | some (.inductInfo iv) => some (iv.ctors, iv.numIndices == 0 && !iv.isUnsafe && !Import.implCells env iv)
          | _ => none
        F := { F with ind := F.ind.insert c i }
        pure i
    if s != .obj then continue
    let args := t.getAppArgs
    if c == ``Nat || c == ``Int || c == ``Std.Legacy.Range || c == ``String || c == ``ByteArray || c == ``FloatArray then continue
    if c == ``ST.Ref && args.size == 2 then todo := (args[1]!, hintArg base ``ST.Ref 2 1) :: todo; continue
    if c == ``Array && args.size == 1 then todo := (args[0]!, hintArg base ``Array 1 0) :: todo; continue
    if Import.opaqueTypes.contains c || noGenPrefixes.any (·.isPrefixOf c) then continue
    let tr ← match F.trivial[c]? with
      | some q => pure q
      | none => do
        let q ← ask (return (← hasTrivialImpureStructure? c).map fun i => (i.ctorName, i.fieldIdx))
        F := { F with trivial := F.trivial.insert c q }; pure q
    let fieldsOf (F : GenFacts) (ctor : Name) : CoreM (GenFacts × Except String (Option (Array Lean.Expr))) := do
      if let some q := F.fields[(t, ctor)]? then return (F, q)
      let q ← ask (liftM (Shape.fieldShapes t ctor))
      return ({ F with fields := F.fields.insert (t, ctor) q }, q)
    let hintsOf (F : GenFacts) (ctor : Name) (n : Nat) : CoreM (GenFacts × Array (Option Lean.Expr)) := do
      if let some hs := F.hints[(base, ctor, n)]? then return (F, hs)
      let hs ← fieldHints base ctor n
      return ({ F with hints := F.hints.insert (base, ctor, n) hs }, hs)
    match tr with
    | .error _ => continue
    | .ok (some (ctorName, fieldIdx)) =>
      let (F', fs) ← fieldsOf F ctorName
      F := F'
      let .ok (some fs) := fs | continue
      let some f := fs[fieldIdx]? | continue
      let (F', hs) ← hintsOf F ctorName fs.size
      F := F'
      todo := (f, hs[fieldIdx]!) :: todo
      continue
    | .ok none => pure ()
    let some (ctors, true) := ind? | continue
    for ctor in ctors do
      let (F', fs) ← fieldsOf F ctor
      F := F'
      let lay ← match F.layout[ctor]? with
        | some q => pure q
        | none => do let q ← ask (liftM (Import.ctorLayout ctor)); F := { F with layout := F.layout.insert ctor q }; pure q
      let (.ok (some fts), .ok ⟨_, layout⟩) := (fs, lay) | continue
      unless fts.size == layout.size do continue
      let (F', hs) ← hintsOf F ctor fts.size
      F := F'
      for ((fi, ft), h) in (layout.zip fts).zip hs do
        if fi matches .object .. | .scalar .. then todo := (ft, h) :: todo
  return F

def runGR? {α : Type} (x : GR α) : G (Except GenErr α) := do
  let (r, s) := Id.run (x.run.run (← get))
  set s
  if let .error (.missing w) := r then throwError "oracle: internal: no generator fact for {w}"
  return r

def runGR {α : Type} (x : GR α) : G α := do
  match ← runGR? x with
  | .ok a => pure a
  | .error (.noGen t) => noGen t
  | .error (.msg s) => throwError s
  | .error (.missing w) => throwError "oracle: internal: no generator fact for {w}"

def G.reseed (s : UInt64) : UInt64 := s * 2862933555777941757 + 3037000493

def G.seedAt (seed : UInt64) (key : String) : UInt64 := G.reseed (seed ^^^ hash key)


end Hpl.Oracle
