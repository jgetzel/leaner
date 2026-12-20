module

public import Lean.Compiler.LCNF.ToImpureType
import Leaner.Annot
import Leaner.Annot.CLayout
import Gear.CText
import Hpl.Base.Io
import Hpl.Base.Fail
import Hpl.Front.LeanWf
import Hpl.Front.Fresh
public import Hpl.Front.MapLoop
public import Hpl.Front.AbiLayout
import Hpl.Front.LcnfWalk
import Hpl.Front.CodeKit
import Lean.Compiler.ClosedTermCache
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.LCNF.SimpleGroundExpr
import Hpl.Front.CSym
import Lean.Meta.Offset
public import Hpl.Front.Import.Monad
import Leaner.Annot.Ext
import Hpl.Front.Import.Abi
import Hpl.Front.Import.Lty
import Hpl.Front.Import.Layout
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.LCNF.PhaseExt
import Hpl.Front.IR.Names
import Hpl.Front.Rep

open Leaner
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Import

def freshIn (taken : Std.HashSet Name) (n : Name) : CoreM Name := do
  let g := Fresh.pick taken n
  let env ← getEnv
  unless (env.find? g).isSome do return g
  return Fresh.pick (env.constants.fold (init := taken) fun s f _ => if n.isPrefixOf f then s.insert f else s) n

def importExt (cx : ImportCx) (inp : ImportIn) : Ext :=
  { gather := fun f q => Layout.gather cx.layout f q, cStruct := fun n => Ask.attempt (cStruct cx.layout n),
    fresh := freshIn inp.hpl, exportImpl := (inp.exports[·]?), outOf := (inp.outs[·]?) }

def runTablesE {α : Type} (inp : ImportIn) (t : ImportTables) (x : ImportCx → TablesM α) :
    CoreM (Except Exception α × ImportTables) := do
  let ran ← Ask.attempt (LeanM.run (buildTables (x inp.cx) t) (importExt inp.cx inp))
  match ran with
  | .ok (a, t') => pure (.ok a, t')
  | .error e => pure (.error e, t)

def runTables {α : Type} (inp : ImportIn) (t : ImportTables) (x : ImportCx → TablesM α) : CoreM (α × ImportTables) := do
  match ← runTablesE inp t x with
  | (.ok a, t) => pure (a, t)
  | (.error e, _) => throw e

def runM {α : Type} (inp : ImportIn) (t : ImportTables) (decl : Name) (x : M α) : CoreM (α × ImportTables) :=
  runTables inp t fun cx => (·.1) <$> x.build { decl, cx }

def runLibE {α : Type} (inp : ImportIn) (t : ImportTables) (decl : Name) (x : M α) : CoreM (Except Exception α × ImportTables) := do
  let (r, t') ← runTablesE inp { t with layout := {}, facts := {} } fun cx => (·.1) <$> x.build { decl, cx }
  return (r, { t' with layout := t.layout, facts := t.facts })

def runLib {α : Type} (inp : ImportIn) (t : ImportTables) (decl : Name) (x : M α) : CoreM (α × ImportTables) := do
  match ← runLibE inp t decl x with
  | (.ok a, t) => pure (a, t)
  | (.error e, _) => throw e

def monoDecl? (g : Name) : LeanM (Option (Compiler.LCNF.Decl .pure)) := do
  let d? ← monoPub? g
  if d?.any (·.value matches .code _) then return d?
  match ← monoPriv? g with
  | some p => return if p.value matches .code _ then some p else d?
  | none => return d?

def monoKeys? (f : Name) (n : Nat) : LeanM (Option (List Ty.Lean × Ty.Lean)) := do
  let d? ← match ← monoPub? f with
    | some d => pure (some d)
    | none => monoPriv? f
  let mut t ← match d? with
    | some d => if d.params.size == n then pure d.type else return none
    | none => try monoTypeOf f catch _ => return none
  let mut ps := #[]
  for i in [0:n] do
    let .forallE _ dom b _ := t.consumeMData | return none
    let p := ((d?.bind (·.params[i]?)).map (·.type)).getD dom
    if p.hasLooseBVars then return none
    ps := ps.push (← runtimeKey p)
    t := b
  if t.hasLooseBVars then return none
  return some (ps.toList, ← runtimeKey t)

private def signatureBase? (name : Name) : LeanM (Option (Compiler.LCNF.Decl .pure × Option Prim.Origin)) := do
  let find (priv : Bool) : LeanM (Option (Compiler.LCNF.Decl .pure × Option Prim.Origin)) := do
    let origin ← originOf? name priv
    let some b ← baseOf? ((origin.map (·.base)).getD name) priv | return none
    return some (b, origin)
  if let some b ← find false then return some b
  if (← attrsOf name).isLocal then return none
  find true

private structure SignatureKeys where
  params : List Ty.Lean
  ret : Ty.Lean
  erase : List Ty.Lean := []
  template : Option Shape.Template := none

private def polyKeys? (f : Name) (mono : List Ty.Lean × Ty.Lean) : LeanM (Option SignatureKeys) := do
  let (baseType, arity, origin) ← match ← signatureBase? f with
    | some (d, origin) => pure (d.type, d.params.size, origin)
    | none =>
      unless (← constOf? f) matches some (.ctorInfo _) do return none
      pure (← baseTypeOf f [], mono.1.length, none)
  let mut t := baseType
  let mut ps := #[]
  let mut next := 0
  for _ in [0:arity] do
    let .forallE _ dom body _ := t.headBeta.consumeMData | return none
    ps := ps.push (← Shape.ofType dom)
    if tyKind dom 0 == some 0 then
      t := body.instantiate1 (Shape.placeholder next)
      next := next + 1
    else t := body.instantiate1 anyExpr
  if next == 0 then return none
  let result ← Shape.ofType t
  let params ← match origin with
    | some o =>
      let some live := o.pos.mapM fun i => i.bind (ps[·]?) | return none
      pure live
    | none => pure ps.toList
  let r ← runtimeKey result
  let keys ← params.mapM runtimeKey
  let erase := List.replicate next Ty.Lean.anyTy
  if r.inst erase != mono.2 || keys.map (·.inst erase) != mono.1 then return none
  return some { params := keys, ret := r, erase, template := some ⟨next, params.toArray, result⟩ }

private def signature? (f : Name) (n : Nat) : LeanM (Option SignatureKeys) := do
  let some mono ← monoKeys? f n | return none
  if (mono.2 :: mono.1).any (·.anyHead) then
    if let some poly ← polyKeys? f mono then return some poly
  return some { params := mono.1, ret := mono.2 }

def shapeTemplates (ds : Array (Compiler.LCNF.Decl .pure)) : LeanM Shape.Templates := do
  let mut templates := {}
  for d in ds do
    let .code c := d.value | continue
    templates ← Lcnf.foldM (fun (ts : Shape.Templates) node => do
      let .let l _ := node | return ts
      let .const f _ args := l.value | return ts
      if args.isEmpty || ts.contains f then return ts
      unless (l.type.find? (·.isConstOf ``lcAny)).isSome do return ts
      if (← constOf? f) matches some (.ctorInfo _) then return ts
      let some sig ← signature? f args.size | return ts
      let some template := sig.template | return ts
      return ts.insert f template) templates c
  return templates

def signatureKeys? (f : Name) (n : Nat) : LeanM (Option (List Ty.Lean × Ty.Lean)) := do
  return (← signature? f n).map fun s => (s.params, s.ret)

private def applicationKeys? (f : Name) (n : Nat) : LeanM (Option SignatureKeys) := do
  if let some sig ← signature? f n then return some sig
  let some d ← monoDecl? f | return none
  if d.params.size == n then return none
  let some sig ← signature? f d.params.size | return none
  if n < d.params.size then
    return some { sig with params := sig.params.take n, ret := .arrows (sig.params.drop n) sig.ret }
  let mut sig := sig
  for _ in [d.params.size:n] do
    let .arrow dom body := sig.ret | return some { sig with ret := .anyTy }
    sig := { sig with params := sig.params ++ [dom], ret := body }
  return some sig

private def sharedType (a b : Lean.Expr) : Lean.Expr :=
  if a == b then a else
  match a, b with
  | .app f x, .app g y =>
    if f.getAppFn == g.getAppFn && f.getAppNumArgs == g.getAppNumArgs then
      mkApp (sharedType f g) (sharedType x y)
    else anyExpr
  | .forallE n x t bi, .forallE _ y u _ => .forallE n (sharedType x y) (sharedType t u) bi
  | _, _ => anyExpr

private abbrev KeyTypes := Std.HashMap FVarId Lean.Expr

private def sharedResult? (defs : Std.HashMap FVarId (LetDecl .pure)) (types : KeyTypes)
    (out : KeyTypes) (x : FVarId) (expected : Ty.Lean) (fuel : Nat) : LeanM (Option KeyTypes) := do
  let fuel + 1 := fuel | return none
  let some d := defs[x]? | return none
  if types.contains x then return none
  let .const f _ args := d.value | return none
  let some target := expected.expr? | return none
  let actual ← runtimeKey (out.getD x d.type)
  let some source := actual.expr? | return none
  if Shape.instOf source target then return some out
  let some (ps, r) ← signatureKeys? f args.size | return none
  let specialize k := Ty.Lean.specialize? ps r (List.replicate args.size none) (some k)
  let some (src, _) := specialize actual | return none
  let some (dst, _) := specialize expected | return none
  let mut ts := out
  for (a, b) in src.zip dst, arg in args do
    if a == b then continue
    let .fvar y := arg | return none
    for k in [a, b] do
      let some next ← sharedResult? defs types ts y k fuel | return none
      ts := next
  return some (ts.insert x (sharedType source target))

private def opaqueShape (mono src : Lean.Expr) : Lean.Expr :=
  match mono, src.consumeMData with
  | .const ``Nat _, t => if t.getAppFn.isConstOf ``NonScalar || t.getAppFn.isConstOf ``PNonScalar then anyExpr else mono
  | .app f x, .app g y =>
    if f.getAppFn.isConst && f.getAppFn.constName? == g.getAppFn.constName? && f.getAppNumArgs == g.getAppNumArgs then
      mkApp (opaqueShape f g) (opaqueShape x y)
    else mono
  | .forallE n a b bi, .forallE _ u v _ => .forallE n (opaqueShape a u) (opaqueShape b v) bi
  | .mdata m a, _ => .mdata m (opaqueShape a src)
  | _, _ => mono

private abbrev OpaqueKeys := Std.HashMap FVarId (Ty.Lean × Ty.Lean)

private abbrev SourceResults := NameMap (Std.HashSet Lean.Expr)

private def sourceResults (source : Option (Compiler.LCNF.Decl .pure)) : SourceResults := Id.run do
  let some b := source | return {}
  let .code body := b.value | return {}
  return Lcnf.fold (fun (acc : SourceResults) node => match node with
    | .let l _ => match l.value with
      | .const g _ _ => acc.insert g ((acc.getD g {}).insert l.type)
      | _ => acc
    | _ => acc) {} body

private def opaqueResult? (source : Thunk SourceResults)
    (changes : OpaqueKeys) (known : KeyTypes) (d : LetDecl .pure) : LeanM (Option (Ty.Lean × Ty.Lean)) := do
  let .const f _ args := d.value | return none
  let evidence := args.toList.map fun a => match a with | .fvar x => changes[x]? | _ => none
  unless evidence.any (·.isSome) do return none
  let some (ps, r) ← signatureKeys? f args.size | return none
  unless r.hasVar do return none
  let original ← runtimeKey d.type
  let some prior := Ty.Lean.substitution? [] r [] (some original) | return none
  let some old := Ty.Lean.substitution? ps r (evidence.map (·.map Prod.fst)) none | return none
  let some new := Ty.Lean.substitution? ps r (evidence.map (·.map Prod.snd)) none | return none
  let independent ← args.toList.mapM fun a => do
    let .fvar x := a | return none
    if changes.contains x then return none
    let some t := known[x]? | return none
    return some (← runtimeKey t)
  let some fixed := Ty.Lean.substitution? ps r independent none true | return none
  let confirmed := Thunk.mk fun _ => Id.run do
    let some target := (r.inst new).expr? | return false
    let some results := source.get.find? f | return false
    return results.all (fun t => opaqueShape d.type t == target)
  let key := r.inst (prior.mapIdx fun i k => Id.run do
    if old[i]? != some k then return k
    let recovered := new[i]?.getD k
    let some witness := fixed[i]? | return recovered
    if witness.hasVar then return recovered
    if witness.mergeEvidence? k != some k then return k
    if witness == k && confirmed.get then return recovered
    return (recovered.mergeEvidence? witness).getD k)
  if key == original || key.hasVar then return none
  return some (original, key)

private def opaqueCalls (c : Compiler.LCNF.Code .pure) (types : KeyTypes) : Array (FVarId × Name × Lean.Expr) :=
  Lcnf.fold (fun acc node => Id.run do
    let .let l _ := node | return acc
    let .const f _ _ := l.value | return acc
    if types.contains l.fvarId || (l.type.find? (·.isConstOf ``Nat)).isNone then return acc
    return acc.push (l.fvarId, f, l.type)) #[] c

private def opaqueKeys (name : Name) (d : Compiler.LCNF.Decl .pure) (types : KeyTypes) : LeanM OpaqueKeys := do
  let calls := match d.value with | .code c => opaqueCalls c types | _ => #[]
  let inputs := d.params.any (fun p => !types.contains p.fvarId && (p.type.find? (·.isConstOf ``Nat)).isSome)
  unless inputs || !calls.isEmpty do return {}
  let mut changes : OpaqueKeys := {}
  let base ← signatureBase? name
  let mut source := base.map Prod.fst
  if let some (b, origin) := base then
    for (p, i) in d.params.zipIdx do
      if types.contains p.fvarId then continue
      let some j := (origin.map (fun o => o.pos[i]?.join)).getD (some i) | continue
      let some src := b.params[j]? | continue
      let recovered := opaqueShape p.type src.type
      if recovered == p.type then continue
      changes := changes.insert p.fvarId (← runtimeKey p.type, ← runtimeKey recovered)
  else if let .str parent _ := name then
    let some host ← monoDecl? parent | return {}
    let .code code := host.value | return {}
    let sites := Lcnf.fold (fun acc node => match node with
      | .let l _ => match l.value with
        | .const g _ args => if g == name then args :: acc else acc
        | _ => acc
      | _ => acc) [] code
    if sites.isEmpty || sites.any (·.size >= d.params.size) then return {}
    let captured ← if inputs then opaqueKeys parent host {} else pure {}
    source := (← signatureBase? parent).map Prod.fst
    for (p, i) in d.params.zipIdx do
      if types.contains p.fvarId then continue
      let some (k :: ks) := sites.mapM (fun args => do
        let .fvar x ← args[i]? | none
        captured[x]?) | continue
      if ks.all (· == k) && k.1 == (← runtimeKey p.type) then changes := changes.insert p.fvarId k
  let results := Thunk.mk fun _ => sourceResults source
  for (x, f, mono) in calls do
    let some ts := results.get.find? f | continue
    let some t := ts.toList.head? | continue
    let recovered := opaqueShape mono t
    if recovered == mono || !ts.all (fun u => opaqueShape mono u == recovered) then continue
    changes := changes.insert x (← runtimeKey mono, ← runtimeKey recovered)
  if changes.isEmpty then return {}
  let .code c := d.value | return changes
  let add (ts : KeyTypes) (ps : Array (Compiler.LCNF.Param .pure)) :=
    ps.foldl (fun m p => m.insertIfNew p.fvarId p.type) ts
  let declared := add types d.params
  let known := Lcnf.fold (fun ts node => match node with
    | .let l _ => ts.insertIfNew l.fvarId l.type
    | .jp j _ | .fun j _ _ => add ts j.params
    | .cases cs => cs.alts.foldl (fun m a => match a with | .alt _ ps _ _ => add m ps | _ => m) ts
    | _ => ts) declared c
  Lcnf.foldM (fun acc node => do
    let .let l _ := node | return acc
    if types.contains l.fvarId || acc.contains l.fvarId then return acc
    let some change ← opaqueResult? results acc known l | return acc
    return acc.insert l.fvarId change) changes c
termination_by structural name

private def opaqueParams (d : Compiler.LCNF.Decl .pure) (types : KeyTypes) : LeanM KeyTypes := do
  return (← opaqueKeys d.name d types).fold (fun out x (_, k) => match k.expr? with
    | some t => out.insert x t
    | none => out) types

private def sharedArgs (defs : Std.HashMap FVarId (LetDecl .pure)) (types known ts : KeyTypes)
    (shared : Std.HashSet FVarId) (f : Name) (args : Array (Compiler.LCNF.Arg .pure)) (type : Lean.Expr) : LeanM KeyTypes := do
  let candidate (a : Compiler.LCNF.Arg .pure) : Option (LetDecl .pure) := do
    let .fvar x := a | none
    let producer ← defs[x]?
    guard (!types.contains x && producer.type != type)
    return producer
  unless args.any (fun a => (candidate a).isSome) do return ts
  let some ⟨ps, r, erase, _⟩ ← applicationKeys? f args.size | return ts
  let result ← runtimeKey type
  let evidence ← (args.toList.take ps.length).mapM fun a => do
    let .fvar y := a | return none
    if defs.contains y then return none
    let some t := known[y]? | return none
    return some (← runtimeKey t)
  let inferred := Ty.Lean.substitution? ps r evidence (some result) true
  let some subst := inferred.orElse fun _ => Ty.Lean.substitution? ps r (List.replicate ps.length none) (some result) | return ts
  let mut out := ts
  for arg in args, param in ps do
    let some producer := candidate arg | continue
    let p := (param.inst subst).inst erase
    let some expected := p.expr? | continue
    if Shape.instOf producer.type expected then continue
    let p ← if Shape.instOf expected producer.type then do
      unless shared.contains producer.fvarId do continue
      let .const g _ xs := producer.value | continue
      let some (_, mono) ← monoKeys? g xs.size | continue
      let some k := p.mergeEvidence? mono | continue
      pure k
    else pure p
    if let some next ← sharedResult? defs types out producer.fvarId p defs.size then out := next
  return out

private def sharedTypes (c : Compiler.LCNF.Code .pure) (params : Array (Compiler.LCNF.Param .pure)) (types : KeyTypes) : LeanM KeyTypes := do
  let initT := params.foldl (fun m p => m.insertIfNew p.fvarId p.type) types
  let init : Std.HashMap FVarId (LetDecl .pure) := {}
  let (defs, known, _, shared) := Lcnf.fold (fun (defs, known, seen, shared) node => Id.run do
    let .let d _ := node | return (defs, known, seen, shared)
    let known := known.insertIfNew d.fvarId d.type
    let .const _ _ args := d.value | return (defs, known, seen, shared)
    let mut seen := seen
    let mut shared := shared
    for a in args do
      let .fvar y := a | continue
      unless defs.contains y do continue
      if seen.contains y then shared := shared.insert y else seen := seen.insert y
    let keep := d.type.isApp && args.any (fun a => !(a matches .fvar _))
    return (if keep then defs.insert d.fvarId d else defs, known, seen, shared))
    (init, initT, ({} : Std.HashSet FVarId), ({} : Std.HashSet FVarId)) c
  if defs.isEmpty then return types
  Lcnf.foldM (fun ts node => do
    let .let d _ := node | return ts
    let .const f _ args := d.value | return ts
    sharedArgs defs types known ts shared f args d.type) types c

private def requireAbi (f : Name) : M (Signature .impure) := do
  let some sig ← impureSig? f | fail m!"`{f}` has no impure signature (Lean compiled no code for it)"
  return sig

private def decodeAbi (f : Name) (abi : Signature .impure) : M (List (Option ExtParam) × Ty) := do
  match abiSignature f abi with
  | .ok sig => return sig
  | .error e => fail e

def sigOf (f : Name) : M (List (Option ExtParam) × Ty) := do
  let g := (← outOf? f).getD f
  let (ps, ret) ← decodeAbi g (← requireAbi g)
  if g == f then return (ps, ret)
  let some k := (← monoPub? g).bind (·.params.findIdx? (·.type == mkApp (.const ``Array []) (.const ``Nat []))) | fail m!"`{g}` is not a map loop"
  return (ps.modify k (·.map ({ · with borrow := true })) ++ [some { ty := .obj, borrow := false, erased := false }], ret)

def cTyOf? (t : Lean.Expr) : M (Option (Ty × Bool)) := do
  if let some s := cScalar? t then return some s
  if let .const m [] := t then
    if (← attrsOf m).cLayout then
      let _ ← cStructOf m
      if let some st@(.struct ..) ← layoutOf t then return some (st, false)
  return none

def binders (f : Name) : M (List (Name × Lean.Expr) × Lean.Expr) := telescopeOf f

def cFnSig? (t : Lean.Expr) : Option String :=
  match t.consumeMData with
  | .app (.const ``Leaner.CFn []) (.lit (.strVal s)) => some s
  | _ => none

def cArgOf (bad : MessageData → M CArg) (n : Name) (t : Lean.Expr) (borrow : Bool) (ptrs := false) : M CArg := do
  let nm := n.toString
  if !t.hasFVar then
    if let some sig := cFnSig? t then
      unless ptrs do return ← bad m!"parameter `{n} : {t}`: a @[c_callback] takes values and its one buffer, not a C function pointer"
      let some _ := cFnSplit sig
        | return ← bad m!"parameter `{n} : {t}`: `{sig}` is not a C function type `RET(T1 a, T2 b)` of identifiers, `*`, `,` and spaces"
      return .fn nm sig
    if ptrs then
      if t.isConstOf ``String then return .str nm
      if t.isAppOfArity ``Leaner.CRef 1 || t.isAppOfArity ``Leaner.COut 1 then
        let some (ty, sg) ← cTyOf? t.appArg!
          | return ← bad m!"parameter `{n} : {t}`: C gets a pointer to one C value; give it one of {cTypesNote} (an array goes as Array T: pointer and length)"
        return if t.isAppOfArity ``Leaner.CRef 1 then .ref nm ty sg else .out nm ty sg
    if let some (ty, sg) ← cTyOf? t then return CArg.val nm ty sg
    if t.isConstOf ``Unit || t.isConstOf ``PUnit then return .unit nm
    if t.isConstOf ``ByteArray then return .sarr nm .u8 borrow
    if t.isConstOf ``FloatArray then return .sarr nm .f64 borrow
    if t.isAppOfArity ``Array 1 then
      let e := t.appArg!
      if e.isConstOf ``Bool then return ← bad m!"parameter `{n} : {t}`: Lean keeps Bool array elements boxed; use Array UInt8"
      if let some (_, sg) ← cTyOf? e then
        let some (.arr et) ← layoutOf t
          | return ← bad m!"parameter `{n} : {t}`: its elements cannot be contiguous (hpl's limit: 127 bytes per element)"
        return .arr nm et sg borrow
  if t.isConstOf ``String || t.isAppOf ``Leaner.CRef || t.isAppOf ``Leaner.COut || t.isAppOf ``Leaner.UnsafePtr then
    return ← bad m!"parameter `{n} : {t}` has no C representation in a @[c_callback], which takes values and its one buffer; pass the bytes as that buffer (Array UInt8, pointer and length)"
  bad m!"parameter `{n} : {t}` has no C representation; give it one of {cTypesNote}, an Array of one, ByteArray, FloatArray{if ptrs then ", String (const char*), CRef T or COut T (a pointer to one value), or UnsafePtr of an array (no length)" else ""}"

def inplaceRet? (r : Lean.Expr) (args : Array CArg) : M (Option (Option Nat)) := do
  let el? ← if r.isConstOf ``ByteArray then pure (some (Ty.u8, true))
    else if r.isConstOf ``FloatArray then pure (some (Ty.f64, true))
    else if r.isAppOfArity ``Array 1 && !r.hasFVar then
      match ← layoutOf r with | some (.arr et) => pure (some (et, false)) | _ => pure none
    else pure none
  return el?.map fun (et, sc) =>
    args.findIdx? (fun a => match a with | .arr _ e _ false => !sc && e == et | .sarr _ e false => sc && e == et | .val .. | .arr .. | .sarr .. | .unit .. | .ref .. | .out .. | .str .. | .cell .. | .ring .. | .fn .. => false)

def cffiKind (f sym : Name) (ps : List (Option ExtParam)) : M ExtKind := do
  let bad {α} (m : MessageData) : M α := fail m!"@[c_ffi {sym}] `{f}`: {m}"
  let some (.standard _ glue) := (← attrsOf f).extern |>.bind (getExternEntryFor · `c)
    | bad m!"needs @[extern \"GLUE\"] too, the Lean-ABI entry for Lean-compiled callers: write @[extern \"{sym}_lean\", c_ffi {sym}] (leaner --c-header writes it)"
  let (bs, r) ← binders f
  unless bs.length ≤ ps.length && (ps.drop bs.length).all Option.isNone do bad m!"its type has {bs.length} parameters, its Lean ABI {ps.length}"
  let mut args := #[]
  let mut noLen := []
  let mut outTs : List Lean.Expr := []
  for ((n, t), p?) in bs.zip ps do
    let some p := p? | continue
    if p.erased then continue
    let nl := t.isAppOfArity ``Leaner.UnsafePtr 1
    let a ← cArgOf bad n (if nl then t.appArg! else t) p.borrow (ptrs := true)
    if nl then
      unless a matches .arr .. | .sarr .. do
        bad m!"parameter `{n} : {t}`: UnsafePtr is an array's element pointer without the length; give it an Array, ByteArray or FloatArray (one value by address is CRef T)"
      noLen := args.size :: noLen
    if a matches .out .. then outTs := outTs ++ [t.appArg!]
    args := args.push a
  let isIO := r.isAppOfArity ``IO 1
  let r := if isIO || r.isAppOfArity ``BaseIO 1 then r.appArg! else r
  let outs := args.toList.zipIdx.filterMap fun | (.out _ ty sg, i) => some (i, ty, sg) | _ => none
  let ret ← if !outs.isEmpty then do
      let rec peel (r : Lean.Expr) : Nat → List Lean.Expr
        | k + 1 => if r.isAppOfArity ``Prod 2 then r.appFn!.appArg! :: peel r.appArg! k else [r]
        | 0 => [r]
      let k := outs.length
      let want := " × ".intercalate (outTs.map fun t => s!"{t}")
      let wrong {α} : M α := bad m!"the result `{r}` must be the out-parameters' values, after C's own result if it has one: `{want}` (C returns void) or `R × {want}` (C returns R)"
      match peel r k with
      | c :: cs =>
        if cs == outTs then
          let some (ty, sg) ← cTyOf? c | wrong
          pure (CRet.outs (some (ty, sg)) outs)
        else if peel r (k - 1) == outTs then pure (.outs none outs) else wrong
      | [] => wrong
    else if r.isConstOf ``Unit || r.isAppOf ``PUnit then pure CRet.unit else
    if let some sig := cFnSig? r then do
      if (cFnSplit sig).isNone then bad m!"the result `{r}`: `{sig}` is not a C function type `RET(T1 a, T2 b)` of identifiers, `*`, `,` and spaces"
      pure (CRet.fn sig) else
    match ← cTyOf? r with
    | some (ty, sg) => pure (.val ty sg)
    | none =>
      if r.isConstOf ``String then
        bad m!"the result `{r}`: Lean cannot own a string C made; return a Leaner.CPtr (C keeps the string) or fill an owned ByteArray parameter in place"
      match ← inplaceRet? r args with
      | some (some i) =>
        if isIO then bad m!"the result `IO {r}` would put the in-place array in a result object in Lean's layout (an O(n) conversion); declare it `BaseIO {r}` (no result object; BaseIO lifts into IO)"
        pure (.inplace i)
      | some none => bad m!"the result `{r}` must be an owned (not @&) parameter of that type, which C mutates in place: add one"
      | none => bad m!"the result `{r}` has no C representation; give it Unit, one of {cTypesNote}, or an owned Array, ByteArray or FloatArray parameter's type"
  let ret := if isIO then .io ret else ret
  let cargs := args.toList.zipIdx.map fun (a, i) => match a with
    | .arr n e sg _ => .arr n e sg (ret != .inplace i)
    | .sarr n e _ => .sarr n e (ret != .inplace i)
    | a@(.val ..) | a@(.unit ..) | a@(.ref ..) | a@(.out ..) | a@(.str ..) | a@(.cell ..) | a@(.ring ..) | a@(.fn ..) => a
  return .cffi sym.toString glue cargs ret noLen

def portOf (bad : MessageData → M CArg) (n : Name) (t : Lean.Expr) : M (Option CArg) := do
  let nm := n.toString
  let isC := CText.isIdent nm
  if t.isAppOfArity ``Leaner.shared 1 then
    unless isC do return some (← bad m!"port `{n}`: its name is part of the C function `sym_set_{n}`; give the parameter a C identifier as its name")
    let e := t.appArg!
    match ← cTyOf? e with
    | some (.struct .., _) => return some (← bad m!"port `{n} : shared {e}`: a structure is not one atomic value; give each field its own `shared` cell, or send it through a `Leaner.Ring`")
    | some (ty, sg) => return some (.cell nm ty sg)
    | none => return some (← bad m!"port `{n} : shared {e}`: a cell holds one C scalar ({cTypesNote}, not a structure); a Lean object cannot be shared without counts")
  if t.isAppOfArity ``Leaner.Ring 2 then
    unless isC do return some (← bad m!"port `{n}`: its name is part of the C function `sym_push_{n}`; give the parameter a C identifier as its name")
    let e := t.appArg!
    let cap? ← evalNat? t.appFn!.appArg!
    let some cap := cap? | return some (← bad m!"port `{n} : {t}`: the capacity must be a literal (the ring never grows)")
    unless 0 < cap && cap ≤ 65536 do return some (← bad m!"port `{n} : {t}`: the capacity must be 1 to 65536, not {cap}")
    if e.isConstOf ``Bool then return some (← bad m!"port `{n} : {t}`: Bool elements have no C array layout; use UInt8")
    let some (ty, sg) ← cTyOf? e
      | return some (← bad m!"port `{n} : {t}`: an element is a C scalar or a @[c_layout] structure ({cTypesNote}); a Lean object cannot be shared without counts")
    return some (.ring nm ty sg cap)
  return none

def cCountTypes : List String := ["unsigned", "unsigned int", "unsigned long", "unsigned long int", "uint32_t", "uint64_t", "size_t"]

def cbLibOf (bad : MessageData → M CbLib) (sig : String) (k : Nat) (args : List CArg) : M CbLib := do
  let some (ret, ps) := cFnSplit sig
    | return ← bad m!"`{sig}` is not a C function type `void(T1 a, T2 b)` of identifiers, `*`, `,` and spaces"
  unless ret == "void" do return ← bad m!"the library's callback returns `{ret}`; hpl writes `void` ones (a refused buffer is written as zeros)"
  let bufName ← match args.filter (!· matches .cell .. | .ring ..) with
    | [.arr n ..] | [.sarr n ..] => pure n
    | _ => return ← bad m!"a library-shaped callback takes its state (the first parameter, returned first), its one buffer and ports, nothing else: the library passes no other value. A value the program changes between calls is a port (`shared T`, `Leaner.Ring N T`)"
  if let some (t, _) := ps.find? (·.2.isEmpty) then
    return ← bad m!"the parameter `{t}` of `{sig}` has no name; name each one (the buffer `{bufName}`, the frame count any name)"
  let some b := ps.findIdx? (·.2 == bufName)
    | return ← bad m!"no parameter of `{sig}` is named `{bufName}`, the Lean buffer parameter: name the library's buffer pointer `{bufName}`"
  let counts := ps.zipIdx.filter fun ((t, _), _) => cCountTypes.contains t
  let [(_, c)] := counts
    | return ← bad m!"`{sig}` needs exactly one frame count, a parameter of type {", ".intercalate cCountTypes} (it has {counts.length})"
  for ((t, n), i) in ps.zipIdx do
    if i == b then
      unless t.endsWith "*" && !t.startsWith "const" do return ← bad m!"the buffer `{t} {n}` must be a writable pointer (`void*` or the element type's)"
    else if i != c && t != "void*" && t != "const void*" then
      return ← bad m!"the parameter `{t} {n}` is ignored by the entry: write it `void*` or `const void*` (the same C ABI as any data pointer)"
  return { params := ps, buf := b, count := c, factor := k }

def callbackOf (f sym : Name) (sig : String := "") (k : Nat := 1) : M Callback := do
  let bad {α} (m : MessageData) : M α := fail m!"@[c_callback {sym}{if sig.isEmpty then "" else s!" \"{sig}\""}] `{f}`: {m}"
  let (ps, lret) ← decodeAbi f (← requireAbi f)
  let noU (e : Lean.Expr) := e.replace fun e => if e.isAppOfArity ``Leaner.unique 1 then some e.appArg! else none
  let (bs, r0) ← binders f
  let bs := bs.map fun (n, t) => (n, noU t)
  let r0 := noU r0
  if r0.isAppOfArity ``IO 1 || r0.isAppOfArity ``BaseIO 1 || r0.isAppOfArity ``EIO 2 then
    bad m!"the result `{r0}` is an `IO` action: Lean's ABI returns it as an allocated result object; return a value (C keeps any state between calls)"
  unless bs.length == ps.length do bad m!"its type has {bs.length} parameters, its Lean ABI {ps.length}"
  let st? ← match bs.head?, ps.head? with
    | some (_, t0), some (some p0) =>
      if !p0.erased && r0.isAppOfArity ``Prod 2 && r0.appFn!.appArg! == t0 then cTyOf? t0 else pure none
    | _, _ => pure none
  let r := if st?.isSome then r0.appArg! else r0
  let mut args := #[]
  for (((n, t), p?), i) in (bs.zip ps).zipIdx do
    let some p := p? | continue
    if p.erased || (i == 0 && st?.isSome) then continue
    if let some a ← portOf bad n t then args := args.push a; continue
    args := args.push (← cArgOf bad n t false)
  let ret ← if r.isConstOf ``Unit || r.isAppOf ``PUnit then pure CRet.unit else
    match ← cTyOf? r with
    | some (ty, sg) => pure (.val ty sg)
    | none => match ← inplaceRet? r args with
      | some (some i) => pure (.inplace i)
      | some none => bad m!"the result `{r}` must be an owned (not @&) array parameter of that type: C passes the buffer, the callback fills it in place"
      | none => bad m!"the result `{r}` has no C representation; give it Unit, one of {cTypesNote}, an owned array parameter's type, or `S × A` with `S` the first parameter's type (the state)"
  for (a, i) in args.toList.zipIdx do
    if (a matches .arr .. | .sarr ..) && ret != .inplace i then
      bad m!"array parameter {i} is not the result: only the in-place buffer can be an array (C's buffer is copied into it at each call); return it"
  let rty ← match ← layoutOf r0 with
    | some u => pure u
    | none => pure ((← cTyOf? r0).map (·.1) |>.getD lret)
  let lib ← if sig.isEmpty then pure none else some <$> cbLibOf bad sig k args.toList
  return { fn := f, sym := sym.toString, lib, state := st?, args := args.toList, ret, rty, lps := ps.filterMap id, lret }

def cCallbackNames : CoreM (List (Name × Name × String × Nat)) := do
  return (cCallbackAttr.ext.getState (← getEnv)).2.toList.mergeSort (·.1.toString < ·.1.toString)

def cCallbacks (inp : ImportIn) (t : ImportTables) : CoreM (List Callback × ImportTables) := do
  let mut t := t
  let mut out : List Callback := []
  for (f, sym, sig, k) in ← cCallbackNames do
    let (cb, t') ← runLib inp t f (callbackOf f sym sig k)
    t := t'
    out := out ++ [cb]
  return (out, t)

def extKind (f : Name) (ps : List (Option ExtParam)) : M ExtKind := do
  let af ← attrsOf f
  let nparams := ps.length
  if let some sym := af.cffi then return ← cffiKind f sym ps
  match af.extern.bind (getExternEntryFor · `c) with
  | some (.standard _ fn) => return .standard fn
  | some (.inline _ pat) => return .inline pat
  | some .opaque | none =>
    unless ← inEnv f do fail m!"`{f}` is not in the environment: the module that declares it is not in this file's import closure"
    let sym ← match af.exportName with
      | some (.str .anonymous s) => pure s
      | some _ => fail m!"invalid export name for `{f}`"
      | none => stemOf f
    if nparams > 0 then return .lean sym
    if af.closedTerm then fail m!"reference to the closed term `{f}`"
    return .const sym af.simpleGround
  | some _ => fail m!"`{f}` has an extern implementation hpl cannot call"

def runtimeSig? (ps : List (Option ExtParam)) (sig : List Ty.Lean × Ty.Lean) : Option (List Ty.Lean × Ty.Lean) := do
  guard (ps.length == sig.1.length)
  return ((ps.zip sig.1).filterMap (fun (p, k) => p.map fun _ => k), sig.2)

def callArgs (f : Name) (ps : List (Option ExtParam)) (args : Array (Arg .pure)) (decl : Bool := false) : M (List Operand) := do
  unless ps.length == args.size do
    fail m!"call to `{f}` with {args.size} arguments, its Lean ABI takes {ps.length} (partial or over-application)"
  let g := (← read).rename f
  let live := (ps.zip args.toList).filterMap fun (p?, a) => p?.map (·, a)
  let keys := (((← signatureKeys? f ps.length).bind (runtimeSig? ps)).map (·.1)).getD []
  live.zipIdx.mapM fun ((p, a), i) =>
    useArg a p.ty (.arg g i) (if decl then some fun k => if keys[i]?.any (Boundary.erasedAt · p.ty p.ty k) then some .erased else none else none) keys[i]?

private def opaqueHandle? (source type : Lean.Expr) : LeanM (Option Lean.Expr) := do
  let mut seen : Std.HashSet Lean.Expr := {}
  let mut handle := source
  let mut t := type
  while !seen.contains t do
    seen := seen.insert t
    let root := match t with | .proj _ _ x => x | _ => t
    if let .const c _ := root then
      if (← constOf? c) matches some (.opaqueInfo _) then return some handle
    let .const c us := t.getAppFn | return none
    let some live ← trivialImpure? c | return none
    unless t.getAppNumArgs == live.numParams do return none
    let some (.ctorInfo ctor) ← constOf? live.ctorName | return none
    unless ctor.induct == c && ctor.numParams == live.numParams && ctor.levelParams.length == us.length do return none
    let ty := ctor.type.instantiateLevelParams ctor.levelParams us
    let some dom := (getParamTypes ty)[live.numParams + live.fieldIdx]? | return none
    let some field := (getParamTypes (← instForall ty t.getAppArgs))[live.fieldIdx]? | return none
    if field.hasLooseBVars then return none
    handle := if dom.consumeMData.isBVar then field.consumeMData else t
    t ← whnfOf field
  return none

mutual
private def foreignKey (source : Lean.Expr) (k : Ty.Lean) : LeanM Ty.Lean := do
  unless k.anyHead do return k
  let source := source.consumeMData
  let t ← if source.hasLooseBVars then pure source else whnfOf source
  match k with
  | .arrow a b =>
    let .forallE _ dom body _ := t | return k
    return .arrow (← foreignKey dom a) (← foreignKey body b)
  | .app h us args =>
    if k == .anyTy then
      let .const n _ := source.getAppFn | return k
      let some info ← constOf? n | return k
      unless info.type.getForallBody.isSort && info.type.getForallArity == source.getAppNumArgs do return k
      if source.hasLooseBVars then return k
      let some handle ← opaqueHandle? source t | return k
      let .const head _ := handle.getAppFn | return k
      let key := Ty.Lean.app head [] (← handle.getAppArgs.toList.mapM runtimeKey)
      return if key.closed && !key.anyHead then key else k
    unless t.isAppOfArity h args.length do return k
    return .app h us (← foreignArgs t.getAppArgs.toList args)
  | _ => catchall% return k

private def foreignArgs : List Lean.Expr → List Ty.Lean → LeanM (List Ty.Lean)
  | t :: ts, k :: ks => return (← foreignKey t k) :: (← foreignArgs ts ks)
  | _, ks => pure ks
end

private def foreignKeys (f : Name) (sig : List Ty.Lean × Ty.Lean) : LeanM (List Ty.Lean × Ty.Lean) := do
  let (ps, r) := sig
  unless r.anyHead || ps.any (·.anyHead) do return sig
  let some info ← constOf? f | return sig
  let mut t := info.type
  let mut keys := #[]
  for p in ps do
    let t' ← if t.isForall || t.hasLooseBVars then pure t else whnfOf t
    let .forallE _ dom body _ := t' | return sig
    keys := keys.push (← foreignKey dom p)
    t := body
  return (keys.toList, ← foreignKey t r)

def withLeanSig (f : Name) (ps : List (Option ExtParam)) (e : ExtFn) (sig : Bool := false) : M ExtFn := do
  let af ← attrsOf f
  let foreign := (e.kind matches .standard _ | .inline _) && af.isExtern && !af.runtime
  let keys ← signatureKeys? f ps.length
  let keys ← if foreign then keys.mapM fun s => liftM (foreignKeys f s) else pure keys
  let keys := keys.bind (runtimeSig? ps)
  let voids := ps.zipIdx.filterMap fun (p, i) => if p.isNone then some i else none
  let e := { e with keys, foreign, voids }
  let some (kinds, lps, r) := (← lty (lsigOf f ps.length)).filter (·.2.1.length == ps.length) | return e
  let live := (ps.zip lps).filterMap fun (p, l) => p.map (·, l)
  let e := { e with params := live.map fun (p, l) => { p with poly := l.bareVar }, rpoly := r.bareVar }
  return if sig then { e with tvars := kinds, lparams := live.map (·.2), lret := some r } else e

def withSig (f : Name) (ps : List (Option ExtParam)) (e : ExtFn) : M ExtFn := do
  if (← outOf? f).isSome then return e
  withLeanSig f ps e (sig := true)

def mergeExts (owner : Name) (exts : Std.HashMap Name ExtFn) (es : Array ExtFn) :
    Except Err (Std.HashMap Name ExtFn) := do
  let mut exts := exts
  for e in es do
    if let some old := exts[e.name]? then
      let combined := { old with copy := old.copy <|> e.copy }
      unless combined.identical { e with copy := e.copy <|> old.copy } do
        throwMsg m!"leaner: conflicting external contracts for `{e.name}` in `{owner}`"
      if combined.copy != old.copy then exts := exts.insert e.name combined
    else exts := exts.insert e.name e
  return exts

private def callExt (f n : Name) (kind : ExtKind) (ps : List (Option ExtParam)) (ret : Ty) : M ExtFn := do
  let int := (← read).cx.layout.pol.int && (kind matches .standard _) && (Prim.op? n matches some (.int _))
  withSig f ps { name := n, kind, params := ps.filterMap id, ret, int }

def extCall (f : Name) (args : Array (Arg .pure)) : M (Ty × Hpl.Expr) := do
  let (ps, ret) ← sigOf f
  let n := (← read).rename f
  unless (← get).exts.contains n do
    let ext ← callExt f n (← extKind f ps) ps ret
    modify fun s => { s with exts := s.exts.insert n ext }
  let xs ← callArgs f ps args
  return (ret, .prim n xs)

inductive LetRes where
  | val (ty : Ty) (e : Hpl.Expr)
  | alias (v : Var × Ty)

private def unlikelyExt (f : Name) (ps : List (Option ExtParam)) (ret : Ty) : M ExtFn := do
  match unlikelyFn f (← monoPub? f) ps ret with
  | .ok hint => withLeanSig f ps hint
  | .error why => fail why

def unlikelyCall (f : Name) (args : Array (Arg .pure)) : M (Ty × Hpl.Expr) := do
  let (ps, ret) ← sigOf f
  let xs ← callArgs f ps args
  unless (← get).exts.contains f do
    let e ← unlikelyExt f ps ret
    modify fun s => { s with exts := s.exts.insert f e }
  return (ret, .prim f xs)

def leanImpl (f : Name) : M Name := do
  let some (.standard _ sym) := (← attrsOf f).extern.bind (getExternEntryFor · `c) | return f
  let some d ← exportImpl? sym | return f
  let ad ← attrsOf d
  if d == f || ad.isExtern || ad.cffi.isSome then return f
  unless (← monoPub? d).isSome do return f
  unless (← sigOf d).1.length == (← sigOf f).1.length do return f
  return d

def satCall (f : Name) (args : Array (Arg .pure)) : M (Ty × Hpl.Expr) := do
  let af ← attrsOf f
  if af.unlikely then return ← unlikelyCall f args
  if af.cffi.isSome then return ← extCall f args
  if (← outOf? f).isSome then
    let (ps, ret) ← sigOf f
    let xs ← callArgs f ps args true
    modify fun s => { s with callees := s.callees.push f }
    return (ret, .call ((← read).rename f) xs)
  if !af.isExtern && af.isLocal then
    if let some d ← monoPub? f then
      if d.params.size > 0 then
        let (ps, ret) ← sigOf f
        let xs ← callArgs f ps args true
        modify fun s => { s with callees := s.callees.push f }
        return (ret, .call ((← read).rename f) xs)
  extCall f args

def closureSym (f : Name) (ps : List (Option ExtParam)) (ret : Ty) : M String := do
  let af ← attrsOf f
  if boxedEntry ps.length (ret != .obj) (af.isExtern || ps.any (fun p => p.all fun p => p.ty != .obj || p.borrow)) then
    return ← stemOf (Name.mkStr f "_boxed")
  match af.exportName with
  | some (.str .anonymous s) => return s
  | _ => return ← stemOf f

private def argKey (a : Arg .pure) : M Ty.Lean := do
  let .fvar fv := a | return .erasedTy
  if (← get).erasedValue fv then return .erasedTy
  if let some (x, _) := (← get).vars[fv]? then return ← keyOfVar x
  if let some st := (← get).statics[fv]? then return st.key
  if let some t := (← get).monoTys[fv]? then return ← keyFor fv t
  fail m!"missing type key for `{fv.name}`"

private def refineCallKey (x : Var) (d : LetDecl .pure) (e : Hpl.Expr) : M Unit := do
  unless e matches .call .. | .prim .. do return
  let .const f _ args := d.value | return
  if args.isEmpty || (← read).keyTypes.contains d.fvarId then return
  let key ← keyOfVar x
  unless key.anyHead do return
  let some (ps, r) ← signatureKeys? f args.size | return
  unless r.hasVar do return
  let actual ← args.toList.mapM fun a => return some (← argKey a)
  let some subst := Ty.Lean.substitution? ps r actual (some key) true | return
  let result := r.inst subst
  if result.hasVar then return
  let some k := key.mergeEvidence? result | return
  if k != key then modify fun s => { s with keys := s.keys.insert x k }

private def resultKey (f : Name) (n : Nat) (args : Array (Arg .pure)) (expected : Ty.Lean) : M Ty.Lean := do
  let some (ps, r) ← signatureKeys? f n | fail m!"missing mono signature for `{f}` at arity {n}"
  let keys ← args.mapM argKey
  let actual := (keys.extract 0 n).toList
  let constraints := (ps.zip actual).map fun (p, k) =>
    if k == .erasedTy || k.anyHead || p.anyHead || p == k then none else some k
  let some (_, result) := Ty.Lean.specialize? ps r constraints none
    | fail m!"inconsistent arguments for `{f}` at arity {n}"
  let rest := (keys.extract n).toList
  let rec complete (t : Ty.Lean) (xs : List Ty.Lean) : M Ty.Lean := do
    if t == .anyTy || t matches .var _ then return .arrows xs expected
    let _ :: xs := xs | return t
    let .arrow dom body := t | fail m!"over-application of `{f}` returns `{t.render}`, expected a function"
    return .arrow dom (← complete body xs)
  complete result rest

def partialOrOver (decl : LetDecl .pure) (f : Name) (args : Array (Arg .pure)) : M LetRes := do
  let (ps, ret) ← sigOf f
  let n := ps.length
  if args.size < n then
    if (ps.take args.size).any (·.isNone) then fail m!"partial application of `{f}` that supplies its `void` parameter"
    let g := (← read).papRename f
    let xs ← args.zipIdx.mapM fun (a, i) => useArg a .obj (.capture g i)
    let af ← attrsOf f
    if !af.isExtern && af.isLocal && (← monoPub? f).isSome then
      modify fun s => { s with callees := s.callees.push f }
    if g == f && (af.isExtern || !af.isLocal) && !(← get).exts.contains f then
      if let some kind ← (try some <$> extKind f ps catch _ => pure none) then
        if kind matches .standard _ | .inline _ | .lean _ then
          let ext ← if af.unlikely then unlikelyExt f ps ret else callExt f f kind ps ret
          modify fun s => { s with exts := s.exts.insert f ext }
    return .val .obj (.pap g (← closureSym f ps ret) n xs.toList)
  let (ty, e) ← satCall f (args.extract 0 n)
  unless ty == .obj do fail m!"call to `{f}` with {args.size} arguments, it takes {n} and returns a value that is not a function"
  let r ← preLet (← resultKey f n args (← keyFor decl.fvarId decl.type)) .obj e
  let rest ← (args.extract n).zipIdx.mapM fun (a, i) => useArg a .obj (.applyArg i)
  return .val .obj (.ap (.of r) rest.toList)

def checkBuiltin (t : Name) (what : String) : M Unit := do
  if opaqueTypes.contains t then fail m!"{what} of the builtin type `{t}`"

def checkLayoutType (t : Name) (what : String) : M Unit := do
  checkBuiltin t what
  if let some (.inductInfo iv) ← constOf? t then
    if ← implCellsF iv then fail m!"{what} of `{t}` by its declared constructors: Lean's cells are those of `{t}._impl` (computed fields)"

def slotOf (info : CtorInfo) (field : CtorFieldInfo) : M (Option (Slot × Ty)) := do
  match ctorSlot info field, field with
  | some (.obj i), _ => return some (.obj i, .obj)
  | some (.usize i), _ => return some (.usize i, .usize)
  | some (.scalar w off (some ty)), _ => return some (.scalar w off ty, ty)
  | some (.scalar ..), .scalar _ _ t => fail m!"constructor field of type `{t}`"
  | some (.scalar ..), _ | none, _ => return none

def bindField (fv : FVarId) (mono : Lean.Expr) (info : CtorInfo) (field : CtorFieldInfo) (base : Var) : M Unit := do
  match ← slotOf info field with
  | some (s, ty) =>
    let x ← preLet (← keyFor fv mono) ty (.proj s (.of base))
    hint x ty fv mono
    alias fv (x, ty)
  | none => alias fv (← preLet .erasedTy .obj (.lit .erased), .obj)

def importCtor (decl : LetDecl .pure) (cv : ConstructorVal) (args : Array (Arg .pure)) : M LetRes := do
  checkLayoutType cv.induct "construction of a value"
  if let some info ← trivialImpure? cv.induct then
    match args[cv.numParams + info.fieldIdx]! with
    | .fvar fv => return .alias (← useVar fv)
    | _ => return .val .obj (.lit .erased)
  let it ← nameImpure cv.induct
  if isScalarImpure it then
    let some ty := ofImpure? it | fail m!"enumeration `{cv.induct}` of impure type `{it}`"
    return .val ty (.lit (.int ty cv.cidx))
  let ⟨info, fields⟩ ← ctorLayout cv.name
  let fargs := args.extract cv.numParams
  unless fargs.size == fields.size do
    fail m!"constructor `{cv.name}` applied to {fargs.size} fields, it has {fields.size} (in `{decl.binderName}`)"
  let mut out := #[]
  for (field, a) in fields.zip fargs, i in [:fields.size] do
    if let some (s, ty) ← slotOf info field then
      let use ← if ty != .obj && (← argKey a) == .anyTy then do
        let some ts ← Shape.fieldShapes decl.type cv.name | pure none
        ts[i]?.mapM fun t => liftM (runtimeKey t)
      else pure none
      out := out.push (s, ← useArg a ty (.field info.cidx s) (use := use))
  return .val .obj (.ctor info.cidx info.size info.usize info.ssize out.toList)

def staticArray? (f : Name) : LeanM (Option (Ty × Array Nat)) := do
  let af ← attrsOf f
  if af.isExtern || af.init || af.implementedBy.isSome then return none
  let some d ← monoPub? f | return none
  let .code c := d.value | return none
  if !d.params.isEmpty then return none
  let rec go (c : Compiler.LCNF.Code .pure) (lits : Std.HashMap FVarId (Ty × Nat)) (arrs : Std.HashMap FVarId (Array (Ty × Nat))) : Option (Array (Ty × Nat)) :=
    match c with
    | .let decl k =>
      match decl.value with
      | .lit (.uint32 v) => go k (lits.insert decl.fvarId (.u32, v.toNat)) arrs
      | .lit (.uint64 v) => go k (lits.insert decl.fvarId (.u64, v.toNat)) arrs
      | .lit (.usize v) => go k (lits.insert decl.fvarId (.usize, v.toNat)) arrs
      | .lit (.nat _) => go k lits arrs
      | .const ``Float.ofBits _ #[.fvar b] => do
        let (.u64, v) ← lits[b]? | none
        if (v >>> 52) % 2048 == 2047 && v % 2 ^ 52 != 0 then none
        go k (lits.insert decl.fvarId (.f64, v)) arrs
      | .const ``Float32.ofBits _ #[.fvar b] => do
        let (.u32, v) ← lits[b]? | none
        if (v >>> 23) % 256 == 255 && v % 2 ^ 23 != 0 then none
        go k (lits.insert decl.fvarId (.f32, v)) arrs
      | .const ``Array.mkEmpty _ #[_, _] => go k lits (arrs.insert decl.fvarId #[])
      | .const g _ #[_, .fvar a, .fvar x] => do
        if Prim.op? g != some (.arr .arr .push) then none
        let xs ← arrs[a]?
        let l ← lits[x]?
        go k lits (arrs.insert decl.fvarId (xs.push l))
      | _ => none
    | .return fv => arrs[fv]?
    | _ => none
  let some xs := go c {} {} | return none
  let some (t, _) := xs[0]? | return none
  if xs.size > 4096 || !xs.all (·.1 == t) then return none
  return some (t, xs.map (·.2))

def copyableType (t : Lean.Expr) (fuel : Nat := 8) : LeanM Bool := do
  match _h : t.consumeMData with
  | .app (.const ``Leaner.unique _) a => copyableType a fuel
  | t =>
  let .const n us := t.getAppFn | return false
  if [``Array, ``ByteArray, ``FloatArray, ``String].contains n then return true
  if [``Nat, ``Int, ``Thunk, ``Task].contains n then return false
  match ← constOf? n with
  | some (.inductInfo _) => return (← trivialImpure? n).isNone
  | some ci@(.defnInfo _) => if fuel == 0 then return false else copyableType ((ci.instantiateValueLevelParams! us).beta t.getAppArgs) (fuel - 1)
  | _ => return false
termination_by (fuel, sizeOf t)

def spineOf (t : Lean.Expr) (fuel : Nat := 8) : LeanM (List (Nat × List Nat)) := do
  let t := t.consumeMData
  let t := t.instantiate ((List.range t.looseBVarRange).toArray.map fun i => mkConst (.num `_hpl_bv i))
  let .const n us := t.getAppFn | return []
  if [``Nat, ``Int].contains n then return []
  match ← constOf? n with
  | some ci@(.defnInfo _) => if fuel == 0 then return [] else spineOf ((ci.instantiateValueLevelParams! us).beta t.getAppArgs) (fuel - 1)
  | some (.inductInfo ii) =>
    if (← attrsOf n).isStructure || ii.numIndices != 0 || t.getAppNumArgs != ii.numParams || (← implCellsF ii) then return []
    let mut out := []
    for (c, cidx) in ii.ctors.zipIdx do
      let some (.ctorInfo ci) ← constOf? c | return []
      let ⟨_, layout⟩ ← ctorLayout c
      let mut ty := ci.type.instantiateLevelParams ci.levelParams us
      for a in t.getAppArgs do
        let .forallE _ _ b _ := ty | return []
        ty := b.instantiate1 a
      let mut slots := []
      let mut objs := false
      for (fi, j) in layout.toList.zipIdx do
        let .forallE _ dom b _ := ty | return []
        if let .object i _ := fi then
          objs := true
          let dom := dom.consumeMData
          if dom.getAppFn.isConstOf n && dom.getAppArgs == t.getAppArgs then slots := slots ++ [i]
        ty := b.instantiate1 (mkConst (.num `_hpl_field j))
      if objs then out := out ++ [(cidx, slots)]
    return if out.any (!·.2.isEmpty) && out.all (·.2.all (· < 64)) then out else []
  | _ => return []
termination_by fuel

def copyRefusal (decl : Name) (rm what : String) (t : Lean.Expr) : LeanM Hpl.Fail := do
  let ty ← ppText t
  return .annot .annotNotCopyable (toString decl) s!"{what} has type `{ty}`, whose values hpl cannot copy when shared (a big number, closure, thunk, task, reference or unknown type)" rm s!"remove `{rm}`"

private def notCopyable (decl : Name) (rm what : String) (t : Lean.Expr) : LeanM α := do
  throw (.fail (← copyRefusal decl rm what t))

def copySpine (decl : Name) (t : Lean.Expr) : LeanM (List (Nat × List Nat)) := do
  unless ← copyableType t do notCopyable decl "copy" "`copy`'s argument" t
  spineOf t

def litConst? (f : Name) (fuel : Nat := 4) : LeanM (Option (Array (LetDecl .pure) × FVarId)) := do
  let af ← attrsOf f
  if fuel == 0 || !af.isLocal || af.isExtern || af.init then return none
  let some d ← monoPub? f | return none
  let .code c := d.value | return none
  if !d.params.isEmpty then return none
  let scalar (t : Lean.Expr) := [``Float, ``Float32, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Bool].any (t == .const · [])
  let mut c := c
  let mut ds := #[]
  for _ in [0:9] do
    match c with
    | .return fv => return some (ds, fv)
    | .let d k =>
      let ok ← match d.value with
        | .lit (.str _) => pure false
        | .lit _ => pure true
        | .const g _ args =>
          if (← attrsOf g).isLocal then (if args.isEmpty then (·.isSome) <$> litConst? g (fuel - 1) else pure false)
          else pure (scalar d.type)
        | _ => pure false
      unless ok do return none
      ds := ds.push d
      c := k
    | _ => return none
  return none
termination_by fuel

def cloConst? (f : Name) : LeanM (Option (Array (LetDecl .pure) × FVarId)) := do
  let af ← attrsOf f
  if !af.isLocal || af.isExtern || af.init then return none
  let some d ← monoPub? f | return none
  let .code c := d.value | return none
  if !d.params.isEmpty then return none
  let mut c := c
  let mut ds := #[]
  let mut fns := false
  for _ in [0:17] do
    match c with
    | .return fv => return if fns then some (ds, fv) else none
    | .let d k =>
      let .const g _ args := d.value | return none
      if let some (.ctorInfo cv) ← constOf? g then
        if [``Int, ``Array, ``ByteArray, ``FloatArray].contains cv.induct then return none
      else
        let some gd ← monoPub? g | return none
        let ag ← attrsOf g
        unless ag.isLocal && !ag.isExtern && args.isEmpty && !gd.params.isEmpty do return none
        fns := true
      ds := ds.push d
      c := k
    | _ => return none
  return none

private def scrutinee (fv : FVarId) (want : Ty) (use : Option Ty.Lean := none) : M Var := do
  let (x, t) ← useVar fv
  if want == .obj && t == .obj && (← read).keyTypes[fv]? == some anyExpr && (← keyOfVar x) == .anyTy then
    return ← preLet .anyTy .obj (.var (.of x))
  coerce x t want .scrut (use := use)

private def noteReceiver (x : Var) (ctor : Name) (fieldKey : Nat → M (Option Ty.Lean)) : M Unit := do
  unless (← keyOfVar x) == .anyTy do return
  let some (head, arity, fields) ← Shape.fieldTemplate ctor
    | fail m!"missing field types for `{ctor}`"
  let mut subst : Ty.Lean.Subst := []
  if arity != 0 then
    for field in fields, i in [:fields.size] do
      let pattern ← runtimeKey field
      unless pattern.hasVar do continue
      let some key ← fieldKey i | continue
      let some next := Ty.Lean.matchKey? subst pattern key true
        | fail m!"inconsistent types for field {i} of `{ctor}`"
      subst := next
  let owner ← runtimeKey (mkAppN (mkConst head) (Array.ofFn fun i : Fin arity => Shape.placeholder i))
  let params := (List.range arity).map fun i => (subst.lookup i).getD Ty.Lean.anyTy
  let prev := (← get).receivers.getD x .anyTy
  let some key := prev.mergeEvidence? (owner.inst params)
    | fail m!"incompatible projections from x_{x} at `{ctor}`"
  modify fun s => { s with receivers := s.receivers.insert x key }

partial def importLet (decl : LetDecl .pure) : M LetRes := do
  if let .const f _ #[] := decl.value then
    if let some (ds, r) ← (do if let some r ← litConst? f then pure (some r) else cloConst? f) then
      let (v, n) ← withDecl f do
        let mut known := {}
        for d in ds do
          match ← withReader ({ · with known }) (importLet d) with
          | .alias v => alias d.fvarId v
          | .val ty e =>
            alias d.fvarId (← preLet (← keyFor d.fvarId d.type) ty e, ty)
            if let .lit (.bool b) := e then known := known.insert d.fvarId b
        return (← useVar r, (← get).natLits[r]?)
      if let some n := n then modify fun s => { s with natLits := s.natLits.insert decl.fvarId n }
      return .alias v
  match decl.value with
  | .lit (.nat n) =>
    modify fun s => { s with natLits := s.natLits.insert decl.fvarId n }
    return .val .obj (.lit (.nat n))
  | .lit (.uint8 v) => return .val .u8 (.lit (.int .u8 v.toNat))
  | .lit (.uint16 v) => return .val .u16 (.lit (.int .u16 v.toNat))
  | .lit (.uint32 v) => return .val .u32 (.lit (.int .u32 v.toNat))
  | .lit (.uint64 v) => return .val .u64 (.lit (.int .u64 v.toNat))
  | .lit (.usize v) => return .val .usize (.lit (.int .usize (Ty.usize.wrapOn (← read).cx.cfg.target.bits v.toNat)))
  | .lit (.str s) => return .val .obj (.lit (.str s))
  | .const ``Bool.true [] #[] => return .val .bool (.lit (.bool true))
  | .const ``Bool.false [] #[] => return .val .bool (.lit (.bool false))
  | .const f _ args =>
    let staticRead? : Option (FVarId × Option (Arg .pure) × Arg .pure) :=
      match Prim.op? f, args with
      | some (.arr .arr .get!), #[_, d, .fvar a, i] => some (a, some d, i)
      | some (.arr .arr .get), #[_, .fvar a, i, _] => some (a, none, i)
      | _, _ => none
    if let some (a, d?, i) := staticRead? then
        if let some st := (← get).statics[a]? then
          let some elemKey := st.key.elem? | fail m!"static array `{st.name}` has no element type in `{st.key.render}`"
          let g ← freshName (.str st.name (if d?.isSome then "_hpl_static_get" else "_hpl_static_at"))
          unless (← get).exts.contains g do
            let ext := { name := g, kind := .static (← stemOf st.name) st.elem st.vals,
                         params := [{ ty := st.elem, borrow := false, erased := false }, { ty := .obj, borrow := true, erased := false }],
                         ret := st.elem, total := d?.isNone, keys := some ([elemKey, .natTy], elemKey) : ExtFn }
            modify fun s => { s with exts := s.exts.insert g ext }
          let dv ← match d? with
            | some d => useArg d st.elem (.arg g 0)
            | none => Operand.of <$> preLet elemKey st.elem (.lit (match st.elem with | .f64 => .f64 0 | .f32 => .f32 0 | t@(.bool ..) | t@(.u8 ..) | t@(.u16 ..) | t@(.u32 ..) | t@(.u64 ..) | t@(.usize ..) | t@(.obj ..) | t@(.int ..) | t@(.struct ..) | t@(.arr ..) | t@(.adt ..) | t@(.sum ..) | t@(.u128 ..) => .int t 0))
          return .val st.elem (.prim g [dv, ← useArg i .obj (.arg g 1)])
    if let some (ty, lit) ← foldFloat? f args then return .val ty (.lit lit)
    if let some (.ctorInfo cv) ← constOf? f then
      if [``Int, ``Array, ``ByteArray, ``FloatArray, ``String, ``Task, ``Thunk, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Float, ``Float32].contains cv.induct then
        if args.size != (← sigOf f).1.length then return ← partialOrOver decl f args
        let (ty, e) ← satCall (if f == ``Array.mk then ``List.toArrayImpl else f) args
        return .val ty e
      return ← importCtor decl cv args
    let f ← leanImpl f
    let (ps, _) ← sigOf f
    let r ← if args.size != ps.length then partialOrOver decl f args else do
      let (ty, e) ← satCall f args
      pure (.val ty e)
    if copyPrim f then
      if let .val _ (.call ..) := r then return r
      let tys := (← get).monoTys
      let k ← if Prim.isRedArg f then pure ((← originOf? f).bind (·.argOf? 1)) else pure (some 1)
      let t := match (k.bind (args[·]?) : Option (Arg .pure)) with
        | some (.fvar fv) => tys.getD fv (.const ``lcAny [])
        | _ => .const ``lcAny []
      let sp ← copySpine (← read).decl t
      if let .val ty (.prim g xs) := r then
        if !sp.isEmpty then
          if let some ext := (← get).exts.get? g then
            let n := spineCopyName false sp
            let exts ← MonadExcept.ofExcept (mergeExts (← read).decl (← get).exts #[{ ext with name := n }])
            modify fun s => { s with exts }
            return .val ty (.prim n xs)
    return r
  | .fvar fv args =>
    let (x, t) ← useVar fv
    let c ← coerce x t .obj .applyFn
    return .val .obj (.ap (.of c) (← args.zipIdx.mapM fun (a, i) => useArg a .obj (.applyArg i)).toList)
  | .proj typeName i fv =>
    if let some info ← trivialImpure? typeName then
      if info.fieldIdx == i then return .alias (← useVar fv)
      return .val .obj (.lit .erased)
    checkLayoutType typeName "projection out"
    let some (.inductInfo { ctors := [c], .. }) ← constOf? typeName
      | fail m!"projection out of `{typeName}`, which is not a structure"
    let ⟨info, fields⟩ ← ctorLayout c
    let some field := fields[i]? | fail m!"projection {i} out of `{typeName}`"
    let base ← scrutinee fv .obj
    match ← slotOf info field with
    | some (s, ty) =>
      noteReceiver base c fun j => if j == i then some <$> keyFor decl.fvarId decl.type else pure none
      return .val ty (.proj s (.of base))
    | none => return .val .obj (.lit .erased)
  | .erased => return .val .obj (.lit .erased)

private def jumpFacts (known : PersistentHashMap FVarId Bool) (lits : Std.HashMap FVarId Nat)
    (args : Array (Arg .pure)) : Jump :=
  ⟨args.map (fun
    | .fvar x => (known.find? x).map Sum.inr <|> lits[x]?.map Sum.inl
    | .type .. | .erased => none), known⟩

private def joinFacts (j : JoinId) (vars : Std.HashMap FVarId (Var × Ty))
    (known : PersistentHashMap FVarId Bool) (jumps : List Jump) : Jump :=
  match jumps with
  | [] => ⟨#[], known⟩
  | first :: rest =>
    let args := first.args.mapIdx fun i a => if rest.all (·.args[i]? == some a) then a else none
    let common := PersistentHashMap.foldlNewEntries (fun m x b =>
      if vars[x]?.any (·.1 < j) && rest.all (·.known.find? x == some b) then m.insert x b else m)
      first.known known known
    ⟨args, common⟩

def tagArg? (v : LetValue .pure) : Option FVarId :=
  match v with
  | .const ``getObjTagNat _ args => if let some (Arg.fvar y) := (args[1]? : Option (Arg .pure)) then some y else none
  | _ => none

def tagCtors? (fv : FVarId) : M (Option (Name × List Name)) := do
  let some t := (← get).monoTys[fv]? | return none
  let .const c _ := t.getAppFn | return none
  let some (.inductInfo iv) ← constOf? c | return none
  if iv.numCtors == 1 || isRuntimeBuiltinType c || opaqueTypes.contains c || (← trivialImpure? c).isSome then return none
  return some (c, iv.ctors)

def importCasesOn (typeName : Name) (discr : FVarId)
    (arms : List (Name × (Bool → Var → CtorInfo → Array CtorFieldInfo → M Hpl.Code))) (dflt : Option (M Hpl.Code)) : M Hpl.Code := do
  checkBuiltin typeName "`cases` on a value"
  let it ← nameImpure typeName
  let scalar := isScalarImpure it
  let want ← if typeName == ``Bool then pure .bool
    else if scalar then
      match ofImpure? it with
      | some t => pure t
      | none => fail m!"`cases` on `{typeName}` of impure type `{it}`"
    else pure .obj
  let x ← scrutinee discr want (if want == .obj then none else some (.const typeName))
  let pre ← takePre
  let some (.inductInfo _) ← constOf? typeName | fail m!"`cases` on `{typeName}`, which is not an inductive type"
  let some cells ← runtimeInductive? typeName
    | fail m!"`cases` on `{typeName}`: Lean implements its `casesOn` by other code, and `{typeName}._impl` does not mirror its constructors"
  let layouts : Array CtorLayout ← cells.ctors.toArray.mapM fun c => ctorLayout c
  unless scalar do
    if let some fact := discriminantShape? (layouts.map (·.ctorInfo)) then
      modify fun s => { s with shapes := s.shapes.push (x, fact) }
  let mut out := #[]
  for (ctor, arm) in arms do
    let some (.ctorInfo cv) ← constOf? ctor | fail m!"`cases` alternative `{ctor}` is not a constructor"
    let some ⟨info, fs⟩ := layouts[cv.cidx]? | fail m!"`cases` alternative `{ctor}` has no cell in `{cells.name}`"
    unless scalar do
      modify fun s => { s with shapes := s.shapes.push (x, .ctor cv.cidx info.size info.usize info.ssize) }
    out := out.push (cv.cidx, ← arm scalar x info (fs.extract (fs.size - cv.numFields)))
  let d ← dflt.mapM id
  return Hpl.Code.wrapPlainArr pre (.cases (.of x) out.toList d)

def importAlt (typeName : Name) (discr : FVarId) (ctor : Name) (ps : Array (Param .pure)) (body : M Hpl.Code)
    (scalar : Bool) (x : Var) (info : CtorInfo) (fields : Array CtorFieldInfo) : M Hpl.Code := do
  unless fields.size == ps.size do fail m!"`cases` alternative `{ctor}` binds {ps.size} fields of {fields.size}"
  unless scalar do
    noteReceiver x ctor fun i => ps[i]?.mapM fun p => keyFor p.fvarId p.type
  for (p, field) in ps.zip fields do
    if scalar then
      match field with
      | .erased | .void => alias p.fvarId (← preLet .erasedTy .obj (.lit .erased), .obj)
      | _ => fail m!"enumeration constructor `{ctor}` with a relevant field"
    else bindField p.fvarId p.type info field x
  let binds ← takePre
  let k0 := (← read).known
  let known := if typeName == ``Bool then k0.insert discr (ctor == ``Bool.true) else k0
  return Hpl.Code.wrapPlainArr binds (← withReader ({ · with known }) body)

def importCode (c : Compiler.LCNF.Code .pure) : M Hpl.Code := Lcnf.walk (ρ := Unit) (γ := M Hpl.Code) (fun _ _ fc => match fc with
  | .let decl k => do
    if let .const ``ST.Internal.Void.mk _ _ := decl.value then
      if decl.type == .const ``lcVoid [] then
        modify fun s => { s with monoTys := s.monoTys.insert decl.fvarId decl.type }
        return ← k ()
    if let .const f _ args := decl.value then
      if args.isEmpty then if let some (elem, vals) ← staticArray? f then
        let (ret, e) ← extCall f #[]
        let key ← keyFor decl.fvarId decl.type
        modify fun s => { s with statics := s.statics.insert decl.fvarId { name := f, key, elem, vals, ret, e } }
        return ← k ()
    if let some y := tagArg? decl.value then
      if let some (c, ctors) ← tagCtors? y then
        let j ← freshJ
        let r ← bindVar decl.fvarId .obj decl.binderName
        hint r .obj decl.fvarId decl.type
        let arm := fun (_ : Bool) (_ : Var) (info : CtorInfo) (_ : Array CtorFieldInfo) => do
          let n ← fresh
          return Hpl.Code.let n (.stated .natTy .obj) false (.lit (.nat info.cidx)) (.jmp j [.of n])
        let cs ← importCasesOn c y (ctors.map (·, arm)) none
        return .jp j [(r, .stated (← keyOfVar r) .obj)] {} (← k ()) cs
    match ← importLet decl with
    | .alias v =>
      alias decl.fvarId v
      return Hpl.Code.wrapPlainArr (← takePre) (← k ())
    | .val ty e =>
      let pre ← takePre
      let x ← bindVar decl.fvarId ty decl.binderName
      modify fun s => match originOf s e with
        | some o => { s with origins := s.origins.insert x o }
        | none => s
      hint x ty decl.fvarId decl.type
      refineCallKey x decl e
      let known0 := (← read).known
      let known := match e with
        | .lit (.bool b) => known0.insert decl.fvarId b
        | _ => known0
      return Hpl.Code.wrapPlainArr pre (.let x (.stated (← keyOfVar x) ty) false e (← withReader ({ · with known }) (k ())))
  | .jp (.mk fvarId _ params _ _) b k => do
    let j ← freshJ
    let ps ← params.toList.mapM fun p => do
      if p.type == .const ``lcVoid [] then
        modify fun s => { s with monoTys := s.monoTys.insert p.fvarId p.type }
        return none
      let ty ← tyOrFail p.type m!"join point parameter `{p.binderName}`"
      let x ← bindVar p.fvarId ty p.binderName
      hint x ty p.fvarId p.type
      return some (x, Place.TL.stated (← keyOfVar x) ty)
    modify fun s => { s with jps := s.jps.insert fvarId (j, ps.map (·.map (·.2))) }
    let next ← k ()
    let jumps ← modifyGet fun s => (s.incoming.getD fvarId [],
      { s with jps := s.jps.erase fvarId, incoming := s.incoming.erase fvarId })
    let facts := joinFacts j (← get).vars (← read).known jumps
    let mut known := facts.known
    for p in params, a in facts.args do
      match a with
      | some (.inl n) => modify fun s => { s with natLits := s.natLits.insert p.fvarId n }
      | some (.inr v) => known := known.insert p.fvarId v
      | none => pure ()
    let body ← withReader ({ · with known }) (b ())
    return .jp j (ps.filterMap id) {} body next
  | .jmp fv args => do
    let some (j, tys) := (← get).jps[fv]? | fail m!"jump to unknown join point"
    unless tys.length == args.size do fail m!"jump with {args.size} arguments to a join point of {tys.length}"
    let jump := jumpFacts (← read).known (← get).natLits args
    modify fun s => { s with incoming := s.incoming.insert fv (jump :: s.incoming.getD fv []) }
    let live := (tys.zip args.toList).filterMap fun (t, a) => t.map (·, a)
    let xs ← live.zipIdx.mapM fun ((t, a), i) => useArg a t (.join j i)
    return Hpl.Code.wrapPlainArr (← takePre) (.jmp j xs)
  | .cases (.mk typeName _ discr _) alts => do
    if let some info ← trivialImpure? typeName then
      let [(.alt _ ps _, k)] := alts.toList | fail m!"`cases` on the trivial structure `{typeName}` with several alternatives"
      for h : idx in [0:ps.size] do
        if idx == info.fieldIdx then alias ps[idx].fvarId (← useVar discr)
        else alias ps[idx].fvarId (← preLet .erasedTy .obj (.lit .erased), .obj)
      let pre ← takePre
      return Hpl.Code.wrapPlainArr pre (← k ())
    let arms := alts.toList.filterMap fun (a, k) => match a with
      | .alt ctor ps _ => some (ctor, importAlt typeName discr ctor ps (k ()))
      | .default _ => none
    let dflt := alts.toList.findSome? fun (a, k) => match a with
      | .default _ => some (k ())
      | .alt .. => none
    importCasesOn typeName discr arms dflt
  | .ret fv => do
    let y ← useArg (.fvar fv) (← read).ret .ret (use := (← read).retKey)
    return Hpl.Code.wrapPlainArr (← takePre) (.ret y)
  | .unreach _ => return .unreachable
  | .fun .. => fail m!"local function (closure); {subsetNote}") () c

def resultType : Nat → Lean.Expr → Lean.Expr
  | n + 1, .forallE _ _ b _ => resultType n b
  | _, t => t

def typeMode (t : Lean.Expr) : Mode × List Lean.Expr :=
  let (m, core) := strip t {}
  if core.isAppOfArity ``Prod 2 || core.isAppOfArity ``MProd 2 then
    let cs := chain core
    let ss := cs.map (strip · {})
    ({ m with comps := if ss.any (·.1.unique) then ss.map (·.1.unique) else [] }, ss.map (·.2))
  else (m, [core])
where
  strip (t : Lean.Expr) (m : Mode) : Mode × Lean.Expr :=
    let m := if isMarkedBorrowed t then { m with borrow := true } else m
    match t with
    | .mdata _ e => strip e m
    | .app (.const ``Leaner.unique _) a => strip a { m with unique := true }
    | _ => (m, t)
  chain (c : Lean.Expr) : List Lean.Expr :=
    match c with
    | .app (.app (.const ``Prod _) a) b | .app (.app (.const ``MProd _) a) b => a :: chain b
    | _ => [c]

def fieldHasUnique (t : Lean.Expr) : LeanM Bool := do
  let mut seen : NameSet := {}
  let mut todo := t.getUsedConstants.toList
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    if let some (.inductInfo iv) ← constOf? c then
      for k in iv.ctors do
        if let some ci ← constOf? k then
          if (ci.type.find? (·.isConstOf ``Leaner.unique)).isSome then return true
          todo := ci.type.getUsedConstants.toList ++ todo
  return false

def readModes (n : Name) (np : Nat) : LeanM (Array Mode × Mode × Bool) := do
  let an ← attrsOf n
  let inpl := an.noAlloc || an.nonblocking
  let some ci ← constOf? n | return (Array.replicate np {}, {}, inpl)
  let mut t := ci.type
  let mut ms := #[]
  let mut resid := []
  for _ in [0:np] do
    let .forallE _ d b _ := t | do
      if (t.find? (·.isConstOf ``Leaner.unique)).isSome then
        throw (.fail (.annot .annotUnmapped (toString n) s!"its type has fewer binders ({ms.size}) than the compiled function has parameters ({np})" "unique" s!"remove the annotations of `{n}`"))
      return (Array.replicate np {}, {}, inpl)
    let (m, r) := typeMode d
    for (u, ct) in m.comps.zip r do
      if u && ![``Nat, ``Int].any (ct.consumeMData.isConstOf ·) && !(← copyableType ct) then
        notCopyable n "unique" s!"a `unique` component of parameter {ms.size}" ct
    ms := ms.push (← withSpine m r); resid := resid ++ r; t := b
  let (rm, rr) := typeMode t
  let rm ← withSpine rm rr
  for r in resid ++ rr do
    if (r.find? (·.isConstOf ``Leaner.unique)).isSome || (← fieldHasUnique r) then
      throw (.fail (.annot .annotNested (toString n) "`unique` inside a type argument, field or function type" "unique" "remove that `unique` (only a whole parameter or result, or a Prod component of one, can be unique)"))
  return (ms, rm, inpl)
where
  withSpine (m : Mode) (r : List Lean.Expr) : LeanM Mode := do
    let ss ← if m.unique then (match r with | [t] => return [← spineOf t] | _ => return [])
      else (m.comps.zip r).mapM fun (u, t) => if u then spineOf t else pure []
    return if ss.any (!·.isEmpty) then { m with spine := ss } else m

private def mapReadTypes (c : Compiler.LCNF.Code .pure) (types : MapLoop.KeyTypes) (refine : KeyTypes) : LeanM KeyTypes := do
  if types.reads.isEmpty then return types.vars
  let (_, vars) ← Lcnf.foldM (fun (reads, vars) node => do
    let (reads, vars) ← MapLoop.foldFields node
      (fun (rs, vs) x => if rs.contains x then vs[x]? else none)
      (fun (rs, vs) x t => if vs.contains x then (rs, vs) else (rs.insert x, vs.insert x t)) (reads, vars)
    let .let d _ := node | return (reads, vars)
    if vars.contains d.fvarId then return (reads, vars)
    let .const f _ args := d.value | return (reads, vars)
    unless args.any (fun a => match a with | .fvar x => reads.contains x | _ => false) &&
        (d.type.find? (·.isConstOf ``lcAny)).isSome do return (reads, vars)
    let some (ps, r) ← signatureKeys? f args.size | return (reads, vars)
    unless r.hasVar do return (reads, vars)
    let evidence ← args.toList.mapM fun a => do
      let .fvar x := a | return none
      unless reads.contains x do return none
      let some ty := vars[x]? | return none
      return some (← runtimeKey ty)
    let some subst := Ty.Lean.substitution? ps r evidence none | return (reads, vars)
    let original ← runtimeKey (refine.getD d.fvarId d.type)
    let some prior := Ty.Lean.substitution? [] r [] (some original) | return (reads, vars)
    let updated := prior.mapIdx fun i k => match subst[i]? with
      | some t => if t.hasVar then k else t
      | none => k
    let some key := Ty.Lean.mergeEvidence? (← runtimeKey d.type) (r.inst updated) | return (reads, vars)
    if key == original then return (reads, vars)
    let some ty := key.expr? | return (reads, vars)
    return (reads.insert d.fvarId, vars.insert d.fvarId ty)) (Std.HashSet.ofArray types.reads, types.vars) c
  return vars

def _root_.Hpl.MapLoop.keyTypes : Array (Compiler.LCNF.Decl .pure) → LeanM MapLoop.Keys :=
  MapLoop.keyTypesWith (fun c t => mapReadTypes c t {})

def _root_.Hpl.MapLoop.standaloneKeys :
    Compiler.LCNF.Decl .pure → (Name → LeanM (Option (Compiler.LCNF.Decl .pure))) → LeanM MapLoop.KeyTypes :=
  MapLoop.standaloneKeysWith (fun c t => mapReadTypes c t {})

def sharedKeys (d : Compiler.LCNF.Decl .pure) (types : MapLoop.KeyTypes) : LeanM (Std.HashMap FVarId Lean.Expr) := do
  let .code c := d.value | return {}
  sharedTypes c d.params types.vars

def importDeclWith (cx : ImportCx) (d : Compiler.LCNF.Decl .pure)
    (refine : Std.HashMap FVarId Lean.Expr := {}) (rret : Option Lean.Expr := none) (rename : Name → Name := id)
    (name : Name := d.name) (papRename : Name → Name := id) (types : Option MapLoop.KeyTypes := none)
    (shared : Option (Std.HashMap FVarId Lean.Expr) := none) (made : List (Name × Made) := []) (mapLoop : Option Bool := none) : TablesM (Hpl.Decl × Array Name × Array ExtFn) := do
  let mapLoop ← match mapLoop with
    | some b => pure b
    | none => do pure ((← outOf? d.name).isSome || (← MapLoop.isLoop d monoDecl?))
  let types ← match types with
    | some t => pure t
    | none => MapLoop.standaloneKeys d monoDecl?
  let go : M Hpl.Decl := do
    let .code code := d.value | fail m!"it has no LCNF body (`@[extern]` or opaque)"
    let lps := d.params.toList.filter (·.type != .const ``lcVoid [])
    for p in d.params do if p.type == .const ``lcVoid [] then modify fun s => { s with monoTys := s.monoTys.insert p.fvarId p.type }
    let ps ← lps.mapM fun p => do
      let ty ← tyOrFail p.type m!"parameter `{p.binderName}`"
      let x ← bindVar p.fvarId ty p.binderName
      hint x ty p.fvarId p.type
      return (x, ty)
    let ps ← (lps.zip ps).mapM fun (p, x, t) => do
      let ty := if (← keyOfVar x) == .anyTy then anyExpr else refine.getD p.fvarId p.type
      return (x, t, t == .int || t == .obj && ty.consumeMData != .const ``Nat [] && !(← copyableType ty))
    let retMono := resultType d.params.size d.type
    let ret ← if retMono.isVoid then pure Ty.obj else tyOrFail retMono m!"the result"
    let borrows ← if (← outOf? d.name).isSome then
      pure <| ((← sigOf d.name).1.filterMap id).map (·.borrow)
    else do
      let some (sigParams, sigType) ← (do
          if let some ld ← localImpure? d.name then return some ld
          if ← isLocalM d.name then return none
          return (← impureSig? d.name).map fun s => (s.params, s.type)) | fail m!"Lean produced no impure declaration for it"
      let sigPs := sigParams.toList.filter (·.type != ImpureType.void)
      unless sigPs.length == ps.length &&
          (sigPs.zip ps).all (fun (p, _, t, _) => (ofImpure? p.type).any (Ty.sameRep t)) &&
          sigType.isVoid == retMono.isVoid && (ofImpureResult? sigType).any (Ty.sameRep ret) do
        fail m!"its Lean ABI {sigPs.map (·.type)} → {sigType} does not match the mono types"
      pure <| sigPs.map (·.borrow)
    let (ms, rmode, noAlloc) ← readModes d.name d.params.size
    let live := (d.params.toList.zip ms.toList).filter (·.1.type != .const ``lcVoid [])
    unless ms.size == d.params.size && live.length == ps.length && borrows.length == ps.length do
      fail m!"parameter ownership arity mismatch"
    let inputs := live.zip ps
    for ((p, m), _, t, _) in inputs do
      if m.unique && t == .obj && !(← copyableType p.type) then notCopyable d.name "unique" s!"parameter `{p.binderName}`" p.type
    let retKey ← runtimeKey (types.ret.getD (rret.getD retMono))
    let body ← withReader ({ · with ret, retKey }) (importCode code)
    let uret ← if ret == .obj && !retMono.isVoid then
        (match ← layoutOf (rret.getD retMono) with
         | some u@(.struct ..) | some u@(.arr _) | some u@(.adt _) | some u@(.int) | some u@(.sum _) => pure (some u)
         | some u => pure (if u != .obj && rret.isSome then some u else none)
         | _ => pure none)
      else pure none
    let retHead := match (rret.getD retMono).consumeMData with | .const n [] => n | _ => .anonymous
    let lret ← if ret == .obj then lty (ltyOf retMono) else pure (Place.LTy.ofLay ret)
    let ltys := (← get).ltys
    let keys := (← get).receivers.fold (fun m x k => m.modify x (·.fill (some k))) (← get).keys
    let formals ← (inputs.zip borrows).mapM fun (((p, m), x, t, uncopyable), borrowed) => do
      let k ← keyOfVar x
      let tl := { Place.TL.stated k t with facts := { nat := p.type == .const ``Nat [] && k.isNat, range := p.type == .const ``Std.Legacy.Range [] } }
      return { x, tl, borrowed, uncopyable, mode := Hpl.Decl.Param.declared m : Hpl.Decl.Param }
    let ad ← attrsOf d.name
    let d0 : Hpl.Decl := { name, made, formals, retHead, ret := ({ key := retKey, ty := lret, lay := ret } : Place.TL).setWant uret, body, rmode, noAlloc, nonblocking := ad.nonblocking, cold := ad.cold, fused := ad.fused, mapLoop, shapes := (← get).shapes.toList, voids := d.params.toList.zipIdx.filterMap (fun (p, i) => if p.type == .const ``lcVoid [] then some i else none) }
    let wants : Std.HashMap Var Ty := (← get).wants.foldl (fun m (x, t) => m.insertIfNew x t) {}
    let thints : Std.HashMap Var Ty := (← get).thints.foldl (fun m (x, t) => m.insertIfNew x t) {}
    let objects := (← get).objects
    return d0.mapTL fun x t =>
      let t := { t with ty := (ltys[x]?).getD t.ty, key := (keys[x]?).getD t.key }
      (t.withObject (objects[x]?.bind (·.transfer t))).setHint (wants[x]? <|> thints[x]?)
  let keyTypes ← match d.value with
    | .code c => do
      let prior ← opaqueParams d (← mapReadTypes c types refine)
      match shared with
      | some ts => pure (ts.fold (fun m x t => m.insertIfNew x t) prior)
      | none => sharedTypes c d.params prior
    | _ => pure types.vars
  let (decl, st) ← go.build { decl := d.name, cx, refine, rename, papRename, keyTypes }
  let nm : Std.HashMap Var Name := st.names.foldl (fun m (x, n) => m.insertIfNew x n) {}
  return (decl.mapTL (fun x t => match nm[x]? with | some n => { t with facts := { t.facts with name := some n } } | none => t), st.callees, st.exts.toArray.map (·.2))

def importDeclE (inp : ImportIn) (t : ImportTables) (d : Compiler.LCNF.Decl .pure)
    (refine : Std.HashMap FVarId Lean.Expr := {}) (rret : Option Lean.Expr := none) (rename : Name → Name := id)
    (name : Name := d.name) (papRename : Name → Name := id) (types : Option MapLoop.KeyTypes := none)
    (shared : Option (Std.HashMap FVarId Lean.Expr) := none) (made : List (Name × Made) := []) (mapLoop : Option Bool := none) :
    CoreM (Except Exception (Hpl.Decl × Array Name × Array ExtFn) × ImportTables) :=
  runTablesE inp t fun cx => importDeclWith cx d refine rret rename name papRename types shared made mapLoop

def importDecl (inp : ImportIn) (t : ImportTables) (d : Compiler.LCNF.Decl .pure)
    (refine : Std.HashMap FVarId Lean.Expr := {}) (rret : Option Lean.Expr := none) (rename : Name → Name := id)
    (name : Name := d.name) (papRename : Name → Name := id) (types : Option MapLoop.KeyTypes := none)
    (shared : Option (Std.HashMap FVarId Lean.Expr) := none) (made : List (Name × Made) := []) (mapLoop : Option Bool := none) :
    CoreM ((Hpl.Decl × Array Name × Array ExtFn) × ImportTables) :=
  runTables inp t fun cx => importDeclWith cx d refine rret rename name papRename types shared made mapLoop

private def extFnOf (f : Name) : M ExtFn := do
  let (ps, ret) ← sigOf f
  withLeanSig f ps { name := f, kind := ← extKind f ps, params := ps.filterMap id, ret }

def extFn (inp : ImportIn) (t : ImportTables) (f : Name) : CoreM (ExtFn × ImportTables) :=
  runLib inp t f (extFnOf f)

def callExtE (inp : ImportIn) (t : ImportTables) (f : Name) : CoreM (Except Exception ExtFn × ImportTables) :=
  runLibE inp t f do
    let (ps, ret) ← sigOf f
    if (← attrsOf f).unlikely then return ← unlikelyExt f ps ret
    callExt f f (← extKind f ps) ps ret

def extFns (inp : ImportIn) (t : ImportTables) (fs : List Name) : CoreM (List ExtFn × ImportTables) := do
  let mut t := t
  let mut out : List ExtFn := []
  for f in fs do
    let (e, t') ← extFn inp t f
    t := t'
    out := out ++ [e]
  return (out, t)

def cffiOf (f sym : Name) (abi : Signature .impure) : M ExtFn := do
  let (ps, ret) ← decodeAbi f abi
  let kind ← cffiKind f sym ps
  let voids := ps.zipIdx.filterMap fun (p, i) => if p.isNone then some i else none
  return { name := f, kind, params := ps.filterMap id, ret, voids }

def cFfis (inp : ImportIn) (t : ImportTables) : CoreM (List ExtFn × ImportTables) := do
  let fs := (cFfiAttr.ext.getState (← getEnv)).2.toList.mergeSort (·.1.toString < ·.1.toString)
  let mut t := t
  let mut out := #[]
  for (f, sym) in fs do
    let (e, t') ← runLib inp t f do cffiOf f sym (← requireAbi f)
    t := t'
    out := out.push e
  return (out.toList, t)

def cffiLean (inp : ImportIn) (t : ImportTables) (f : Name) : CoreM ((List (String × Bool) × String × Bool) × ImportTables) := do
  runLib inp t f do
    let (ps, _) ← decodeAbi f (← requireAbi f)
    let (bs, r) ← binders f
    let args := (bs.zip ps).filterMap fun ((n, t), p?) => match p? with
      | some p => if p.erased then none else some (s!"{n} : {t}", t.isConstOf ``Leaner.CPtr)
      | none => none
    let r := if r.isAppOfArity ``IO 1 || r.isAppOfArity ``BaseIO 1 then r.appArg! else r
    let c := if r.isAppOfArity ``Prod 2 then r.appFn!.appArg! else r
    return (args, s!"{r}", c.isConstOf ``Leaner.CPtr)

def constRefs (c : Compiler.LCNF.Code .pure) (s : NameSet) : NameSet :=
  Lcnf.fold (fun s c => match c with
    | .let d _ => match d.value with | .const f .. => s.insert f | _ => s
    | _ => s) s c

def callsOf (fs : NameSet) (c : Compiler.LCNF.Code .pure) (s : Array (Name × Array (Compiler.LCNF.Arg .pure))) :
    Array (Name × Array (Compiler.LCNF.Arg .pure)) :=
  Lcnf.fold (fun s c => match c with
    | .let d _ => match d.value with | .const f _ args => if fs.contains f then s.push (f, args) else s | _ => s
    | _ => s) s c

end Hpl.Import

namespace Hpl.Abi

def monoSig (f : Name) : CoreM (Option String) := do
  let some d ← Import.monoDecl? f | return none
  return some (CText.hex16 (hash (d.params.toList.map (·.type), d.type)))

def converted (utys picks : List (Option Ty)) : List Ty :=
  (utys.zip picks).filterMap fun (u, pick) => u.filter fun t => t.hasArr && pick.any (· != t)

def sigPick (i : Import.Layout.Inputs) (l : Import.Layout.State) (f : Import.Layout.Facts) (g : Name) (e : ExtFn) (ws : Array Worker) (planar : Ty → Bool)
    (sh : Option (Array Lean.Expr × Lean.Expr) := none) :
    CoreM (Option (Worker × (Program × (Ty → Bool)) × List String × List (Option Ty) × List (Option Ty)) × Import.Layout.State × Import.Layout.Facts) := do
  if ws.isEmpty then return (none, l, f)
  let some d ← Import.monoDecl? g | return (none, l, f)
  let isVoid (p : Compiler.LCNF.Param .pure) := p.type == .const ``lcVoid []
  let lps := d.params.toList.filter (!isVoid ·)
  let leans := e.params.map (·.ty) ++ [e.ret]
  let mts : List Lean.Expr := match sh with
    | some (ps, r) => ((d.params.zip ps).toList.filter (!isVoid ·.1)).map (·.2) ++ [r]
    | none => lps.map (·.type) ++ [Import.resultType d.params.size d.type]
  let mut l := l
  let mut f := f
  let mut utys : List (Option Ty) := []
  for t in mts do
    let (u, l', f') ← Import.Layout.of i l f t
    l := l'
    f := f'
    utys := utys ++ [u]
  let q : Program := { decls := [], adts := l.adts.toList.map (·.2) }
  let ps := ((utys.filterMap id).flatMap (deepElems q [])).eraseDups.filter planar
  let pl (t : Ty) : Bool := ps.contains t
  let mono ← monoSig g
  let mut best : Option (Nat × Worker × List (Option Ty)) := none
  for w in ws do
    let refs := w.params.map (·.1) ++ [w.ret]
    unless mono == some w.mono && lps.length + 1 == leans.length && refs.length == leans.length do
      throwError "leaner: error[abi.stale] {w.file}: the interface of `{w.module}` is stale: `{g}` has another signature in the .olean this run imported; rebuild `{w.module}` (hpl -o on its source writes the .hpli beside the C; then compile that C), or remove the file to call `{w.module}` through Lean's ABI"
    let pick := ((utys.zip leans).zip refs).map fun ((u, l), r) => (u.toList ++ [l]).find? (tyRef q pl · == r)
    let cost := if pick.all (·.isSome) then (converted utys pick).length else refs.length + 1
    if best.all (·.1 > cost) then best := some (cost, w, pick)
    if cost == 0 then break
  return (best.map fun (_, w, pick) => (w, (q, pl), lps.map (·.binderName.toString), utys, pick), l, f)

end Hpl.Abi
