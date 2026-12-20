module

public import Hpl.Front.Typed.Entries
public import Hpl.Front.Typed.Image
public import Hpl.Front.Import.Lty
import Hpl.Front.Import.Rt
import Hpl.Front.Import.Ty
import Hpl.Front.IR.Names
import Leaner.Annot
import Hpl.Front.Rep
import Gear.Graph
import Lean.Compiler.LCNF.InferType

open Leaner

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

private def TypeFacts.placeHead (facts : TypeFacts) (n : Name) : Except String Import.Lty.Head := do
  let some h := facts.heads[n]? | throw s!"missing type facts for `{n}`"
  if Import.isScalarImpure h.impure then return .scalar
  if Import.opaqueTypes.contains n then return .opaqueType
  let some kinds := h.placeKinds | return .opaqueType
  if let some info := h.impureTrivial then
    let ctor ← facts.constructor info.ctorName
    let fields ← Import.Lty.fields info.ctorName info.numParams ctor.type
    let some ft := fields[info.fieldIdx]? | throw s!"missing live field of `{n}`"
    return .trivial info.numParams ft ft
  let ctors ← h.ctors.mapM fun c => do
    let ctor ← facts.constructor c
    return (c, ctor.type, ctor.layout)
  Import.Lty.dataHead kinds ctors

private abbrev PlaceM := StateT Import.Lty.State (Except Import.Err)

def TypeFacts.places (facts : TypeFacts) (types : Array Lean.Expr) :
    Except Import.Err (Std.HashMap Ty.Lean Place.LTy × List Place.LData) := do
  let load (n : Name) : PlaceM Import.Lty.Head := do
    match facts.placeHead n with
    | .ok h => return h
    | .error e => Import.throwMsg m!"leaner: {e}"
  let build : PlaceM (Std.HashMap Ty.Lean Place.LTy) := do
    let mut places : Std.HashMap Ty.Lean Place.LTy := {}
    for t in types do
      let t ← match facts.runtimeType t.consumeMData with
        | .ok t => pure t
        | .error e => Import.throwMsg m!"leaner: runtime type of {t}: {e}"
      let some k := Import.leanTypeOf? t | Import.throwMsg m!"leaner: missing storage key for {t}"
      if places.contains k then continue
      places := places.insert k (← Import.Lty.derive load true [] t)
    return places
  let (places, s) ← build.run { collectInstances := false }
  return (places, Import.ldataList (s.ldata.toList.map (·.2)))

structure Assembly where
  emit : Emit.Config
  heads : List Hpl.TypeHead
  places : Std.HashMap Ty.Lean Place.LTy
  ldata : List Place.LData
  keyData : List Ty.Data
  casts : NameSet
  generated : NameSet
  cstructs : List Ty

structure ImportedInit where
  name : Name
  owner : Name
  symbol : String
  initializer? : Option Name

structure LocalInit where
  action : Name
  symbol : String
  isMeta : Bool
  global? : Option (Name × String)

structure Assembled where
  sums : Hpl.Layout.SumDecisions
  program : Hpl.Program
  groups : Array (List Name)
  emitted : Array Emit.Emitted
  entries : ClosureEntries
  importInits : Array ImportedInit
  localInits : Array LocalInit

private def LiftedProgram.assemblyPlan (p : LiftedProgram) (roots : Array Name) :
    Except String (Array (List Name) × Array BaseDecl × Array BaseDecl) := do
  let target := p.input.base.moduleName
  let mut deps := p.dependencies
  let mut globals : NameSet := {}
  for base in p.input.base.decls do
    if p.importedGlobal base then
      globals := globals.insert base.decl.name
      deps := deps.erase base.decl.name
    else if let some fn := base.initializer? then
      unless base.owner == target && base.startup?.isSome do throw s!"missing local initializer contract for `{base.decl.name}`"
      deps := deps.insert base.decl.name [fn]
      globals := globals.insert base.decl.name
  for n in roots do
    unless p.bodies.contains n || globals.contains n do throw s!"missing body for requested root `{n}`"
  let reached := Gear.Graph.reach deps (roots.toList ++ BaseDecl.startupRoots target p.input.base.decls)
  let mut imports := #[]
  let mut startup := #[]
  let mut externs : NameSet := {}
  for base in p.input.base.decls do
    let n := base.decl.name
    unless reached.contains n do continue
    let some abi := p.input.abi[n]? | throw s!"missing ABI metadata for `{n}`"
    unless abi.attrs.isLocal == (base.owner == p.input.base.moduleName) do
      throw s!"inconsistent owner `{base.owner}` for `{n}`"
    if abi.attrs.init != base.initializer?.isSome then throw s!"inconsistent initializer of `{n}`"
    if abi.attrs.isLocal && base.startup?.isSome then startup := startup.push base
    if globals.contains n then
      if !abi.attrs.isLocal then imports := imports.push base
      externs := externs.insert n
      continue
    match base.decl.value with
    | .code _ => unless p.bodies.contains n do throw s!"missing lifted body of `{n}`"
    | .extern _ =>
      if p.bodies.contains n then throw s!"unexpected body for external `{n}`"
      externs := externs.insert n
  let groups := p.sccs.filterMap fun group =>
    let bodies := group.filter (!globals.contains ·)
    if bodies.any reached.contains then some bodies else none
  let mut seen : NameSet := {}
  for group in groups do
    for n in group do
      if seen.contains n then throw s!"duplicate group member `{n}`"
      unless reached.contains n do throw s!"incomplete recursive group at `{n}`"
      unless deps.contains n do throw s!"missing dependencies of `{n}`"
      seen := seen.insert n
  for n in reached do
    if p.bodies.contains n && !globals.contains n then
      unless seen.contains n do throw s!"missing recursive group for `{n}`"
    else unless p.input.types.ctors.contains n || (externs.contains n && p.signatures.contains n) do
      throw s!"missing dependency `{n}`"
  return (groups, imports, startup)

def LiftedProgram.annotation? (p : LiftedProgram) (n : Name) : Option Name :=
  if valueAnnotation n then some n
  else if !p.input.abi.contains n && (n matches .str _ "_hpl_unlikely") &&
      p.input.abi[n.getPrefix]?.any (·.attrs.unlikely) then some n.getPrefix
  else if !p.input.abi.contains n && (spineCopy? n).any (!·.1) then some ``Leaner.copy
  else none

namespace Assembly

private def checkPort (facts : Transport.Facts) (n : Name) (index : Option Nat) (v : View)
    (impure : Lean.Expr) (lay : Ty) : Except String Unit := do
  let site := index.map (fun i => s!"parameter {i}") |>.getD "result"
  if v.role == .value then
    discard <| (Transport.checkBoundary facts n index v.storage).mapError fun why => s!"{site} of `{n}`: {why}"
  let ty? := if index.isNone then Emit.resultLayout? v impure else Import.ofImpure? impure
  let some ty := ty? | throw s!"unsupported ABI {site} of `{n}`: {impure}"
  unless ty.sameRep lay && (impure == ImpureType.erased) == (v.role == .erased || v.role == .type) do
    throw s!"ABI {site} of `{n}` expects {impure}, got {v.logical} at {lay.show}"

private def checkEntry (facts : Transport.Facts) (n : Name) (d : Hpl.Decl) (sig : Signature) (entry : AbiEntry) :
    Except String Unit := do
  let some abi := entry.impureSig? <|> entry.publicSig? | throw s!"missing entry signature of `{n}`"
  unless abi.name == n && sig.name == n && abi.params.size == sig.params.size && !entry.symbol.isEmpty &&
      entry.publicSig?.all (· == abi) do throw s!"inconsistent entry signature of `{n}`"
  let mut ps := d.formals
  for b in sig.params, p in abi.params, i in [:sig.params.size] do
    if b.role == .void then
      unless p.type == ImpureType.void && d.voids.contains i do throw s!"invalid void argument {i} of `{n}`"
      continue
    let q :: tail := ps | throw s!"missing parameter {i} of `{n}`"
    ps := tail
    checkPort facts n (some i) b.view p.type q.tl.lay
    unless p.borrow == q.borrowed do throw s!"borrow mismatch on argument {i} of `{n}`"
  unless ps.isEmpty do throw s!"extra parameters of `{n}`"
  checkPort facts n none sig.result abi.type d.ret.lay

def ffiEntry (facts : Transport.Facts) (p : LiftedProgram) (sym : String) (worker : Hpl.Decl) :
    Except String Hpl.Decl := do
  let n := worker.name
  let some sig := p.signatures[n]? | throw s!"missing signature of FFI export `{n}`"
  let some abi := p.input.abi[n]? | throw s!"missing ABI of FFI export `{n}`"
  unless worker.internal && !worker.computedOnce && !abi.attrs.isLocal && abi.publicSig?.isSome &&
      abi.attrs.exportName == some (.str .anonymous sym) && abi.symbol == sym do
    throw s!"expected a private worker and a public export of `{n}` at {sym}"
  let e ← Emit.external facts sig
  unless e.kind matches .lean _ do throw s!"expected Lean function for FFI export `{n}`"
  let entry ← Import.ffiEntry e Hpl.Expr.call
  let entry := { entry with voids := e.voids }
  unless entry.keySig == worker.keySig && entry.voids == worker.voids do
    throw s!"worker and FFI export signatures differ for `{n}`"
  checkEntry facts n entry sig abi
  return entry

private def dropType? (cfg : Assembly) (ev : Nested.Evidence) (shaped : Std.HashSet Ty.Key)
    (data : Ty.Datas) (key : Ty.Lean) : Option DropTy := do
  let (n, args) ← key.spine?
  let iv ← (ev.cx.decls.ind n).join
  guard (iv.isRec && !iv.impl && iv.numIndices == 0 && iv.numParams == args.length)
  guard (!Import.opaqueTypes.contains n)
  let ty ← Nested.knownLayout? ev.cx ev.memo (← key.expr?)
  guard (ty.leg shaped false == .keep && ty.leg shaped true == .keep)
  let types := cfg.emit.facts.types
  let head ← types.heads[n]?
  guard (head.implementation.isNone && head.impureTrivial.isNone && head.trivial.isNone)
  guard (iv.ctors == head.ctors.toList)
  let mut ctors := #[]
  for c in iv.ctors, tag in [:iv.ctors.length] do
    let ctor ← types.ctors[c]?
    let info := ctor.layout.ctorInfo
    guard (info.cidx == tag && info.name == c && !ctor.layout.fieldInfo.any (· matches .spilled ..))
    if !info.isRef then continue
    let objs ← (List.range info.size).mapM fun i => DropField.ty <$> data.keyAt key (some tag) (.obj i)
    let bytes := 8 + cfg.emit.target.bits / 8 * (info.size + info.usize) + info.ssize
    ctors := ctors.push { cidx := tag, objs, bytes : DropCtor }
  guard (ctors.any fun c => !c.objs.isEmpty)
  return { key, ctors := ctors.toList }

private def dropTypes (cfg : Assembly) : List DropTy × Std.HashSet Ty.Lean := Id.run do
  let some ev := cfg.emit.facts.nested? | return ([], {})
  let shaped := Ty.leanShaped ev.memo.adts
  let data := Ty.Data.index cfg.keyData
  let rows := cfg.places.keys.filterMap (cfg.dropType? ev shaped data)
  let keys := Std.HashSet.ofList (rows.map (·.key))
  let rows := rows.map fun d => { d with ctors := d.ctors.map fun c =>
    { c with objs := c.objs.map fun f => match f with
      | .ty child => if keys.contains child then f else .any
      | .any => .any } }
  return (rows.mergeSort (·.key.render ≤ ·.key.render), keys)

private def decorate (cfg : Assembly) (t : Place.TL) : Except String Place.TL := do
  if t.lay != .obj then return t
  let some ty := cfg.places[t.key]? | throw s!"missing logical type for {t.key.render}"
  return { t with ty }

private def declaration (cfg : Assembly) (p : LiftedProgram) (internal : NameSet)
    (dropKeys : Std.HashSet Ty.Lean) (d : Hpl.Decl) : Except String Hpl.Decl := do
  let n := d.name
  let some sig := p.signatures[n]? | throw s!"missing signature for `{n}`"
  let hidden := internal.contains n
  if let some entry := p.input.abi[n]? then
    let attrs := entry.attrs
    if attrs.closedTerm || attrs.cffi.isSome then throw s!"unsupported driver entry `{n}`"
    if entry.exportsBody == hidden then throw s!"inconsistent linkage of `{n}`"
    if !hidden then checkEntry cfg.emit.facts n d sig entry
    if hidden && (d.global.isSome || (attrs.isLocal && (attrs.exportName.isSome || n == Import.entryName))) then
      throw s!"missing external provider for `{n}`"
  else unless hidden do throw s!"missing ABI for exported declaration `{n}`"
  let ret ← cfg.decorate d.ret
  let d := d.mapTL fun _ t =>
    if t.lay != .obj then t else
    let t := { t with ty := cfg.places.getD t.key t.ty }
    if dropKeys.contains t.key then t.withObject (some (.dropTy t.key)) else t
  return { d with ret, internal := hidden, noAlloc := d.noAlloc || d.nonblocking }

def external (cfg : Assembly) (p : LiftedProgram) (e : ExtFn) : Except String ExtFn := do
  if e.kind matches .static .. then return e
  let n := (p.annotation? e.name).getD e.name
  if let some provider := cfg.emit.imports[n]? then return provider
  unless p.input.abi.contains n do throw s!"missing ABI of external `{n}`"
  let some contract := cfg.emit.contracts[n]? | throw s!"missing external contract for `{n}`"
  let some (ps, r) := e.keys | throw s!"missing signature keys of `{n}`"
  let modes := contract.params.toList.zipIdx.filterMap fun (b, i) => if e.voids.contains i then none else some b.mode
  unless modes.length == e.params.length && ps.length == e.params.length do throw s!"invalid external arity of `{n}`"
  let params := (e.params.zip modes).map fun (param, mode) => { param with mode }
  let place (k : Ty.Lean) := do
    let some t := cfg.places[k]? | throw s!"missing external type {k.render} of `{n}`"
    pure t
  return { e with params, rmode := contract.result,
                  lparams := ← ps.mapM place, lret := some (← place r) }

private def importedGlobal (cfg : Assembly) (p : LiftedProgram) (base : BaseDecl) :
    Except String (ExtFn × Option ImportedInit) := do
  let n := base.decl.name
  let some abi := p.input.abi[n]? | throw s!"missing ABI of imported global `{n}`"
  let some sig := p.signatures[n]? | throw s!"missing signature of imported global `{n}`"
  let some pub := abi.publicSig? | throw s!"missing public ABI of imported global `{n}`"
  unless base.publicSignature? == some base.decl.toSignature && pub.name == n &&
      pub.params.isEmpty && abi.impureSig?.all (· == pub) && sig.name == n && sig.params.isEmpty &&
      sig.result.role == .value && !abi.attrs.isExtern && !abi.attrs.closedTerm do
    throw s!"invalid public provider for imported global `{n}`"
  match base.decl.value, base.initializer? with
  | .code _, none => pure ()
  | .extern ext, some fn =>
    unless ext.entries.isEmpty && !fn.isAnonymous && p.signatures.contains fn do
      throw s!"invalid initializer `{fn}` of imported global `{n}`"
  | _, _ => throw s!"inconsistent initialization of imported global `{n}`"
  let e ← cfg.external p (← Emit.external cfg.emit.facts sig)
  checkPort cfg.emit.facts n none sig.result pub.type e.ret
  let .const symbol ground := e.kind | throw s!"missing constant provider for `{n}`"
  unless symbol == abi.symbol && ground == abi.attrs.simpleGround do
    throw s!"inconsistent constant provider for `{n}`"
  if ground then
    unless e.ret == .obj && base.initializer?.isNone do throw s!"invalid simple ground constant `{n}`"
    return (e, none)
  return (e, some { name := n, owner := base.owner, symbol, initializer? := base.initializer? })

private def localInit (p : LiftedProgram) (entries : ClosureEntries) (selected : NameSet)
    (base : BaseDecl) : Except String LocalInit := do
  let n := base.decl.name
  let some init := base.startup? | throw s!"missing startup action for `{n}`"
  let action := base.initializer?.getD n
  let some abi := p.input.abi[action]? | throw s!"missing ABI for initializer `{action}`"
  let some sig := p.signatures[action]? | throw s!"missing signature for initializer `{action}`"
  unless selected.contains action && abi.attrs.isLocal && !abi.attrs.isExtern &&
      !entries.internal.contains action && sig.name == action && sig.params.size == 1 &&
      sig.params[0]?.any (·.role == .void) do
    throw s!"invalid local IO action `{action}` for `{n}`"
  unless eqvTypes sig.scheme.type init.type do
    throw s!"wrong IO type of `{action}` for `{n}`: {sig.scheme.type}, expected {init.type}"
  let global? ← base.initializer?.mapM fun fn => do
    let some entry := p.input.abi[n]? | throw s!"missing ABI for initialized global `{n}`"
    let .extern e := base.decl.value | throw s!"unexpected body for initialized global `{n}`"
    unless e.entries.isEmpty && !entry.attrs.isExtern && !entry.attrs.simpleGround &&
        !p.bodies.contains n && !fn.isAnonymous do
      throw s!"invalid local IO-filled global `{n}`"
    return (n, ← entries.symOf n)
  return { action, symbol := ← entries.symOf action, isMeta := init.isMeta, global? }

private def rows (cfg : Assembly) (ds : Array Hpl.Decl) (es : List ExtFn) :
    Except String (List TypeRow × List AdtInfo × Hpl.Layout.SumDecisions) := do
  let some ev := cfg.emit.facts.nested? | throw "missing layout evidence"
  let mut memo := ev.memo
  let mut rows := #[]
  let mut sums := #[]
  for key in Import.sortedKeys (es.foldl Import.extKeys (ds.foldl Import.declKeys {})) do
    let some place := cfg.places[key]? | throw s!"missing logical type of {key.render}"
    let some t := key.expr? | throw s!"missing layout expression of {key.render}"
    let (result, next) := Hpl.Layout.layoutOf ev.cx memo t
    let .ok entry := result | throw s!"missing layout of {key.render}"
    if entry.unknown then throw s!"unknown layout of {key.render}: {entry.why}"
    memo := next
    if let some d := entry.sum? then sums := sums.push (key, d)
    rows := rows.push { key, rep := some entry.lay, place := some place : TypeRow }
  return (rows.toList, memo.adts.values.mergeSort (·.name.render ≤ ·.name.render), sums)

end Assembly

def SiteAnalysis.emitProgram (a : SiteAnalysis) (cfg : Assembly) (roots : Array Name) :
    Except String (Except Refusals Assembled) := do
  let p := a.program
  let (groups, imports, startup) ← p.assemblyPlan roots
  let bodies := groups.flatMap List.toArray
  let entries := p.closureEntries cfg.emit
  let selected := NameSet.ofList bodies.toList
  let localInits ← startup.mapM (Assembly.localInit p entries selected)
  let fills := localInits.filterMap fun init => init.global?.map Prod.fst
  let names := bodies ++ fills
  for n in names do
    unless cfg.emit.contracts.contains n do throw s!"missing input contract of `{n}`"
  let mut symbols : Std.HashMap String Name := {}
  for n in names ++ imports.map (·.decl.name) do
    let symbol ← entries.symOf n
    if let some other := symbols[symbol]? then
      throw s!"`{n}` and `{other}` both provide {symbol}"
    symbols := symbols.insert symbol n
  let mut imported := []
  let mut importInits := #[]
  for base in imports do
    let (e, init?) ← cfg.importedGlobal p base
    imported := e :: imported
    if let some init := init? then importInits := importInits.push init
  let mut emitted ← match ← a.emitDecls { cfg.emit with boxed := entries.resolve } bodies with
    | .ok ds => pure ds
    | .error rs => return .error rs
  for n in fills do
    let some sig := p.signatures[n]?.filter (·.name == n) | throw s!"missing signature for IO-filled global `{n}`"
    emitted := emitted.push (← Emit.initialized cfg.emit sig)
  let (drops, dropKeys) := cfg.dropTypes
  let ds ← emitted.mapM fun x => cfg.declaration p entries.internal dropKeys x.decl
  let raw := emitted.toList.flatMap (·.externs.toList)
  let index := NameIndex.build ExtFn.name raw ExtFn.identical
  let resolved ← (index.compact?.getD raw).mapM (cfg.external p)
  let es := (imported ++ resolved).mergeSort fun a b => a.name.quickLt b.name
  let base ← Hpl.Program.ofData { decls := ds.toList, exts := es, drops, keyData := cfg.keyData }
  let es := base.exts
  for d in ds do
    if let some e := base.ext? d.name then
      unless d.global.isSome && (e.kind matches .const ..) && e.params.isEmpty && e.ret.sameRep d.ret.lay do
        throw s!"`{d.name}` has both a declaration and an unrelated external entry"
    for (n, sym, arity) in d.body.paps do
      let some sig := p.signatures[n]? | throw s!"missing closure signature of `{n}` in `{d.name}`"
      unless (selected.contains n || base.extMap.contains n) && !sym.isEmpty && arity == sig.params.size do
        throw s!"invalid closure entry for `{n}` in `{d.name}`"
  let (types, adts, sums) ← cfg.rows ds es
  let unboxed := cfg.heads.filterMap fun h => if h.unboxed || h.cAbi then some (Ty.Key.lean (.app h.name [] [])) else none
  let program : Hpl.Program := { base.withAdts adts with
    types, unboxed, cstructs := cfg.cstructs
    entry? := (Import.entryOf ds).filter (!entries.internal.contains ·), heads := cfg.heads, ldata := cfg.ldata
    casts := (names.toList ++ es.map ExtFn.name).filter cfg.casts.contains
    generated := names.toList.filter cfg.generated.contains
    libraryRoots := p.input.base.decls.toList.filterMap fun (d : BaseDecl) =>
      if d.owner != p.input.base.moduleName && d.provider == .source && !d.decl.params.isEmpty &&
          selected.contains d.decl.name then some d.decl.name else none }
  let groups := groups ++ fills.map fun n => [n]
  return .ok { program := ← program.checked, sums, groups, emitted, importInits, localInits, entries := { entries with boxed := entries.boxed.filter (selected.contains ·.1) } }

end Hpl.Typed
