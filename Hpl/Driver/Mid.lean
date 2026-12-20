module

public import Hpl.Back.C
public import Hpl.Driver.Pipeline
public import Hpl.Driver.PassCache
public import Hpl.Back.EmitC.Program
import Hpl.Back.EmitC.Expr
public import Hpl.Driver.Expect
public import Hpl.Driver.Explain
public import Hpl.Pass.ParCand
public import Hpl.Front.Closed
public import Hpl.Pass.OneWalk
public import Gear.CText
import Hpl.Front.KeyJson
import Hpl.Front.IRUtil
import Hpl.Front.PrimSym
public import Hpl.Front.TargetIR
public import Hpl.Driver.TyCheck
public import Hpl.Driver.RepReport
public import Hpl.Driver.Edges
import Lean.Compiler.NameMangling
import Gear.Dedup
public import Hpl.Back.Abi
public import Hpl.Front.Import.Clone
public import Hpl.Front.Import.Rt
public import Hpl.Pass.Report
import Hpl.Driver.MissShape
import Hpl.Pass.CSimpLogical
open Gear

public section

namespace Hpl.Mid
open Lean Hpl Hpl.Driver

structure CallFns where
  params : List (Option Bool)
  resultFree : Bool

structure EdgeInfo where
  root : Option Name
  lean : Bool
  argFns : Option CallFns
  isWrite : Bool

structure NameInfo where
  contains : Bool
  isLocal : Bool
  isLocalM : Bool
  symbol : Except String String
  impureLocal : Bool := false
  edge : Option EdgeInfo := none

structure Front where
  modName : Name
  mainMangle : String
  pkgPrefix : String
  p0 : Program
  scope : Option (Array Name) := none
  facts : PassCache.Facts
  pre : Pre
  info : Array (Name × NameInfo) := #[]
  tgt : Target.Target := Target.host
  hplHash : String := ""
  exportsCopies : Bool := false
  refinedOut : Array (Name × Option (Array Abi.ShapeData)) := #[]
  ffiExports : List (String × Name) := []
  joins : Array (Name × Option (List (Bool × Bool))) := #[]
  leanIR : Array (Name × Array Name) := #[]
  leanRoots : Array Name := #[]
  exported : Array Name := #[]
  rangeOrder : Array Name := #[]
  rangeLines : Array (Name × Nat) := #[]
  fusedAttr : List Name := []
  expectAttrs : Array Expect.Line := #[]
  expectFile : Option (String × Except String String) := none
  kept : Array (Name × Import.KeepReason) := #[]
  abiImported : Array String := #[]
  reportAbi : Bool := false
  hplGlobals : Array String := #[]
  monos : Array (Name × Option String) := #[]
  sums : Layout.SumDecisions := #[]
  boxed : Array (Name × String) := #[]
  fnCache : Option ByteArray := none

structure Ix extends Front where
  infoM : Std.HashMap Name NameInfo
  origins : Std.HashMap Name Name
  refinedOutM : Std.HashMap Name (Option (Array Abi.ShapeData))
  joinsM : Std.HashMap Name (Option (List (Bool × Bool)))
  ranges : Report.Ranges
  abiImportedS : Std.HashSet String
  hplGlobalsS : Std.HashSet String
  monosM : Std.HashMap Name (Option String)
  scopeS : Option NameSet
  localsS : NameSet

def Front.index (f : Front) : Ix := {
  toFront := f, origins := Std.HashMap.ofList f.facts.origins, infoM := Std.HashMap.ofList f.info.toList, refinedOutM := Std.HashMap.ofList f.refinedOut.toList,
  joinsM := Std.HashMap.ofList f.joins.toList, ranges := { order := f.rangeOrder, data := Std.HashMap.ofList f.rangeLines.toList },
  abiImportedS := f.abiImported.foldl (·.insert ·) {}, hplGlobalsS := f.hplGlobals.foldl (·.insert ·) {}, monosM := Std.HashMap.ofList f.monos.toList,
  scopeS := f.scope.map (·.foldl (·.insert ·) {}), localsS := f.facts.locals.foldl (·.insert ·) {} }

def Ix.shows (f : Ix) (n : Name) : Bool := Report.inScope f.scopeS n

def Ix.fromModule (f : Ix) (d : Decl) : Bool := f.localsS.contains d.origin

inductive Out where
  | line (err : Bool) (s : String)
  | diag (err : Bool) (pre file : String) (json : Bool) (d : Diag) (ctx : Option Program) (src str : Option Fresh.Hide)
  | file (path text : String) (append : Bool)
  | tick (phase : String)

inductive Msg where
  | text (s : String)
  | diags (ds : List Diag) (ctx : Option Program) (tail : String)
  | fail (f : Fail)
  | retry (back : Array (Name × String))

structure Checks where
  unique : Option Unique.Result := none
  noAlloc : Option (Array Diag) := none
  hide : Fresh.Hide := {}

structure Err where
  msg : Msg
  hide : Option Fresh.Hide := none
  checks : Checks := {}
  outs : Array Out := #[]

structure Mid where
  value : PassCache.Value
  fnStore : Option ByteArray := none
  checks : Checks := {}
  outs : Array Out := #[]

private def err (s : String) : Err := { msg := match Fail.ofText? s with | some f => .fail f | none => .text s }

private structure SymbolInput where
  symbol : Except String String
  imported : Bool

private structure CallInput extends EdgeInfo where
  contains : Bool
  isLocal : Bool

private structure OutputInputs where
  symbols : Array (Name × SymbolInput)
  signatures : Array (Name × String)
  calls : Array (Name × CallInput)

private def Ix.underLocal (f : Ix) : Name → Except String Bool
  | .anonymous => pure false
  | n@(.str p _) | n@(.num p _) => do
    let some i := f.infoM[n]? | throw s!"leaner: missing source owner `{n}` in `{f.modName}`"
    if i.impureLocal || i.contains then return i.isLocal else f.underLocal p

private def Ix.project (f : Ix) (r : PassCache.Reads) : Except String OutputInputs := do
  let generated := Std.HashMap.ofList r.generated.toList
  let defined := NameSet.ofList r.names.toList
  let info (n : Name) : Except String NameInfo := do
    if generated.contains n then
      return { contains := false, isLocal := true, isLocalM := true, symbol := .ok (n.mangle f.pkgPrefix)
               edge := some { root := none, lean := false, argFns := none, isWrite := false } }
    let some i := f.infoM[n]? | throw s!"leaner: missing source or generated declaration `{n}` in `{f.modName}`"
    return i
  let symbols ← r.reads.mapM fun n => do
    let i ← info n
    let owner := generated.getD n (f.origins.getD n n)
    let symbol ← if defined.contains n && !i.impureLocal && !i.contains then do
      if ← f.underLocal owner then pure i.symbol else pure (i.symbol.map (· ++ "___hpl_in_" ++ f.mainMangle))
    else pure i.symbol
    return (n, { symbol, imported := !i.isLocalM : SymbolInput })
  let signatures ← r.bases.mapM fun n => do
    let some sig := f.monosM[n]?.join | throw s!"leaner: missing interface signature of `{n}` in `{f.modName}`"
    return (n, sig)
  let calls ← r.edges.mapM fun n => do
    let i ← info n
    let some edge := i.edge | throw s!"leaner: missing call facts of `{n}` in `{f.modName}`"
    return (n, { toEdgeInfo := edge, contains := i.contains, isLocal := i.isLocal : CallInput })
  return { symbols, signatures, calls }

private def Ix.position (f : Ix) (file : String) (n : Name) : String := f.ranges.position file n

def Ix.answers (f : Ix) (r : PassCache.Reads) (dbg : Option String) : Json :=
  match f.project r with
  | .error e => Json.arr #[e]
  | .ok input =>
    let syms := input.symbols.map fun (n, i) =>
      let s : Json := match i.symbol with | .ok s => s | .error e => Json.arr #[e]
      Json.arr #[KeyJson.name n, s, toJson i.imported]
    let pos := match dbg with
      | some file => r.names.map fun n => Json.arr #[KeyJson.name n, Json.str (f.position file n)]
      | none => #[]
    let monos := input.signatures.map fun (n, sig) => Json.arr #[KeyJson.name n, toJson sig]
    let js := r.joins.map fun b => Json.arr #[KeyJson.name b, match f.joinsM[b]? with | some a => toJson a | none => Json.arr #["not gathered"]]
    let es := input.calls.map fun (n, e) => Json.arr #[KeyJson.name n, toJson e.contains, toJson e.isLocal,
      (e.root.map KeyJson.name).getD Json.null, toJson e.lean, toJson (e.argFns.map fun a => (a.params, a.resultFree))]
    Json.mkObj [("symbols", Json.arr syms), ("positions", Json.arr pos), ("monos", Json.arr monos), ("joins", Json.arr js), ("edges", Json.arr es)]

private def Ix.localExternCalls (f : Ix) (p : Program) (symOf : Name → Except String String) : Program := Id.run do
  if f.exported.isEmpty then return p
  let mut exports : Std.HashMap String Decl := {}
  for n in f.exported do
    let some d := p.decl? n | continue
    if d.internal || d.global.isSome then continue
    let .ok sym := symOf n | continue
    exports := exports.insert sym d
  let mut calls : Std.HashMap Name (Name × List ExtParam) := {}
  for e in p.exts do
    let .standard sym := e.kind | continue
    let some d := exports[sym]? | continue
    let ps := ExtParam.actualArgs e.params e.params
    unless e.foreign && e.ret == d.ret.lay && ps.map (·.ty) == d.params.map (·.2.lay) do continue
    calls := calls.insert e.name (d.name, e.params)
  if calls.isEmpty then return p
  return p.mapDecls fun d => { d with body := d.body.rewriteLets fun _ e => do
    let .prim g xs := e | none
    let (target, ps) ← calls[g]?
    return .call target (ExtParam.actualArgs xs ps) }

private def Ix.openEdges (f : Ix) (whole : Program) (input : OutputInputs)
    (symOf : Name → Except String String) : Array Closed.Rec := Id.run do
  let ours : NameSet := whole.decls.foldl (·.insert ·.name) {}
  let prog := whole.withDecls (whole.decls.filter (·.baked.isNone))
  let workers : NameSet := prog.exts.foldl (fun s e => if e.kind matches .hpl .. then s.insert e.name else s) {}
  let infos := Std.HashMap.ofList input.calls.toList
  let isHpl (g : Name) : Bool := ours.contains g || workers.contains g || f.abiImportedS.contains g.toString || f.hplGlobalsS.contains g.toString || !infos[g]?.any (·.lean)
  let cls (g : Name) (how : String) : String := match f.kept.find? (·.1 == g) with
    | some (_, r) => r.cls.name
    | none =>
      if how == "const" then (if infos[g]?.any (·.isLocal) then "own_const" else "lib_const")
      else "unrecorded"
  let mut relevant : NameSet := {}
  for e in prog.exts do
    unless e.kind matches .hpl .. | .const .. | .static .. do relevant := relevant.insert e.name
  let mut lowered : Std.HashMap Name (Std.HashSet Var) := {}
  let mut openNames : NameSet := {}
  for d in prog.decls do
    let sites := EmitC.loweredPrims prog d
    unless sites.isEmpty do lowered := lowered.insert d.name sites
    for (g, _, _) in Closed.leanUses prog isHpl d.body sites do
      openNames := openNames.insert g
  let fns (g : Name) := if relevant.contains g || openNames.contains g then infos[g]?.bind (·.argFns) else none
  let sinkParams (g : Name) (boxed : Bool) : List Bool :=
    let ps := ((fns g).map (·.params)).getD []
    if boxed then ps.map (·.getD false) else ps.filterMap id
  let retFree (g : Name) : Bool := (fns g).any (·.resultFree)
  let foreign (g : Name) : Option String := do
    let i ← infos[g]?
    guard i.contains
    match i.root with
    | none => some "program"
    | some r =>
      if [`Init, `Std, `Lean, `Lake].contains r then some "runtime"
      else if [`Hpl, `HplRt, `LeanerPar, `LeanerSimd].contains r then none
      else some "program"
  let convs := (Report.findings prog).foldl (init := #[]) fun acc (d, _, fs) =>
    acc ++ fs.filterMap fun r => do
      let .conv c := r.event | none
      guard (c.openPeer?.any openNames.contains)
      return ({ kind := "conv", fn := d.name, fields := [("site", r.site), ("detail", r.detail)] } : Closed.Rec)
  return Closed.edges (f.localExternCalls prog symOf) isHpl cls sinkParams retFree foreign lowered ++ convs

private structure Demand where
  reportMiss : Bool
  misses : Bool
  fused : List Name
  inlining : Bool
  deriving BEq

private def Front.demand (f : Front) (o : Options.OutOpts) : Demand :=
  let reportMiss := o.report.isSome && (o.only.isEmpty || o.only.contains "miss")
  let check := !o.expectWrite && (!f.expectAttrs.isEmpty || f.expectFile.isSome)
  let fused := dedup ((f.p0.decls.filter (·.fused) |>.map (·.name)) ++ f.fusedAttr)
  { reportMiss, misses := reportMiss || o.expectWrite || check, fused, inlining := check || !fused.isEmpty }

private structure Acc where
  hasOutput : Bool := false
  misses : Array Miss.Miss := #[]
  inl : Array (Name × Name) := #[]
  fuse : Array Fuse.Site := #[]

private abbrev MM (m : Type → Type) := StateT Acc (ExceptT Err m)

structure Watch (m : Type → Type) where
  snap : Pipeline.Snap → m (Option Program)
  input : Option (String → Pipeline.Cfg → Options.TestOpts → Fresh.Hide → Program → m Unit) := none
  output : Option (String → (Unit → String) → m Unit) := none

def Watch.none {m : Type → Type} [Monad m] : Watch m := { snap := fun _ => pure Option.none }

structure Ran where
  prog : Program
  notes : List Unbox.Note
  checks : Checks

private structure Stage (m : Type → Type) where
  out : Array Out → m Unit
  watch : Watch m
  f : Ix
  o : Options.Config
  cfg : Pipeline.Cfg
  demand : Demand
  hide : Fresh.Hide

private structure Passed where
  prog : Program
  notes : List Unbox.Note
  joins : Array Name
  checks : Checks

private structure Iface where
  backend : EmitC.Backend
  symOf : Name → Except String String
  imported : Name → Bool
  hpli : String
  exports : List (Name × String)

private structure Emitted where
  unit : C.CUnit
  plan : Option EmitC.Chunk.Plan
  fnEntries : Array (ByteArray × ByteArray)
  fnHits : Nat
  fnOuter : ByteArray × Nat

section
variable {m : Type → Type} [Monad m]

def Front.linkRoots (f : Front) (roots : Array String) : List Name :=
  if roots.isEmpty then [] else
  f.info.toList.filterMap fun (n, i) => match i.symbol with
    | .ok s => if roots.contains s then some n else none
    | .error _ => none

def Ix.outside (f : Ix) (o : Options.Config) : Pipeline.Outside :=
  let locals : NameSet := f.facts.locals.foldl (·.insert ·) {}
  let linkRoots := f.linkRoots o.link.roots
  let fromC : NameSet := (f.exported.toList ++ linkRoots).foldl (·.insert ·) {}
  if f.p0.entry?.isNone || o.flags.off .dead then
    let hpli := f.p0.decls.foldl (fun vis d => if Lower.abiFixed d then vis.erase d.name else vis) locals
    { lean := locals, hpli, copies := f.exportsCopies, fromC } else
  let ours : NameSet := f.p0.decls.foldl (·.insert ·.name) {}
  let boxed (n : Name) : Option Name := match n with | .str g "_boxed" => some g | _ => none
  let leanCalls := f.leanIR.toList.flatMap fun (d, uses) =>
    if ours.contains d || f.p0.entry? == some d || (boxed d).isSome then [] else uses.toList.map fun g => (boxed g).getD g
  { fromC, lean := (f.p0.entry?.toList ++ f.leanRoots.toList ++ f.p0.callbacks.map (·.fn) ++ f.ffiExports.map (·.2) ++ linkRoots ++ leanCalls.filter locals.contains).foldl (·.insert ·) {} }

def Ix.cfg (f : Ix) (lib : LibTable) (o : Options.Config) : Pipeline.Cfg := {
  unbox := o.unbox, lower := o.lower, flags := o.flags, layout := o.front.toLayoutPolicy, facts := f.facts, pre := f.pre, outside := f.outside o,
  wantFacts := o.out.explain || o.out.own.isSome, defer := o.out.defer.map (·.1), joins := f.joinsM, lib }

private def Stage.make (lib : LibTable) (out : Array Out → m Unit) (watch : Watch m) (f : Ix) (o : Options.Config) : Stage m :=
  let cfg := f.cfg lib o
  let f := { f with fnCache := f.fnCache.map fun file => (PassCache.unbundle f.hplHash file).getD .empty }
  { out, watch, f, o, cfg, demand := f.demand o.out, hide := Pipeline.hideOf cfg f.p0 }

private def Stage.copies (s : Stage m) : Bool := s.cfg.outside.copies

private def Stage.hideOpt (s : Stage m) : Option Fresh.Hide := if s.hide.isEmpty then none else some s.hide

private def Stage.emitAll (s : Stage m) (xs : Array Out) : MM m Unit := unless xs.isEmpty do
  modify fun a => { a with hasOutput := true }
  (s.out xs : m Unit)

private def Stage.emit (s : Stage m) (x : Out) : MM m Unit := s.emitAll #[x]

private def Stage.timing (s : Stage m) (x : Out) : MM m Unit := (s.out #[x] : m Unit)

private def Passed.fail {α : Type} (P : Passed) (e : Err) : MM m α := throw { e with checks := P.checks }

private def Stage.survey (s : Stage m) (p : Program) : MM m (Array String) := do
  let f := s.f
  let source (n : Name) :=
    let base := s.hide.unname ((p.decl? n).map (·.origin) |>.getD n)
    f.origins.getD base base
  let has (n : Name) := f.infoM[n]?.any (·.contains)
  let writes (n : Name) := f.infoM[n]?.any (·.edge.any (·.isWrite))
  return OneWalk.survey has writes p source

private def Stage.tyCheck (s : Stage m) (p : Program) : MM m Unit := do
  if s.o.out.tyCheck then
    match TyCheck.mismatches p with
    | [] => pure ()
    | ls => throw (err ("\n".intercalate ls))

private def Stage.hooks (s : Stage m) : Pipeline.Hooks (MM m) :=
  let f := s.f
  let explain := s.o.out.explain
  let diag := s.o.out.diag
  let hide := s.hide
  let hideOpt := s.hideOpt
  let emit := s.emit
  let emitAll := s.emitAll
  let collect {α : Type} (es : Array α) (miss : α → Option Miss.Miss) : MM m Unit := do
    if s.demand.misses then modify fun a => { a with misses := a.misses ++ es.filterMap miss }
  {
    pass := fun _ log => if explain then emitAll (log.map (.line true ·)) else pure ()
    events := fun _ events => do
      match events with
      | .consteval es =>
        if explain then
          emitAll (es.filterMap fun e =>
            let n := hide.unname e.name
            if f.shows n then some (.line true s!"{f.position diag.1 n} consteval {n} {hide.str (Explain.constevalDetail e.attempt)}") else none)
        return
      | .fuse es =>
        let fused := !s.demand.fused.isEmpty
        unless explain || fused || s.demand.misses do return
        let es := if hide.isEmpty then es else es.map (·.rename hide.unname)
        if fused || s.demand.misses then
          let sites := es.filterMap fun | .site r => some r | _ => none
          if s.demand.misses then modify fun a => { a with misses := a.misses ++ sites.filterMap Miss.ofFuse }
          if fused then modify fun a => { a with fuse := a.fuse ++ sites }
        if explain then emitAll (es.map fun e => .line true (Explain.fuseLine e))
        return
      | .closure es => collect es (Miss.ofClosure hide.unname)
      | .callpat es => collect es (Miss.ofCallPat hide.unname hide.str)
      | .argproj es => collect es (Miss.ofArgProj hide.unname)
      | .late es => collect es (Miss.ofLate hide.unname hide.str)
      | .version es => collect es (Miss.ofVersion hide.unname hide.str)
      | .refcell r => collect r.events (Miss.ofRefCell hide.unname hide.str r.undone)
      | .counters es => collect es (Miss.ofCounter hide.unname)
      | .hoistUnique es =>
        if s.demand.misses then
          let kept := es.filterMap (Miss.ofHoistUnique hide.unname hide.str)
          let earlier (x y : Miss.Miss) : Bool :=
            if x.fn != y.fn then x.fn.toString < y.fn.toString
            else if x.subject != y.subject then x.subject < y.subject
            else x.detail < y.detail
          modify fun a => { a with misses := a.misses ++ kept.qsort earlier }
      | .inline stage es =>
        if s.demand.inlining && stage != .libcall then
          modify fun a => { a with inl := a.inl ++ es.filterMap fun
            | .inlined c g _ => some (hide.unname c, hide.unname g)
            | _ => none }
      | .take _ | .redirect _ => pure ()
      if explain then
        emitAll ((Explain.eventLines events).map fun line => .line true (hide.str line))
    snap := fun stage => do
      let p := stage.prog
      s.tyCheck p
      if s.o.out.repReport && stage.role == .unbox then
        emitAll ((RepReport.conversionReport stage.name p).toArray.map fun r => .line true r.line)
      if s.o.out.edges && stage.role == .unbox then
        emitAll ((Edges.lines s.o.target.layout { flags := s.o.front.toLayoutPolicy } true p).map (.line true ·))
      (s.watch.snap stage : m (Option Program))
    unique := fun ures => do
      unless explain do return #[]
      let infer := (ures.inferred.filter (f.shows <| hide.unname ·.fn)).map fun i =>
        let pos := f.position diag.1 (hide.unname i.fn)
        let ps := ",".intercalate (i.params.map fun (x, o) => s!"x_{x}:{o.getD "-"}")
        s!"unique\tinfer\t{pos}\t{i.fn}\tparams={ps}\tret={i.ret.getD "-"}"
      return (infer ++ (ures.facts.filter (f.shows <| hide.unname ·.fn)).map fun r => s!"unique\tfact\t{r.fn}@{r.node}\tx_{r.var}\t{r.st}").toArray
    note := fun n => if explain && f.shows (hide.unname n.fn) then emit (.diag true "unique\tnote\t" diag.1 false n none hideOpt hideOpt) else pure ()
    warn := fun ds => emitAll ((ds.filter (f.shows <| hide.unname ·.fn)).toArray.map fun d => .diag true "" diag.1 diag.2 d none hideOpt none)
    survey := fun p => if explain then some <$> s.survey p else pure none
    tick := fun name => s.timing (.tick name)
    input := s.watch.input.map fun g name c t p => (g name c t hide p : m Unit)
    output := s.watch.output.map fun g name s => (g name s : m Unit) }

private def Stage.reportSums (s : Stage m) : MM m Unit := do
  let explain := s.o.out.explain
  let misses := s.demand.misses
  if s.f.sums.isEmpty || !(explain || misses) then return
  let mut sums : Std.HashMap Ty.Lean (String × Option (Miss.Reason × String)) := {}
  for (key, outcome) in s.f.sums do
    match outcome with
    | .byValue => if explain then sums := sums.insert key (key.render, none)
    | .kept why => sums := sums.insert key (key.render, some (Miss.sumReason why, why.text))
  if sums.isEmpty then return
  let mut lines := #[]
  let mut kept := #[]
  for d in s.f.p0.decls do
    let sites := d.foldBinders (fun a x t => match sums[t.key]? with
      | some (ty, outcome) => a.push (x, ty, outcome)
      | none => a) #[]
    for (x, ty, outcome) in sites do
      let fn := d.name
      match outcome with
      | none => lines := lines.push s!"sum\t{fn}\tx_{x}\tby-value\t{ty}\t-"
      | some (reason, detail) =>
        if explain then lines := lines.push s!"sum\t{fn}\tx_{x}\tkept\t{ty}\t{detail}"
        if misses then kept := kept.push { pass := .sum, fn, subject := s!"x_{x},{ty}", reason, detail : Miss.Miss }
  if misses then modify fun a => { a with misses := a.misses ++ kept }
  if explain then s.emitAll ((lines.qsort (· < ·)).map (.line true ·))

private def Stage.runPasses (s : Stage m) : MM m Passed := do
  s.reportSums
  s.tyCheck s.f.p0
  match ← (Pipeline.runWith s.hooks s.cfg s.o.test false s.f.p0).run with
  | .ok (r, _) =>
    if s.o.out.repReport then
      s.emitAll ((RepReport.report s.f.p0 r.prog).toArray.map fun x => .line true x.line)
    pure { prog := r.prog, notes := r.notes, joins := r.asked, checks := { unique := r.unique, noAlloc := some r.noAlloc, hide := s.hide } }
  | .error (.msg x) => throw { err x with hide := s.hideOpt }
  | .error (.fail f) => throw { msg := .fail f, hide := s.hideOpt }
  | .error (.retry back) => throw { msg := .retry back, hide := s.hideOpt }
  | .error (.diags ds ctx footer) | .error (.unique ds ctx footer) => throw { msg := .diags ds ctx ("\n" ++ footer), hide := s.hideOpt }

private def Stage.check32 (s : Stage m) (P : Passed) : MM m Unit := do
  if let some f := Target.refusal32? s.f.tgt P.prog then
    P.fail { msg := .fail f }

private def Stage.dumpDecls (s : Stage m) (P : Passed) : MM m Unit := do
  let f := s.f
  let o := s.o
  let p0 := f.p0
  let prog := P.prog
  let emit := s.emit
  if let some d := o.out.dumpDir then
    let ls := (p0.decls.map fun x => s!"p0\t{x.name}\t{PassCache.hashDecl x}") ++ (prog.decls.map fun x => s!"final\t{x.name}\t{PassCache.hashDecl x}")
    let txt := "\n".intercalate ls ++ "\n"
    emit (.file (System.FilePath.mk d / s!"{f.modName}.{CText.hex16 (hash txt)}.tsv").toString txt false)

private def Stage.siteNotes (s : Stage m) (P : Passed) : List Unbox.Note :=
  let f := s.f
  let o := s.o
  let prog := P.prog
  let notes := P.notes
  if let some (file, _) := o.out.report then
      let fss := Report.findings prog
      notes.map fun n =>
        let s : Option Report.Finding := match n.kind with
          | .conv dir origin =>
            let w := (prog.decls.find? (·.madeAs .hpl == some n.decl)).map (·.name)
            (if origin.forLean then [n.decl] else w.toList ++ [n.decl]).findSome? fun g =>
              ((fss.find? (·.1.name == g)).map (·.2.2)).bind (·.find? fun r =>
                match r.event with
                | .conv c => c.dir == dir && c.site == n.site
                | _ => false)
          | .layout => none
        { n with siteId := s.map (·.site), pos := f.position file n.decl }
    else notes

private def Stage.allMisses (s : Stage m) (acc : Acc) (notes : List Unbox.Note) : Array Miss.Miss :=
  acc.misses ++ notes.toArray.filterMap Miss.ofNote ++ MissShape.program s.f.p0

private def Stage.emitted (s : Stage m) (prog : Program) : Name → Bool :=
  if s.o.flags.off .dead || prog.entry?.isNone then fun _ => true else
  let roots := prog.entry?.toList ++ s.f.leanRoots.toList ++ prog.callbacks.map (·.fn) ++ s.f.ffiExports.map (·.2) ++
    (prog.decls.filter (·.flatOf?.isSome)).map (·.name)
  let g : Graph Name := prog.decls.foldl (fun g d => g.insert d.name (d.body.callees ++ d.body.closFns)) {}
  (Graph.reach g roots).contains

private def Stage.fusedCheck (s : Stage m) (P : Passed) (acc : Acc) : MM m Unit := do
  if s.demand.fused.isEmpty then return
  let diag := s.o.out.diag
  let prog := P.prog
  let fds := Expect.fusedCheck prog (s.emitted prog) s.demand.fused acc.fuse acc.inl
  unless fds.isEmpty do
    P.fail { msg := .diags fds.toList (some prog) (if diag.2 then "" else s!"\nhpl: {fds.size} @[fused] error(s); nothing written") }

private def Stage.expectCheck (s : Stage m) (P : Passed) (acc : Acc) (allMisses : Array Miss.Miss) : MM m Unit := do
  let f := s.f
  let o := s.o
  let diag := o.out.diag
  let explain := o.out.explain
  let prog := P.prog
  let emitAll := s.emitAll
  if o.out.expectWrite then
    emitAll ((Expect.render prog (s.emitted prog) f.shows allMisses).map (.line false ·))
  else
    let attrs := f.expectAttrs
    unless attrs.isEmpty do
      let (ds, ns) := Expect.check diag.1 prog (s.emitted prog) attrs allMisses acc.inl
      if explain then emitAll (ns.map (.line true ·))
      unless ds.isEmpty do
        P.fail { msg := .diags ds.toList none (if diag.2 then "" else s!"\nhpl: {ds.size} @[expect] violation(s) in {diag.1}; nothing written") }
    if let some (ef, text?) := f.expectFile then
      let text ← match text? with
        | .ok t => pure t
        | .error _ => P.fail (err s!"leaner: --expect: cannot read {ef}")
      match Expect.parse ef text with
      | .error e => P.fail (err s!"{e}\nhpl: --expect: nothing written")
      | .ok ls =>
        let (ds, ns) := Expect.check ef prog (s.emitted prog) ls allMisses acc.inl
        if explain then emitAll (ns.map (.line true ·))
        unless ds.isEmpty do
          P.fail { msg := .diags ds.toList none (if diag.2 then "" else s!"\nhpl: {ds.size} expect violation(s) in {ef}; nothing written") }

private def Stage.renderReports (s : Stage m) (P : Passed) (allMisses : Array Miss.Miss) : MM m Unit := do
  let f := s.f
  let o := s.o
  let diag := o.out.diag
  let prog := P.prog
  let checks := P.checks
  let emit := s.emit
  let emitAll := s.emitAll
  if let some path := o.out.convLoop then
    let file := f.modName.toString
    let ls := Report.convLoopLines file (f.position file) prog true f.shows
    emit (.file path (String.join (ls.toList.map (· ++ "\n"))) true)
  if let some (file, json) := o.out.report then
    let only := o.out.only
    let posOf := f.position file
    emitAll ((Report.render file posOf only prog json f.shows).map (.line false ·))
    if s.demand.reportMiss then
      emitAll ((allMisses.filter (f.shows ·.fn)).map fun mi => .line false (Miss.render (posOf mi.fn) (Report.shortName mi.fn) mi json))
    if only.isEmpty || only.contains "no_alloc" then
      emitAll (((checks.noAlloc.getD #[]).filter (f.shows ·.fn)).map fun n => .diag false "" file json n none none none)
    if only.isEmpty || only.any (fun k => k == "par" || k.startsWith "par.") then
      emitAll ((ParCand.render posOf prog json fun d => f.shows d.name && f.fromModule d).map (.line false ·))
  if let some json := o.out.own then
    let some ures := checks.unique | P.fail (err "leaner: --explain: the uniqueness checker did not run")
    emitAll ((Explain.renderWith (f.position diag.1) ures prog json f.shows).map (.line false ·))

private def specializableLoops (p0 prog : Program) (visible : NameSet) (noinline : Name → Bool)
    (graph : Graph Name) (recursive : Std.HashSet Name) : NameSet := Id.run do
  let mut loops : NameSet := {}
  for d in prog.decls do
    unless d.made.any (fun (_, tag) => tag matches .fast | .callPat _) do continue
    let n := d.origin
    unless visible.contains n && !loops.contains n do continue
    let some src := p0.decl? n | continue
    unless (graph.getD n []).contains n && CallPat.loopSized src && (Inline.blocked noinline {} src).isNone do continue
    loops := loops.insert n
  if loops.isEmpty then return {}
  let globals := CallPat.constantGlobals p0
  let mut selected : NameSet := {}
  for d in p0.decls do
    unless visible.contains d.name && (graph.getD d.name []).any loops.contains do continue
    unless (Inline.assess noinline recursive {d.name} d).loop.isNone do continue
    let defs := Version.lets {} d.body
    for (g, args) in d.body.calls do
      unless loops.contains g do continue
      let values := args.filterMap fun a => defs[CallPat.resolve defs a.var]?.bind (CallPat.constant? globals)
      if !values.isEmpty && CallPat.constantsFit values then selected := selected.insert g
  return selected

private def Stage.iface (s : Stage m) (P : Passed) (backend : EmitC.Backend) (abi : Abi.Interface)
    (input : OutputInputs) : MM m Iface := do
  let f := s.f
  let prog := backend.prog
  let symbols := Std.HashMap.ofList input.symbols.toList
  let symOf (n : Name) : Except String String := do
    let some i := symbols[n]? | throw s!"leaner: missing output symbol for `{n}` in `{f.modName}`"
    i.symbol
  let imported (n : Name) : Bool := symbols[n]?.any (·.imported)
  let vis := s.cfg.outside.hpli
  let monos := Std.HashMap.ofList input.signatures.toList
  let mono (n : Name) : Except String String := do
    let some sig := monos[n]? | throw s!"leaner: missing projected interface signature of `{n}` in `{f.modName}`"
    return sig
  let cloned : NameSet := f.pre.refinedBase.foldl (fun s (_, g) => s.insert g) {}
  let shapes (g : Name) (role : Made) : Option (Array Json) := do
    guard (cloned.contains g == (role == .refined))
    (f.refinedOutM[g]?).join.map (·.map Abi.ShapeData.json)
  let facts := Thunk.mk fun _ => f.facts.index
  let graph := Thunk.mk fun _ => f.p0.callGraph
  let recursive := Thunk.mk fun _ => Inline.recursive f.p0 graph.get
  let loops := Thunk.mk fun _ => specializableLoops f.p0 prog vis facts.get.noinline graph.get recursive.get
  let preferSource (n : Name) : Bool := Id.run do
    let some d := f.p0.decl? n | return true
    if d.internal || !d.made.isEmpty || f.origins.contains n || (facts.get.find? n).isNone then return true
    return (Inline.assess facts.get.noinline recursive.get {n} d).loop.isNone ||
      (recursive.get.contains n && loops.get.contains n)
  let (hpli, exports) ← match abi.render symOf mono shapes preferSource with
    | .ok (ls, ex) => pure (String.join (ls.toList.map (· ++ "\n")), ex)
    | .error e => P.fail (err e)
  let exports := exports ++ f.ffiExports.filterMap fun (s, d) =>
    if prog.declMap.contains (Import.ffiEntryName d) then some (Import.ffiEntryName d, "__wrap_" ++ s) else none
  return { backend, symOf, imported, hpli, exports }

private def Stage.fnCache (s : Stage m) : Option EmitC.FnCache := s.f.fnCache.map fun file => { file, ident := s.f.hplHash, check := s.o.test.passCacheCheck }

private def Stage.emitIn (s : Stage m) (I : Iface) (sp : Bool) : EmitC.EmitIn :=
  let f := s.f
  let o := s.o
  let fl := o.flags
  let prog := I.backend.prog
  let opts : EmitC.EmitOpts := { restrict := !fl.off .restrict, inout := !fl.off .inout, slotOn := !fl.off .slot, eagerReuse := !fl.off .eagerReuse, parallel := !fl.off .par,
                                 certify := o.test.certify, native := !fl.off .native, keep := !fl.off .keepFields, aggRegs := f.tgt.aggRegs, regBytes := f.tgt.regBytes, layout := f.tgt.layout }
  { opts, sp, trace := o.out.trace, defer := o.out.defer, exports := I.exports, boxed := f.boxed.toList
    prof := o.out.profile.map fun file => prog.decls.map fun d => (d.name, f.position file d.name)
    dbg := o.out.dbg.map fun file => prog.decls.map fun d => (d.name, f.position file d.name) }

def splitProviders (o : Options.Config) (entry : Bool) : Bool :=
  entry && o.out.split == 1 && o.link.runtime == .leaner && o.link.ffi.isEmpty && !o.link.allowRt &&
    !o.out.units && !o.flags.lowOpt && o.out.dbg.isNone

private def Stage.emitC (s : Stage m) (P : Passed) (I : Iface) : MM m Emitted := do
  let f := s.f
  let o := s.o
  let pre := f.pre
  let prog := I.backend.prog
  let symOf := I.symOf
  let imported := I.imported
  let exports := I.exports
  let fnCache := s.fnCache
  let rb := Std.HashMap.ofList pre.refinedBase
  let emitC (sp : Bool) : Except String (C.CUnit × Array (ByteArray × ByteArray) × Nat × ByteArray × Nat) :=
    I.backend.emitUnit symOf imported (s.emitIn I sp) (fnCache := fnCache) (modSfx := f.mainMangle) (unref := fun n => rb.getD n n) (bignum := pre.bignum == "lean") (bnGmp := pre.bignum == "gmp")
  let mut fnEntries : Array (ByteArray × ByteArray) := #[]
  let mut fnHits := 0
  let mut fnOuter : ByteArray × Nat := (ByteArray.empty, 0)
  let auto := o.out.auto
  let mut one : Option C.CUnit := none
  if splitProviders o prog.entry?.isSome || (o.out.split == 0 && (auto.1 == 0 || auto.2)) then
    match emitC false with
    | .ok (u, es, h, ou, n) => fnEntries := fnEntries ++ es; fnHits := fnHits + h; fnOuter := (ou, n); one := some u
    | .error e => P.fail (err e)
  let chunked := match one with
    | some u => auto.1 > 0 && (EmitC.oneFile u).utf8ByteSize > auto.1
    | none => true
  let mut unit : C.CUnit := one.getD default
  let mut plan : Option EmitC.Chunk.Plan := none
  if chunked then
    match emitC true with
    | .ok (u, es, h, ou, n) => fnEntries := fnEntries ++ es; fnHits := fnHits + h; fnOuter := (ou, n); unit := u
    | .error e => P.fail (err e)
    match EmitC.chunkPlan prog exports unit o.out.split auto f.mainMangle with
    | .ok p => plan := some p
    | .error e => P.fail (err e)
  return { unit, plan, fnEntries, fnHits, fnOuter }

private def Stage.cModelReport (s : Stage m) (I : Iface) : MM m Unit := do
  let o := s.o
  let symOf := I.symOf
  let exports := I.exports
  let emit := s.emit
  let emitAll := s.emitAll
  if o.test.cModel then
    match I.backend.cItems symOf { exports } with
    | .ok items =>
      let fs := C.Item.fns items
      let bad := fs.filter (!·.parses)
      emit (.line true s!"c-model\tfns={fs.length}\tmodelled={(fs.filter (·.modelled)).length}\tprogram={C.modelled? items}\tunparsed={bad.length}")
      unless bad.isEmpty do emit (.line true s!"c-model\tunparsed:\t{bad.map (·.sym)}")
      match I.backend.emitUnit symOf I.imported (s.emitIn I false) with
      | .ok (u, _) => emit (.line true s!"c-model\tcallees\tunresolved={u.unresolved.length}\t{" ".intercalate u.unresolved}")
      | .error e => emit (.line true s!"c-model\tcallees\terror\t{e}")
      let tagged := (fs.filter (!·.modelled)).map fun f =>
        (f.sym, dedup (f.raws.flatMap fun r => match (C.patNames r).toList.filterMap CText.family with
          | [] => ["c-form"]
          | ks => ks))
      emit (.line true s!"c-model\tfamilies\tunmodelled={tagged.length}\tone={(tagged.filter (·.2.length == 1)).length}\tseveral={(tagged.filter (·.2.length > 1)).length}")
      emitAll (CText.familyOrder.toArray.filterMap fun k =>
        let hit := tagged.filter (·.2.contains k)
        if hit.isEmpty then none
        else some (.line true s!"c-model\tfamily\t{k}\tfns={hit.length}\tsole={(hit.filter (·.2.length == 1)).length}"))
      emitAll (tagged.toArray.map fun (sym, ks) => .line true s!"c-model\tunmodelled\t{sym}\t{",".intercalate (CText.familyOrder.filter ks.contains)}")
    | .error e => emit (.line true s!"c-model\terror\t{e}")

private def Stage.fnStore (s : Stage m) (E : Emitted) : MM m (Option ByteArray) := do
  let o := s.o
  let fnCache := s.fnCache
  let fnEntries := E.fnEntries
  let fnHits := E.fnHits
  let fnOuter := E.fnOuter
  if let some fc := fnCache then
    let es := fnEntries
    let hits := fnHits
    if o.out.timings then s.timing (.line true s!"time\tfncache\thit={hits}\tmiss={es.size - hits}")
    let es' := (es.foldl (fun (m : Std.HashSet ByteArray × Array (ByteArray × ByteArray)) e =>
      if m.1.contains e.1 then m else (m.1.insert e.1, m.2.push e)) ({}, #[])).2
    let (outer, items) := fnOuter
    let same := hits == es.size && es'.size == items
    if same then return none
    let fn := if same then fc.file else PassCache.fnEntry outer es'
    return some (PassCache.bundle s.f.hplHash fn)
  return none

end

def runPasses {m : Type → Type} [Monad m] (lib : LibTable) (out : Array Out → m Unit) (f : Ix) (o : Options.Config) (w : Watch m) :
    m (Except Err Ran) := do
  let r ← (((Stage.make lib out w f o).runPasses : MM m Passed).run {}).run
  return r.map fun (P, _) => { prog := P.prog, notes := P.notes, checks := P.checks }

set_option maxRecDepth 2048 in
def midWith {m : Type → Type} [Monad m] (lib : LibTable) (out : Array Out → m Unit) (f : Ix) (o : Options.Config)
    (watch : Watch m := .none) : m (Except Err Mid) := do
  let r ← ((go : MM m Mid).run {}).run
  return r.map (·.1)
where
  go : MM m Mid := do
    let s : Stage m := Stage.make lib out watch f o
    let P ← s.runPasses
    s.check32 P
    s.dumpDecls P
    let backend ← match EmitC.Backend.of P.prog with
      | .ok b => pure b
      | .error e => P.fail (err e)
    let abi ← match Abi.Interface.of backend.prog s.cfg.outside.hpli.contains s.copies with
      | .ok i => pure i
      | .error e => P.fail (err e)
    let r := PassCache.outputReads f.p0 f.pre backend f.infoM.contains abi.bases P.joins o.edges
    let input ← match f.project r with
      | .ok input => pure input
      | .error e => P.fail (err e)
    let notes := s.siteNotes P
    let acc ← get
    s.fusedCheck P acc
    let allMisses := if s.demand.misses then s.allMisses acc notes else #[]
    s.expectCheck P acc allMisses
    s.renderReports P allMisses
    let I ← s.iface P backend abi input
    let openRecs := if o.edges then some (f.openEdges P.prog input I.symOf) else none
    let E ← s.emitC P I
    s.cModelReport I
    let fnStore ← s.fnStore E
    s.timing (.tick "emit")
    let value : PassCache.Value := {
      generated := r.generated, hasOutput := (← get).hasOutput
      abiConversions := if f.reportAbi then
        let kept := Std.HashMap.ofList f.kept.toList
        Edges.abiConversions P.prog fun n => kept[n]?.map (·.text)
      else #[]
      unit := E.unit, plan := E.plan, notes, hpli := I.hpli, names := r.names, entry? := P.prog.entry?, reads := r.reads,
      bases := r.bases, joins := r.joins
      copies := P.prog.libraryCopies.toArray
      links := r.reads.foldl (fun a n => if I.imported n then match I.symOf n with | .ok s => (a.push (s, n)).push (s ++ "___boxed", n) | .error _ => a else a) #[]
      openRecs, edges := r.edges }
    return { value, fnStore, checks := P.checks }


structure Retry where
  csimpOwner : Array (Name × Name) := #[]
  csimpCopies : Array Name := #[]
  csimpSkip : Array (Name × String) := #[]
  cloneSkip : Array (Name × String) := #[]
  clones : Array (Name × Name) := #[]

structure Skip where
  csimp : Array (Name × String) := #[]
  clone : Array (Name × String) := #[]

structure Staged where
  front : Front
  opts : Options.Config
  retry : Option Retry := none
  cache : Option (String × String) := none

structure BackIn where
  outs : Array Out := #[]
  result : Except (Msg × Option Fresh.Hide) PassCache.Value

def Retry.skip (r : Retry) : Skip := { csimp := r.csimpSkip, clone := r.cloneSkip }

def Retry.ofFail (r : Retry) (f : Fail) : Option (Skip × Option String) := do
  let skip := r.skip
  let (fn, why) ← f.culprit?
  let line := f.retryLine
  let owner : Std.HashMap Name Name := Std.HashMap.ofList r.csimpOwner.toList
  if let some h := CSimpLogical.ownerOf owner fn.toName then
    if r.csimpCopies.contains h && !r.csimpSkip.any (·.1 == h) then
      return ({ skip with csimp := r.csimpSkip.push (h, s!"a pass failed on its second lowering: {why}") }, line)
  let (g, c) ← r.clones.find? fun (_, c) => fn == c.toString || fn.startsWith (c.toString ++ ".")
  if r.cloneSkip.any (·.1 == g) then none
  return ({ skip with clone := r.cloneSkip.push (g, if fn == c.toString then why else s!"{why} (in hpl's copy `{fn}`)") }, line)

def retryOf (r : Retry) (e : Err) : Option (Skip × Option String) :=
  match e.msg with
  | .retry back =>
    let back := back.filter fun (h, _) => !r.csimpSkip.any (·.1 == h)
    if back.isEmpty then none
    else some ({ r.skip with csimp := r.csimpSkip ++ back }, none)
  | .fail f => r.ofFail ((e.hide.map fun h => f.mapStr h.str).getD f)
  | .text _ | .diags .. => none

def mid (lib : LibTable) (f : Front) (o : Options.Config) : Except Err Mid :=
  let (r, outs) := (midWith (m := StateM (Array Out)) lib (fun xs => modify (· ++ xs)) f.index o).run #[]
  match r with
  | .ok v => .ok { v with outs }
  | .error e => .error { e with outs }

end Hpl.Mid
