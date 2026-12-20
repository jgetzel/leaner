module

public import Hpl.Sem.Lib
public import Hpl.Sem.Interp
public import Hpl.Base.Options
public import Hpl.Check.OracleOpts
public import Hpl.Check.OracleGen
import Hpl.Check.OracleLcnf
public import Hpl.Front.Fresh
public import Hpl.Front.Import.Program
import Hpl.Check.LbCheck
public import Hpl.Back.LeanSide
import Hpl.Check.OracleTables
import Hpl.Driver.Driver.Stages
import Hpl.Driver.Driver.Source
import Hpl.Front.LeanWf
import Hpl.Front.IRUtil
import Hpl.Pass.ReuseBase
import Hpl.Spec.Oracle
import Hpl.Spec.Lib
public import Hpl.Spec.PassCache
import Hpl.Pass.Layout
import Hpl.Pass.RcCheck
import Hpl.Pass.PlaceCheck
import Hpl.Pass.Facts
import Lean.Compiler.LCNF.PhaseExt
import Hpl.Front.Import.Clone
import Hpl.Front.Import.Rt
import Hpl.Pass.CallPat
import Hpl.Pass.RefCell
import Hpl.Pass.Take
import Hpl.Pass.StrList
import Hpl.Pass.ArgProj
import Hpl.Pass.Acc
import Hpl.Pass.StrRun
import Hpl.Pass.RevPrefix
import Hpl.Pass.InPlacePerm
import Hpl.Pass.Inline
import Hpl.Pass.Kjp
import Hpl.Pass.Tuple
import Hpl.Pass.Closure
import Hpl.Pass.Fuse.Program
import Hpl.Pass.Fuse.Foldr
import Hpl.Pass.Trmc
import Hpl.Pass.Late
import Hpl.Pass.WalkTuple
import Hpl.Pass.Version
import Hpl.Pass.Nest
import Hpl.Pass.NestHoist
import Hpl.Pass.OwnFrag
import Hpl.Pass.Unbox.Hints
import Hpl.Pass.Unbox.Conv
public import Hpl.Pass.Lower
import Hpl.Pass.Unbox.Program
import Hpl.Pass.Unbox.Const
import Hpl.Pass.Unbox.Loop
import Hpl.Pass.Unbox.Rebox
import Hpl.Pass.OpenPrim
import Hpl.Pass.FloatIn
import Hpl.Pass.IntRange
import Hpl.Back.Abi
import Hpl.Pass.PlaceElab
import Hpl.Pass.Drop
import Hpl.Pass.SlotMove
import Hpl.Pass.Fold
import Hpl.Pass.Nonblocking
import Hpl.Pass.ParCheck
import Hpl.Pass.ParJoin
import Hpl.Pass.CSimpLogical
import Hpl.Pass.Elems
import Hpl.Base.Bignum
import Hpl.Pass.Soa
import Hpl.Pass.Cse
import Hpl.Pass.EmitFacts
import Hpl.Pass.Redirect
import Gear.Dedup
open Gear

public section

open Lean Compiler.LCNF Meta

namespace Hpl.Oracle
open Interp

def runSummary (r : Run) : String :=
  match r.result with
  | .ok o => o.render ++ (if r.panics.isEmpty then "" else s!" panics={r.panics.size}") ++
      (if r.out.isEmpty then "" else s!" out={repr r.out}")
  | .error e => e.str

private def cloParams (clo : Std.HashMap Name (Option (List (Lean.Expr × Option Lean.Expr)))) (arity : Nat) (fn : Name) :
    Except Name (Option (List (Lean.Expr × Option Lean.Expr))) := do
  let some ps? := clo[fn]? | throw fn
  if let some ps := ps? then
    if ps.length == arity then return some ps
  match fn with
  | .str p s => if s.startsWith "_hpl" then cloParams clo arity p else return none
  | _ => return none

private def cloFact (gd : CaseInputs) (fn : Name) (arity : Nat) : GR (Option (List (Lean.Expr × Option Lean.Expr))) :=
  match cloParams gd.clo arity fn with
  | .ok ps => pure ps
  | .error n => throw (.missing s!"the closure parameters of {n}")

private inductive Comparison where
  | same
  | refused (reason : String)
  | different

private def Comparison.both : Comparison → Comparison → Comparison
  | .different, _ | _, .different => .different
  | .refused w, _ | _, .refused w => .refused w
  | .same, .same => .same

mutual
private def sameOV (gd : CaseInputs) (ca cb : Ctx) (steps cases depth : Nat) (a b : OV) : GR Comparison := do
  match a, b with
  | .clo f n xs, .clo g m ys =>
    if n < xs.length || m < ys.length || n - xs.length != m - ys.length then return .different
    if depth == 0 then return .refused s!"closure {f}: application limit"
    let ps ← match ← cloFact gd f.toName n with
      | some ps => pure (some (ps.drop xs.length))
      | none => pure ((← cloFact gd g.toName m).map (List.drop ys.length))
    let some ps := ps | return .refused s!"closure {f}: no matching parameter types"
    let mut result := Comparison.refused s!"closure {f}: no samples"
    for _ in [0:cases] do
      let sample ← try
          let args ← ps.mapM fun (t, h) => genObjF gd.gen t 0 h
          let ra := applyRun ca a args steps
          match ra.result with
          | .error e => pure (.refused s!"closure {f}: {e.str}")
          | .ok _ => sameRun gd ca cb steps cases (depth - 1) ra (applyRun cb b args (max steps (10 * ra.steps)))
        catch e => match e with
          | .noGen t => pure (.refused s!"closure {f}: no input generator for `{t}`")
          | .msg w => pure (.refused s!"closure {f}: {w}")
          | .missing _ => throw e
      if sample matches .different then return .different
      unless result matches .same do result := sample
    return result
  | .ctor t os d, .ctor t' os' d' =>
    if t != t' || d != d' then return .different
    sameList gd ca cb steps cases depth os os'
  | .arr xs, .arr ys => sameList gd ca cb steps cases depth xs ys
  | .sarr e xs, .sarr e' ys =>
    if e != e' then return .different
    sameList gd ca cb steps cases depth xs ys
  | .struct xs, .struct ys => sameList gd ca cb steps cases depth xs ys
  | .sum t xs, .sum t' ys =>
    if t != t' then return .different
    sameList gd ca cb steps cases depth xs ys
  | .mref x, .mref y => sameOV gd ca cb steps cases depth x y
  | _, _ => return if a == b then .same else .different
termination_by (depth, 1, sizeOf a)

private def sameList (gd : CaseInputs) (ca cb : Ctx) (steps cases depth : Nat) : List OV → List OV → GR Comparison
  | [], [] => return .same
  | x :: xs, y :: ys => do
    let r ← sameOV gd ca cb steps cases depth x y
    if r matches .different then return .different
    return r.both (← sameList gd ca cb steps cases depth xs ys)
  | _, _ => return .different
termination_by xs _ => (depth, 1, sizeOf xs)

private def sameRun (gd : CaseInputs) (ca cb : Ctx) (steps cases depth : Nat) (a b : Run) : GR Comparison :=
  match a.result, b.result with
  | .ok x, .ok y =>
    if a.panics.size != b.panics.size || a.out != b.out then return .different
    else sameOV gd ca cb steps cases depth x y
  | _, _ => return .different
termination_by (depth, 2, 0)
end

deriving instance BEq for Lit, Expr
private instance : BEq Code := ⟨Code.beqWith (· == ·)⟩

private def rcStages (stages : Array Stage) (out : IO.Ref (Array (String × Array (Name × String)))) : IO Unit := do
  let mut prev : Option RcCheck.Cx := none
  let mut was : Std.HashMap Name (Decl × Option String) := {}
  for s in stages do
    unless s.counted do continue
    let cx := RcCheck.cxOf s.prog
    let same := prev.any (Ownership.sameContext cx)
    out.modify (·.push (s.name, #[]))
    let mut now : Std.HashMap Name (Decl × Option String) := {}
    for d in s.prog.decls do
      let run := fun _ : Unit => match RcCheck.check cx d with
        | .ok () => none
        | .error m => some m
      let r := match was[d.name]? with
        | some (d', r) => if same && Ownership.sameInput d' d then r else run ()
        | none => run ()
      now := now.insert d.name (d, r)
      if let some m := r then out.modify fun a => a.modify (a.size - 1) fun (n, fs) => (n, fs.push (d.name, m))
    prev := some cx
    was := now

private def viaTag : Goals.Via → Nat
  | .decl _ => 1
  | .static => 2
  | .raw _ => 3
  | .int _ => 4
  | .prim _ => 5
  | .aux _ => 6
  | .none => 7

private def libAgreement (facts : PassCache.Facts) (j l : Ctx) : Array (Name × String) := Id.run do
  let ix := facts.index
  let mut bad : Array (Name × String) := #[]
  for (k, _) in j.consts0.toList do
    unless l.consts0.contains k do bad := bad.push (k, "a constant the judge computed is not in L's consts0")
  for (a, x) in j.adts.toList do
    unless (l.adts[a]?.map reprStr) == some (reprStr x) do bad := bad.push (Name.mkSimple a.render, "an ADT the judge reads differs in L")
  for (n, d) in j.aux.toList do
    unless (l.aux[n]?.map (·.body)) == some d.body do bad := bad.push (n, "the judge's body is not L's aux body")
  for (n, e) in j.exts.toList do
    if Goals.deniedName n j.exts[n]? || ix.init n then continue
    let top := Goals.via j e
    let inAux := Goals.via (Goals.auxMode j) e
    if viaTag top == 7 && viaTag inAux == 7 then continue
    match l.exts[n]? with
    | none => bad := bad.push (n, "the judge answers it; L has no descriptor")
    | some e' =>
      if !(e'.name == e.name && reprStr e'.kind == reprStr e.kind && e'.int == e.int && e'.params.length == e.params.length) then
        bad := bad.push (n, "route fields differ (name, kind, int or arity)")
      else
        if viaTag top != 7 && viaTag top != viaTag (Goals.via l e') then bad := bad.push (n, "the top-level route differs")
        if viaTag inAux != 7 && viaTag inAux != viaTag (Goals.via (Goals.auxMode l) e') then bad := bad.push (n, "the aux-mode route differs")
  return bad


structure Tally where
  cases : Nat := 0
  compared : Nat := 0
  bad : Nat := 0
  refused : Nat := 0
  fuel : Nat := 0
  unattr : Nat := 0
  facts : Nat := 0
  lines : Array String := #[]
  seenRef : Std.HashSet String := {}
  strided : Std.HashSet String × Std.HashSet String := ({}, {})
  sums : Std.HashSet String × Std.HashSet String := ({}, {})

abbrev V := StateT Tally CoreM

def emit (l : String) : V Unit := modify fun t => { t with lines := t.lines.push l }

def flag (l : String) : V Unit := modify fun t => { t with bad := t.bad + 1, lines := t.lines.push l }

def findingKey (f : Name) (m : String) : String := s!"{f}\x00{m}"

def findingKeys (found : Array (Name × String)) : Std.HashSet String :=
  found.foldl (fun h (f, m) => h.insert (findingKey f m)) {}

def freshFindings (known : Std.HashSet String) (found : Array (Name × String)) (dedup := false) : Array (Name × String) :=
  let fresh := found.filter fun (f, m) => !known.contains (findingKey f m)
  if dedup then (fresh.foldl (fun (seen, out) x => if seen.contains (findingKey x.1 x.2) then (seen, out) else (seen.insert (findingKey x.1 x.2), out.push x))
    (({} : Std.HashSet String), (#[] : Array (Name × String)))).2 else fresh

structure EndTab where
  env : Rep.Env
  table : Lower.Table
  decls : Std.HashMap Name Decl
  shaped : Std.HashSet Ty.Key
  datas : Ty.Datas

def EndTab.of (shaped : Std.HashSet Ty.Key) (p : Program) : EndTab :=
  { env := Rep.Env.of p, table := Lower.Table.of Target.host.layout {} p, decls := p.declMap, shaped, datas := p.datas }

def EndTab.ends (t : EndTab) (f : Name) : Interp.Ends :=
  if t.env.sigSite f none matches some .leanResult | some .callback then {} else
  match t.decls[f]? with
  | none => {}
  | some d => if d.global.isSome then {} else
    let endAt (pos : Option Nat) (tl : Place.TL) : Option (Ty × Bool) := do
      guard (tl.lay == .obj)
      let ty ← t.table.canon tl.key
      guard (ty matches .adt _ | .arr _ | .struct .. | .sum _)
      return (ty, Unbox.slotEnd t.shaped (t.env.sigSite f pos) ty)
    let cellAt (tl : Place.TL) : Option Ty.Lean :=
      if tl.lay == .obj && !((t.table.canon tl.key).any (· matches .adt _ | .arr _ | .struct .. | .sum _)) then some tl.key else none
    { params := d.params.zipIdx.map fun ((_, tl), i) => endAt (some i) tl, ret := endAt none d.ret,
      keys := d.params.map fun (_, tl) => cellAt tl, retKey := cellAt d.ret, canon := t.table.canon,
      field := fun k c s => (t.datas.keyAt k (some c) s).map fun fk => (fk, t.datas.paramAt k (some c) s) }

structure Evaluation where
  name : String
  cx : Ctx
  hide : Fresh.Hide := {}
  ends : Option EndTab := none

structure Judging where
  ctxs : Array Evaluation
  heap0 : Nat
  agree : Array (Name × String)

structure Snapshots where
  roots : Array Decl
  p0 : Program
  inp : Import.ImportIn
  stages : Array Stage
  facts : PassCache.Facts
  inputs : Driver.Pre
  hide : Fresh.Hide

structure Stock where
  decls : Std.HashMap Name Decl
  exts : Std.HashMap Name ExtFn
  prims : Std.HashMap Name Prim
  adts : Std.HashMap Ty.Key AdtInfo
  why : Std.HashMap Name String

structure References extends Reference where
  stock : Option Stock

def rootDecls (o : Opts) (p0 : Program) : CoreM (Array Decl) := do
  let mut roots := #[]
  for d in p0.decls do
    if d.internal || (p0.entry? == some d.name && o.mainArgs.isNone) then continue
    if o.noRoots || (!o.only.isEmpty && !o.only.any (d.name.toString.endsWith ·)) then continue
    if !o.typed && (← getLocalImpureDecl? d.name).isNone then continue
    roots := roots.push d
  return roots

private def oracleRaw : Std.HashMap Name RawPrim :=
  rtRawPrims.foldl (fun m (n, p) => m.insert n p) Goals.rawTab

def reference (lib : LibTable) (o : Opts) (snaps : Snapshots) : CoreM References := do
  let { p0, inp, stages, inputs, hide, roots, .. } := snaps
  let aux0 : Std.HashMap Name Decl := (Fresh.renAll hide.name p0).declMap
  let mut es : Std.HashMap Name ExtFn := if inputs.bake then Goals.judgeExts inputs p0 else {}
  for s in stages do for e in s.prog.exts do es := es.insert e.name e
  let prims0 := Goals.primsOf ((rtPrims o.threads).foldl (fun m (n, p) => m.insert n p) {})
  phase o "leanSide start"
  let env ← getEnv
  let inp := { inp with cx := Import.ImportCx.ofEnv { inp.cx.cfg with sum := false } env }
  let (aux, exts, prims, _, tables) ← leanSide lib aux0 es (es.toList.map (·.1)) prims0 oracleRaw inp {}
  let hid := exts.toList.filter fun (n, _) => hide.hidden n && (env.getModuleIdxFor? (hide.unname n)).isSome
  let own : Std.HashMap Name ExtFn := hid.foldl (fun m (n, e) => m.insert (hide.unname n) { e with name := hide.unname n }) {}
  let (hidAux, _, hidPrims, _, _) ← if hid.isEmpty then pure ({}, {}, {}, {}, tables)
    else leanSide lib {} own (hid.map (hide.unname ·.1)) prims0 oracleRaw inp tables
  let stock ← if o.typed then do
      phase o "stock Lean"
      let cfg := { inp.cx.cfg with rtHpl := false, rt := false, rtAlloc := false, bignum := "" }
      let stockIn := Import.ImportIn.ofEnv cfg env {}
      let (decls, exts, prims, why, tables) ← leanSide lib {} {} (roots.toList.map (·.name)) prims0 oracleRaw stockIn {} (closures := true)
      pure (some { decls, exts, prims, why, adts := tables.layout.adts : Stock })
    else pure none
  return { aux := aux.filter fun n _ => !aux0.contains n, exts, prims, hid := (hid.map (·.1)).toArray.qsort Name.lt, hidAux, hidPrims, stock }

def judging (lib : LibTable) (o : Opts) (snaps : Snapshots) (r : References) : CoreM Judging := do
  let { p0, stages, facts, inputs, hide, .. } := snaps
  let cse? := stages.find? (·.role == .cse)
  if inputs.bake && cse?.isNone then throwError "oracle: --bake judges the library at the cse stage and no stage has that role"
  let judge? : Option Ctx := if inputs.bake then cse?.map fun s => Goals.judgeCx lib inputs facts p0.decls s.prog else none
  let mut aux : Std.HashMap Name Decl := r.aux.fold (fun m n d => m.insert n d) (Fresh.renAll hide.name p0).declMap
  let exts := r.exts
  if let some j := judge? then for (n, d) in j.aux.toList do aux := aux.insert n d
  let mut prims := r.prims
  for n in r.hid do
    if let some p := r.hidPrims[hide.unname n]? then prims := prims.insert n p
    if let some d := r.hidAux[hide.unname n]? then aux := aux.insert n { d with name := n }
  for (m, d) in r.hidAux.toList do
    unless aux.contains m do aux := aux.insert m d
  let adts : Std.HashMap Ty.Key AdtInfo := stages.foldl (fun m s => s.prog.adts.foldl (fun m a => m.insert a.name a) m) {}
  let shaped := Ty.leanShaped adts
  let auxKeys := keyCache aux
  prims := Goals.primsOf prims
  let ctxOf (s : Stage) : Ctx :=
    { decls := if s.phase.facts then declMap (s.prog.decls.map objShapes) else s.prog.declMap, aux, auxKeys, exts,
      intWord := s.phase.intWord, plantInt := o.plant == some "int", facts := s.phase.facts, plantSum := o.plant == some "sum",
      casts := if o.castCheck then some (Place.castCheck s.prog) else none,
      adts, shaped, prims, raw := oracleRaw, counted := s.counted, cacheOnce := s.counted }
  let ini := match stages[0]? with | some s => initialise (ctxOf s) o.steps | none => { decls := {} }
  let typedFrom := (stages.findIdx? (·.role == .unbox)).getD stages.size
  let mut ctxs := stages.mapIdx fun i s =>
    let cx := { ctxOf s with heap0 := ini.heap0, consts0 := ini.consts0 }
    let ends := if i < typedFrom then none else some (EndTab.of cx.shaped s.prog)
    { name := s.name, cx, hide, ends : Evaluation }
  if let some stock := r.stock then
    let cx := initialise { decls := stock.decls, aux := stock.decls, exts := stock.exts, prims := stock.prims,
                            raw := oracleRaw, adts := stock.adts, whyNot := stock.why } o.steps
    ctxs := #[{ name := "lean", cx }] ++ ctxs
  phase o s!"initialise done heap0={ini.heap0.size}"
  let agree := match judge?, cse? with
    | some j, some s => libAgreement facts j (initialise (ctxOf s))
    | _, _ => #[]
  phase o s!"libagree done bad={agree.size}"
  return { ctxs, heap0 := ini.heap0.size, agree }

def staticFindings (file : String) (o : Opts) (stages : Array Stage) : V Unit := do
  let mut before : Option Program := none
  let mut known : Std.HashSet String := {}
  let mut knownF : Std.HashSet String := {}
  for s in stages do
    phase o s!"check {s.name}"
    let typed := s.phase.intWord
    let found := Check.program before s.prog typed
    let found := found ++ Layout.program (if typed then s.prog else Layout.beforeUnbox s.prog)
    let found := if typed then found else found ++ Check.hints s.prog
    let found := if s.role == .argproj || s.role == .closure then found ++ Check.callHints s.prog else found
    for (f, m) in freshFindings known found do
      flag (record o.json "bug" (← Driver.position file f) f.toString [("pass", s.name), ("reason", "ir check: " ++ m)])
    known := findingKeys found
    let foundF := Check.facts 64 s.prog
    for (f, m) in freshFindings knownF foundF do
      modify fun t => { t with facts := t.facts + 1 }
      emit (record o.json "fact" (← Driver.position file f) f.toString [("pass", s.name), ("reason", m)])
    knownF := findingKeys foundF
    before := some s.prog

structure Notes where
  frag : Nat := 0
  inFrag : Nat := 0
  reuse : Nat := 0
  lin : Nat := 0
  lbFns : Nat := 0
  lbRefused : Nat := 0

def ownershipNotes (file : String) (o : Opts) (stages : Array Stage) : CoreM Notes := do
  phase o "ownfrag"
  let mut n : Notes := {}
  if let some s := stages.toList.reverse.find? (·.counted) then
    let frag := OwnFrag.program s.prog
    for (f, m) in frag do
      IO.println (record o.json "frag" (← Driver.position file f) f.toString [("pass", s.name), ("reason", m)])
    let lin := RcCheck.linNotes s.prog
    for (f, m) in lin do
      IO.println (record o.json "lin" (← Driver.position file f) f.toString [("pass", s.name), ("reason", m)])
    n := { n with frag := frag.size, inFrag := s.prog.decls.length - frag.size,
                  reuse := (s.prog.decls.filter (RcCheck.hasReuse ·.body)).length, lin := lin.size }
  return n

def lbNotes (file : String) (o : Opts) (stages : Array Stage) (n : Notes) : CoreM Notes := do
  phase o "lbcheck"
  let mut lbFns := 0
  let mut lbBad : Std.HashSet String := {}
  for s in stages do
    lbFns := max lbFns (LbCheck.users s.prog)
    let found := LbCheck.program s.prog
    for (f, m) in freshFindings lbBad found (dedup := true) do
      IO.println (record o.json "lb" (← Driver.position file f) f.toString [("pass", s.name), ("reason", m)])
    lbBad := lbBad.union (findingKeys found)
  let refused := (dedup (lbBad.toList.map fun k => (k.splitOn "\x00").head!)).length
  return { n with lbFns, lbRefused := refused }

def caseArgs (o : Opts) (names : List Name) (opqs : Std.HashSet (Name × Nat)) (d : Decl) (tys : List (Lean.Expr × Option Lean.Expr)) : G (List (List OV)) := do
  if d.mapLoop && tys.any (·.1 == mkApp (.const ``Array []) (.const ``Nat [])) then
    throwError "oracle-nogen: Array NonScalar of Array.mapMUnsafe.map: element type known only to its callers"
  let cs : Array (Array Lean.Expr) ←
    if tys.any (·.1.isConstOf ``lcAny) then callerTypes names d.name else pure #[]
  let F ← GenFacts.collect {} (tys ++ cs.toList.flatMap fun ts => ts.toList.map (·, none))
  let kept : List Nat ← do
    let some md ← getMonoDecl? d.name | pure []
    pure ((List.range md.params.size).filter fun i => (md.params[i]!).type != Lean.Expr.const ``lcVoid [])
  for ((t, _), j) in tys.zipIdx do
    if t.isConstOf ``lcAny && (cs[j]?.getD #[]).isEmpty && !opqs.contains (d.name, kept.getD j j) then
      throwError "oracle-nogen: parameter of unknown type (lcAny): its type is known only to its callers"
  (List.range o.cases).mapM fun k => tys.zipIdx.mapM fun (p : (Lean.Expr × Option Lean.Expr) × Nat) => do
    let ((t, b), j) := p
    if t.isConstOf ``lcAny then
      match cs[j]? with
      | some ts => if ts.isEmpty then pure (OV.box 0) else runGR (genObjF F ts[k % ts.size]! 0 none)
      | none => pure (OV.box 0)
    else runGR (genF F t 0 b)

def rootInputs (o : Opts) (entry? : Option Name) (names : List Name) (opqs : Std.HashSet (Name × Nat)) (d : Decl) :
    CoreM (Option (Except String (List (List OV)))) := do
  if entry? == some d.name then
    return some (.ok [if d.params.isEmpty then [] else [o.mainArgs.get!.foldr (fun a t => OV.ctor 1 [.str a, t] []) (OV.box 0)]])
  let some tys ← monoParams d.name | return if o.typed then some (.error "stock Lean signature unavailable") else none
  unless tys.length == d.params.length do
    return if o.typed then some (.error "inconsistent stock Lean signature") else none
  let r ← (try
      pure (Except.ok (← caseArgs o names opqs d tys))
    catch e => pure (Except.error (← e.toMessageData.toString))).run' (G.seedAt o.seed d.name.toString)
  return some r

def caseInputs (o : Opts) (snaps : Snapshots) (r : References) : CoreM CaseInputs := do
  let { p0, stages, hide, roots, .. } := snaps
  let callers ← if roots.isEmpty then pure [] else if o.typed then do
      pure ((← getLocalImpureDecls).qsort Name.quickLt).toList
    else pure (p0.decls.map (·.name))
  let opqs ← opaqueParams callers
  let cases ← roots.mapM fun d => do
    if let some stock := r.stock then
      let some source := stock.decls[d.name]? | do
        let why := stock.why.getD d.name "no stock Lean body"
        return (d.name, some (.error s!"stock Lean: {why}"))
      return (d.name, ← rootInputs o p0.entry? callers opqs source)
    return (d.name, ← rootInputs o p0.entry? callers opqs d)
  let paps (t : Std.HashSet Name) (d : Decl) : Std.HashSet Name :=
    d.body.fold (fun t c => match c with | .let _ _ _ (.pap g _ _ _) _ => t.insert g | _ => t) (t.insert d.name)
  let mut names : Std.HashSet Name := {}
  for d in (Fresh.renAll hide.name p0).decls ++ p0.decls do names := paps names d
  for s in stages do
    for d in s.prog.decls do names := paps names d
    for e in s.prog.exts do names := names.insert e.name
  for (_, d) in r.aux.toList ++ r.hidAux.toList do names := paps names d
  for (n, _) in r.aux.toList ++ r.hidAux.toList do names := names.insert n
  for (n, _) in r.exts.toList do names := names.insert n
  for (n, _) in r.prims.toList ++ r.hidPrims.toList do names := names.insert n
  for n in r.hid do names := names.insert n
  if let some stock := r.stock then
    for (_, d) in stock.decls.toList do names := paps names d
    for (n, _) in stock.exts.toList do names := names.insert n
    for (n, _) in stock.prims.toList do names := names.insert n
  let mut clo : Std.HashMap Name (Option (List (Lean.Expr × Option Lean.Expr))) := {}
  for n0 in names.toList do
    let mut n := n0
    repeat
      unless clo.contains n do clo := clo.insert n (← monoParams n)
      match n with
      | .str p s => if s.startsWith "_hpl" then n := p else break
      | _ => break
  let gen ← GenFacts.collect {} (clo.toList.flatMap fun (_, ps) => ps.getD [])
  return { roots := roots.map (·.name), cases, gen, clo }

private def noteRefusal (o : Opts) (site fn stage reason : String) : V Unit := do
  let k := fn ++ reason
  unless (← get).seenRef.contains k do
    modify fun t => { t with seenRef := t.seenRef.insert k, refused := t.refused + 1 }
    emit (record o.json "refused" site fn [("stage", stage), ("reason", reason)])

def runCase (gd : CaseInputs) (entry? : Option Name) (o : Opts) (ctxs : Array Evaluation) (d : Decl) (site : String)
    (args : List OV) (ci : Nat) : V Unit := do
  let fn := d.name.toString
  modify fun t => { t with cases := t.cases + 1 }
  let input := Thunk.mk fun _ => " ".intercalate (args.map OV.render)
  if o.trace then IO.eprintln s!"oracle-trace\t{fn}\tcase={ci}\t{input.get}"
  let mut prev : Option (String × Run) := none
  let mut prevCx : Option Ctx := none
  let mut caseBad := false
  for s in ctxs do
    let cx := s.cx
    let name := s.hide.name d.name
    unless cx.decls.contains name do continue
    let r := Interp.run cx name args (match prev with | some (_, pr) => max o.steps (10 * pr.steps) | none => o.steps)
      (ends := (s.ends.map (·.ends name)).getD {})
    let kv (k : String) := [("pass", s.name), ("case", toString ci), ("input", input.get)] ++
      (match prev with | some (pn, pr) => [("before_stage", pn), ("before", runSummary pr)] | none => []) ++ [(k, runSummary r)]
    if entry? == some d.name then
      emit (record o.json "main" site fn [("stage", s.name), ("out", r.out), ("result", runSummary r)])
    match r.result with
    | .error .fuel =>
      modify fun t => { t with fuel := t.fuel + 1 }
      if prev.isNone then break
      unless caseBad do
        flag (record o.json "bug" site fn (kv "after" ++ [("reason", s!"fuel exhausted in {fn} at stage {s.name}")]))
      caseBad := true
      prev := none
    | .error (.refused w) => noteRefusal o site fn s.name w
    | .error (.bug _) =>
      if prev.isNone && !caseBad then
        modify fun t => { t with unattr := t.unattr + 1 }
        unless (← get).seenRef.contains (fn ++ "\x00unattributed") do
          modify fun t => { t with seenRef := t.seenRef.insert (fn ++ "\x00unattributed") }
          emit (record o.json "unattributed" site fn (kv "after"))
      else if !caseBad then
        flag (record o.json "bug" site fn (kv "after"))
      caseBad := true
      prev := none
    | .ok _ =>
      modify fun t =>
        { t with strided := if cx.counted then (t.strided.1, r.strided.foldl (·.insert ·) t.strided.2) else (r.strided.foldl (·.insert ·) t.strided.1, t.strided.2)
                 sums := if cx.counted then (t.sums.1, r.sums.foldl (·.insert ·) t.sums.2) else (r.sums.foldl (·.insert ·) t.sums.1, t.sums.2) }
      if let some (pn, pr) := prev then
        let pcx := prevCx.getD cx
        let check := sameRun gd pcx cx o.steps (min o.cases 4) 2 pr r
        match ← (runGR check).run' (G.seedAt o.seed s!"{fn}#{ci}") with
        | .refused w => noteRefusal o site fn pn w
        | result =>
          modify fun t => { t with compared := t.compared + 1 }
          if result matches .different then flag (record o.json "mismatch" site fn (kv "after"))
      if r.leaked > 0 && !caseBad then
        caseBad := true
        flag (record o.json "leak" site fn (kv "after" ++ [("live_objects", toString r.leaked)]))
      prev := some (s.name, r)
      prevCx := some cx

def runRoots (file : String) (o : Opts) (p0 : Program) (ctxs : Array Evaluation) (roots : Array Decl)
    (ci : CaseInputs) : V Unit := do
  let cases : Std.HashMap Name (Option (Except String (List (List OV)))) := ci.cases.foldl (fun m (n, c) => m.insert n c) {}
  for d in roots do
    let site ← Driver.position file d.name
    let some r := cases[d.name]?.join | continue
    match r with
    | .error why =>
      modify fun t => { t with refused := t.refused + 1 }
      emit (record o.json "refused" site d.name.toString [("reason", (why.dropPrefix "oracle-nogen: ").toString)])
    | .ok inputs =>
      for (args, k) in inputs.zipIdx do runCase ci p0.entry? o ctxs d site args k

structure RcRun where
  out : IO.Ref (Array (String × Array (Name × String)))
  task : Task (Except IO.Error Unit)

def startRc (stages : Array Stage) : IO RcRun := do
  let out ← IO.mkRef (#[] : Array (String × Array (Name × String)))
  return { out, task := ← IO.asTask (prio := .dedicated) (rcStages stages out) }

def rcFindings (file : String) (o : Opts) (rc : RcRun) : V Unit := do
  phase o "rc wait"
  if let .error e ← IO.wait rc.task then throwError "rc check: {e}"
  let mut known : Std.HashSet String := {}
  let seen ← rc.out.get
  for (sn, found) in seen do
    for (f, m) in freshFindings known found do
      flag (record o.json "bug" (← Driver.position file f) f.toString [("pass", sn), ("reason", "rc check: " ++ m)])
    known := findingKeys found

def summarise (file : String) (o : Opts) (stages : Array Stage) (roots : Array Decl)
    (inputs : Driver.Pre) (j : Judging) (notes : Notes) (t0 t1 t2 : Nat) (t : Tally) : IO UInt32 := do
  for l in t.lines do IO.println l
  let ops (h : Std.HashSet String) := ",".intercalate (h.toList.mergeSort (· < ·))
  unless t.strided.1.isEmpty && t.strided.2.isEmpty do
    IO.println (record o.json "strided" file "" [("uncounted", ops t.strided.1), ("counted", ops t.strided.2)])
  unless t.sums.1.isEmpty && t.sums.2.isEmpty do
    IO.println (record o.json "sum" file "" [("uncounted", ops t.sums.1), ("counted", ops t.sums.2)])
  let perMin := if t2 - t1 == 0 then t.cases * 60000 else t.cases * 60000 / (t2 - t1)
  (← IO.getStdout).flush
  IO.eprintln (record o.json "times" file "" [("setup_ms", toString (t1 - t0)), ("run_ms", toString (t2 - t1)), ("cases_per_min", toString perMin)])
  IO.println (record o.json "summary" file "" [("stages", ",".intercalate (stages.toList.map (·.name))),
    ("functions", toString roots.size), ("cases", toString t.cases), ("compared", toString t.compared),
    ("failures", toString t.bad), ("unattributed", toString t.unattr), ("refused", toString t.refused), ("out_of_fuel", toString t.fuel),
    ("facts", toString t.facts), ("baked", toString inputs.bake), ("libagree_bad", toString j.agree.size),
    ("heap0_cells", toString j.heap0), ("lb_fns", toString notes.lbFns), ("lb_refused", toString notes.lbRefused),
    ("reuse_fns", toString notes.reuse), ("outside_lin", toString notes.lin), ("outside_frag", toString notes.frag), ("inside_frag", toString notes.inFrag)])
  return if t.bad > 0 then 1 else 0

def verdict (lib : LibTable) (file : String) (o : Opts) (t0 : Nat) (snaps : Snapshots)
    (r : References) (ci : CaseInputs) : CoreM UInt32 := do
  let { p0, stages, inputs, roots, .. } := snaps
  let j ← judging lib o snaps r
  let t1 ← IO.monoMsNow
  let ((notes, t2), t) ← (do
    for (n, w) in j.agree do
      flag (record o.json "bug" (← Driver.position file n) n.toString [("pass", "extract"), ("reason", "libagree: " ++ w)])
    staticFindings file o stages
    let rc ← startRc stages
    let notes ← ownershipNotes file o stages
    let notes ← lbNotes file o stages notes
    phase o "cases"
    runRoots file o p0 j.ctxs roots ci
    let t2 ← IO.monoMsNow
    rcFindings file o rc
    return (notes, t2) : V _).run {}
  summarise file o stages roots inputs j notes t0 t1 t2 t


end Hpl.Oracle
