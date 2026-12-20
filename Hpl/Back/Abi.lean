module

public import Hpl.Front.AbiLayout
public import Hpl.Front.Import.Ty
public import Hpl.Front.Import.Monad
public import Lean.CoreM
import Gear.CText
public import Hpl.Base.Io
import Hpl.Front.Import.Code
import Hpl.Front.Import.Clone
import Hpl.Front.LeanWf
import Hpl.Front.Fresh
import Hpl.Pass.Soa
import Hpl.Pass.Unbox.Facts
import Gear.Dedup
open Gear

public section

namespace Hpl.Abi
open Lean

private def obj (kvs : List (String × Json)) : String :=
  "{" ++ ",".intercalate (kvs.map fun (k, v) => s!"{(Json.str k).compress}:{v.compress}") ++ "}"

inductive ShapeData where
  | const (n : String)
  | app (xs : List ShapeData)
  | pi (d b : ShapeData)
  deriving Inhabited, BEq

def ShapeData.json : ShapeData → Json
  | .const n => n
  | .app xs => Json.arr (xs.map ShapeData.json).toArray
  | .pi d b => Json.mkObj [("pi", Json.arr #[d.json, b.json])]

def shapeOf : Lean.Expr → Option ShapeData
  | .const n _ => some (.const (n.toString (escape := false)))
  | .app f a => do some (.app ((← spine f) ++ [← shapeOf a]))
  | .forallE _ d b _ => if b.hasLooseBVars then none else do some (.pi (← shapeOf d) (← shapeOf b))
  | .mdata _ e => shapeOf e
  | _ => none
termination_by e => (sizeOf e, 0)
where
  spine : Lean.Expr → Option (List ShapeData)
    | .app f a => do return (← spine f) ++ [← shapeOf a]
    | e => do return [← shapeOf e]
  termination_by e => (sizeOf e, 1)

private def parseName (s : String) : Name := (s.splitOn ".").foldl (fun n c => if c.isNat then .num n c.toNat! else .str n c) .anonymous

private def shapeOfJson : Json → Option Lean.Expr
  | .str s => some (mkConst (parseName s))
  | .arr xs => do
    let es ← xs.attach.mapM fun ⟨x, _⟩ => shapeOfJson x
    if es.isEmpty then none else some (mkAppN es[0]! (es.extract 1))
  | .obj kvs => do
    let some ⟨.arr ps, _⟩ := (kvs.get? "pi").attach | none
    let [⟨d, _⟩, ⟨b, _⟩] := ps.attach.toList | none
    some (.forallE `a (← shapeOfJson d) (← shapeOfJson b) .default)
  | _ => none

def header (mod : Name) (hpl opts : String) (runtime : Runtime) : String :=
  obj [("hpli", 1), ("module", mod.toString), ("hpl", hpl), ("opts", opts), ("runtime", toJson runtime)]

private def fnId (f : Name) (kind mono : String) : List (String × Json) :=
  [("fn", f.toString), ("kind", kind), ("mono", mono)]

private def signatureFields (ps : List (String × Bool × Mode)) (ret : String) (mode : Mode) : List (String × Json) :=
  [("params", Json.arr (ps.toArray.map fun (ty, borrow, mode) =>
     Json.mkObj [("ty", ty), ("borrow", borrow), ("mode", mode.show)])),
   ("ret", Json.mkObj [("ty", ret), ("mode", mode.show)])]

private def workerSymbol (sym : String) (fields : List (String × Json)) : String :=
  s!"hpl_{sym}__{(CText.hex16 (hash (obj fields))).take 8}"

def Worker.expectedSymbol (w : Worker) (name : Name) (sym : String) : String :=
  let ps := (w.params.zip w.modes).map fun ((ty, borrow), mode) => (ty, borrow, mode)
  workerSymbol sym (fnId name "worker" w.mono ++ signatureFields ps w.ret w.rmode)

def Worker.entry (w : Worker) (e : ExtFn) (args : List Ty) (result : Ty) : ExtFn :=
  let params := ((e.params.zip w.params).zip w.modes).map fun ((p, _, borrow), mode) =>
    { p with borrow, mode }
  { e with kind := .hpl w.sym args result, params, rmode := w.rmode }

private def describe (p : Program) (lines : Array String) (t : Ty) : String × Array String :=
  if spelledInline t then (t.show, lines) else
  let description := layout p [] Ty.planar t
  let ref := layoutRef description
  (ref, lines.push (obj [("type", ref), ("mono", t.show), ("layout", description)]))

structure Interface where
  private mk ::
  prog : Program
  records : List (Decl × String × Name)

def Interface.of (p : Program) (visible : Name → Bool) (copies : Bool) : Except String Interface := do
  let p ← p.checked
  let workers := workerOrigins p.decls
  let records := p.decls.filterMap fun d => (record? workers visible copies d).map (d, ·)
  return ⟨p, records⟩

def Interface.bases (i : Interface) : NameSet :=
  i.records.foldl (fun s (_, _, f) => s.insert f) {}

def Interface.render (i : Interface) (symbol mono : Name → Except String String)
    (shapes : Name → Made → Option (Array Json)) (preferSource : Name → Bool) :
    Except String (Array String × List (Name × String)) := do
  let p := i.prog
  let adts : Std.HashMap Ty.Key AdtInfo := p.adtMap
  let shaped : Thunk (Std.HashSet Ty.Key) := Ty.leanShaped adts
  let mut lines : Array String := #[]
  let mut exports := []
  for (d, kind, f) in i.records do
    let lsym ← symbol (if kind == "refined" || kind == "copy" then d.name else f)
    let sig ← mono f
    if sig.isEmpty then throw s!"leaner: empty interface signature of `{f}`"
    let id := fnId f kind sig
    let evidence := if kind == "same" || kind == "worker" then [("preferSource", Json.bool (preferSource f))] else []
    if kind == "same" then
      lines := lines.push (obj (id ++ [("sym", (lsym : Json)), ("ret", Json.mkObj [("mode", d.xrmode.show)])] ++ evidence))
      continue
    let mut ps := #[]
    for q in d.formals do
      let (ref, next) := describe p lines q.tl.lay
      lines := next
      let mode := q.mode.map (fun m => if q.assumed then m else { borrow := m.borrow })
      ps := ps.push (ref, q.borrowed, mode.getD {})
    let (result, next) := describe p lines d.ret.lay
    lines := next
    let sig := signatureFields ps.toList result d.xrmode ++
      (match (if kind == "refined" then shapes f .refined else none) with
        | some js => [("shapes", Json.arr js)]
        | none => [])
    let sym := workerSymbol lsym (id ++ sig)
    lines := lines.push (obj (id ++ [("sym", (sym : Json))] ++ sig ++ evidence))
    exports := (d.name, sym) :: exports
    if kind == "worker" then
      if let some js := shapes f .hpl then
        lines := lines.push (obj [("fn", f.toString), ("kind", "refined"), ("sym", sym), ("alias", true), ("shapes", Json.arr js)])
      if let some w := p.decl? f then
        if Unbox.deepConversion adts w.body shaped.get then
          lines := lines.push (obj [("wrapper", f.toString), ("cost", "O(n)")])
  let globals := (p.decls.filter (·.global.isSome)).toArray.map (·.name.toString)
  unless globals.isEmpty do lines := lines.push (obj [("globals", Json.arr ((globals.qsort (· < ·)).map Json.str))])
  return ((dedup (lines.qsort (· < ·)).toList).toArray, exports)


def interface (p : Program) (visible : Name → Bool) (symbol : Name → Except String String)
    (mono : Name → String) (shapes : Name → Made → Option (Array Json) := fun _ _ => none) (copies : Bool := false)
    (preferSource : Name → Bool := fun _ => true) :
    Except String (Array String × List (Name × String)) := do
  (← Interface.of p visible copies).render symbol (fun n => pure (mono n)) shapes preferSource

private def arrays (j : Json) (acc : Array ArrayLayout := #[]) : Array ArrayLayout :=
  match j with
  | .arr xs => xs.attach.foldl (fun acc ⟨x, _⟩ => arrays x acc) acc
  | .obj kvs =>
    let acc := kvs.toList.attach.foldl (fun acc ⟨(_, v), _⟩ => arrays v acc) acc
    match j.getObjVal? "arr" with
    | .ok e => if (e.getObjVal? "struct").isOk then
        acc.push {
          key := e.compress, planar := (j.getObjValAs? Bool "planar").toOption.getD false,
          stride := if (j.getObjVal? "stride").isOk then (e.getObjValAs? String "struct").toOption else none } else acc
    | _ => acc
  | _ => acc

def Index.selection (index : Index) (owner : Name → Option Name) : Selection := Id.run do
  let mut workers : Std.HashMap String (Array Worker) := {}
  let mut shapes := {}
  let mut copyKeys : Std.HashSet String := {}
  let mut same : Std.HashMap String Worker := {}
  for c in index.records do
    let f := c.fn.toName
    unless c.kind matches .copy do
      unless owner f == some c.worker.module do continue
    match c.kind with
    | .same => same := same.insert c.fn c.worker
    | .copy =>
      if copyKeys.contains c.fn || !workers.contains c.fn then
        workers := workers.alter c.fn fun ws => some ((ws.getD #[]).push c.worker)
        copyKeys := copyKeys.insert c.fn
    | .worker =>
      workers := workers.insert c.fn #[c.worker]
      copyKeys := copyKeys.erase c.fn
    | .refined none => continue
    | .refined (some sh) =>
      workers := workers.insert (refinedKey f) #[c.worker]
      copyKeys := copyKeys.erase (refinedKey f)
      shapes := shapes.insert f sh
  for (k, _) in same do
    if copyKeys.contains k then
      workers := workers.erase k
      copyKeys := copyKeys.erase k
  for k in copyKeys do
    workers := workers.modify k fun ws => ws.qsort fun a b => a.sym < b.sym
  return { index, workers, shapes, copyKeys, same }

private def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

private def shapes? (r : Json) : Option Shapes := do
  let shapes ← (← (r.getObjValAs? (Array Json) "shapes").toOption).mapM shapeOfJson
  return (shapes.pop, ← shapes.back?)

private def candidate? (m : Name) (file : System.FilePath) (r : Json) : Option Candidate := do
  let kind : RecordKind ← match str r "kind" with
    | "worker" => some RecordKind.worker
    | "copy" => some .copy
    | "same" => some .same
    | "refined" => some (.refined (shapes? r))
    | _ => none
  let ps := (r.getObjValAs? (Array Json) "params").toOption.getD #[] |>.toList
  let worker : Worker := {
    module := m, file, sym := str r "sym", mono := str r "mono", ret := str (r.getObjValD "ret") "ty",
    preferSource := !(kind matches .same | .worker) || r.getObjValD "preferSource" != Json.bool false,
    params := ps.map fun p => (str p "ty", (p.getObjValAs? Bool "borrow").toOption.getD false),
    modes := ps.map fun p => Mode.ofShow (str p "mode"), rmode := Mode.ofShow (str (r.getObjValD "ret") "mode") }
  return { fn := str r "fn", kind, worker }

private def Index.addFile (index : Index) (m : Name) (file : System.FilePath) (recs : List Json) : Except String Index := do
  let mut exports : Std.HashMap String Candidate := {}
  let mut aliases : Array (String × String × Shapes) := #[]
  let mut globals := index.globals
  let mut records := index.records
  let mut layouts := index.layouts
  for r in recs do
    if let .ok cs := r.getObjValAs? (Array String) "globals" then globals := cs.foldl (·.insert ·) globals
    if let .ok t := r.getObjValAs? String "type" then
      let layout := r.getObjValD "layout"
      let entry : TypeRecord := { module := m, layout, arrays := arrays layout }
      layouts := layouts.alter t fun ts => some ((ts.getD #[]).push entry)
    if let .ok alias := r.getObjVal? "alias" then
      let sym := str r "sym"
      unless alias == Json.bool true && str r "kind" == "refined" &&
          ["mono", "params", "ret"].all (fun k => !(r.getObjVal? k).isOk) do
        throw s!"invalid refined alias for {sym}"
      let some sh := shapes? r | throw s!"invalid shapes for {sym}"
      aliases := aliases.push (str r "fn", sym, sh)
    else if let some c := candidate? m file r then
      let sym := c.worker.sym
      if sym.isEmpty || c.fn.isEmpty then throw "missing function name or symbol"
      if exports.contains sym then throw s!"multiple signatures for {sym}"
      exports := exports.insert sym c
      records := records.push c
  for (fn, sym, sh) in aliases do
    let some w := exports[sym]?.filter (fun w => w.fn == fn && w.kind matches .worker)
      | throw s!"missing worker {sym} for {fn}"
    records := records.push { w with kind := .refined (some sh), worker := { w.worker with preferSource := true } }
  return { index with modules := index.modules.insert m, globals, records, layouts }

def readClosure (io : Hpl.Io.Ctx) (hpl : String) (dir? : Option System.FilePath) (opts : String) (skipForeign : Bool) : CoreM Index := do
  let mut index : Index := {}
  for m in (← getEnv).header.moduleNames.qsort (·.toString < ·.toString) do
    let mut file? : Option System.FilePath := none
    if let some d := dir? then if ← (io.pathExists (modToFilePath d m "hpli")) then file? := some (modToFilePath d m "hpli")
    if file?.isNone then
      if let some o ← io.findOLean? m then
        if ← (io.pathExists (o.withExtension "hpli")) then file? := some (o.withExtension "hpli")
    let some file := file? | continue
    let fix := s!"rebuild `{m}` with this hpl (hpl -o on its source writes the .hpli beside the C; then compile that C), or remove {file} to call `{m}` through Lean's ABI"
    let recs ← ((← io.readFile file).splitOn "\n").filter (· != "") |>.mapM fun l => match Json.parse l with
      | .ok j => pure j
      | .error e => throwError "leaner: error[abi.format] {file}: not an interface ({e}); {fix}"
    let h := recs.headD Json.null
    unless (h.getObjValAs? Nat "hpli").toOption == some 1 && str h "module" == m.toString do
      throwError "leaner: error[abi.format] {file}: not the interface of `{m}`; {fix}"
    unless str h "hpl" == hpl do
      throwError "leaner: error[abi.hpl] {file}: the interface of `{m}` was written by another hpl binary ({str h "hpl"}, this one is {hpl}); {fix}"
    if let .ok j := h.getObjVal? "runtime" then
      let .ok rt := fromJson? (α := Runtime) j
        | throwError "leaner: error[abi.format] {file}: invalid runtime requirements for `{m}`; {fix}"
      index := { index with runtimes := index.runtimes.insert m rt }
    if str h "opts" != opts then
      index := { index with foreignLayouts := index.foreignLayouts.insert m
                            notes := index.notes.push s!"abi.opts\t{m}\t{str h "opts"}\t{opts}" }
      if skipForeign then continue
    match index.addFile m file (recs.drop 1) with
    | .ok next => index := next
    | .error e => throwError "leaner: error[abi.format] {file}: invalid interface of `{m}` ({e}); {fix}"
  return index

private structure Mismatch where
  ext : Name
  callee : Name
  param : String
  actual : String
  expected : String

private def mismatchCallers (decls : List Decl) (misses : Array Mismatch) : Std.HashMap Name (Array Name) := Id.run do
  if misses.isEmpty then return {}
  let mut callers : Std.HashMap Name (Array Name) := misses.foldl (fun m r => m.insert r.ext #[]) {}
  for d in decls do
    for f in Std.HashSet.ofList (Import.prims d.body) do
      callers := callers.modify f (·.push d.name)
  return callers

private def mismatchLines (decls : List Decl) (misses : Array Mismatch) : Array String := Id.run do
  let callers := mismatchCallers decls misses
  let mut log := #[]
  for r in misses do
    for caller in callers.getD r.ext #[] do
      log := log.push s!"abi.mismatch\t{caller}\t{r.callee}\t{r.param}\t{r.actual}\t{r.expected}"
  return log.qsort (· < ·)

structure Linked where
  program : Program
  abi : Array String
  mismatches : Array String := #[]
  layout : Import.Layout.State
  facts : Import.Layout.Facts
  providers : Std.HashMap String (Name × Name) := {}

def link (cx : Import.ImportCx) (sel : Selection) (rb : Std.HashMap Name Name) (log : Array String) (lay0 : Import.Layout.State) (fac0 : Import.Layout.Facts) (p : Program) (convert : Bool) :
    CoreM Linked := do
  let p ← match p.checked with
    | .ok p => pure p
    | .error why => throwError "leaner: {why}"
  let ws := sel.workers
  let pl := sel.planar
  if lay0.memo.isNone || ws.isEmpty then return { program := p, abi := log, layout := lay0, facts := fac0 }
  let mut lay := lay0
  let mut fac := fac0
  let mut exts := #[]
  let mut misses : Array Mismatch := #[]
  let mut linked : Array String := #[]
  let mut providers := {}
  let mut conv : Std.HashMap String Ty := {}
  let copyRecs := sel.copyKeys
  let (nat, rules) := (cx.cfg.native, cx.cfg.nameRules)
  for e in p.exts do
    exts := exts.push e
    let .lean sym := e.kind | continue
    if copyRecs.contains e.name.toString && Import.readByName nat rules e.name then continue
    let g := Import.unrefined rb e.name
    let shapes := if g == e.name || sel.refinedSharesWorker g then none else sel.shapes[g]?
    let cands : List (Name × Array Worker × Option (Array Lean.Expr × Lean.Expr)) :=
      ([(if g == e.name then e.name else Made.refined.name g, if g == e.name then e.name.toString else refinedKey g, shapes)] ++ if g == e.name then [] else [(g, g.toString, none)]).filterMap
        fun ((n, k, sh) : Name × String × Option (Array Lean.Expr × Lean.Expr)) => ws[k]?.map (n, ·, sh)
    if cands.isEmpty then continue
    let mut miss := false
    for (n, offers, sh) in cands do
      let (picked, lay', fac') ← sigPick cx.layout lay fac g e offers (Soa.adopted p (adopt pl)) sh
      lay := lay'
      fac := fac'
      let some (w, (q, qpl), lps, utys, pick) := picked | miss := true; break
      let leans := e.params.map (·.ty) ++ [e.ret]
      let refs := w.params.map (·.1) ++ [w.ret]
      if pick.all (·.isSome) && (convert || (converted utys pick).isEmpty) then
        if !copyRecs.contains g.toString && (n == g || sel.refinedSharesWorker g) then
          unless w.sym == w.expectedSymbol g sym do
            throwError "leaner: error[abi.stale] {w.file}: inconsistent worker symbol for `{g}` in `{w.module}`; rebuild `{w.module}` with this hpl"
        let ts := pick.filterMap id
        providers := providers.insert w.sym (g, w.module)
        exts := exts.pop.push (w.entry e ts.dropLast (ts.getLastD .obj))
        match converted utys pick with
        | t :: _ => conv := conv.insert e.name.toString t
        | [] => linked := linked.push e.name.toString
        break
      else
        let spell (t : Ty) := if spelledInline t then t.show else (layout q [] qpl t).compress
        for ((((u, l), r), pn), ok) in (((utys.zip leans).zip refs).zip (lps ++ ["result"])).zip pick do
          if ok.isNone then
            misses := misses.push ⟨e.name, n, pn, spell (u.getD l), ((sel.index.type? w r).map (·.layout.compress)).getD r⟩
    if miss then misses := misses.push ⟨e.name, e.name, "-", "-", "no mono-phase LCNF of the callee in this environment"⟩
  let abi := (log.filter fun l => !linked.contains ((l.splitOn "\t").getD 2 "")).map fun l =>
    match l.splitOn "\t" with
    | [k, f, g, _, why] => match conv[g]? with
      | some t => s!"{k}\t{f}\t{g}\t{t.show}\t{why}; its worker keeps this type in Lean's layout (the module was built with other layout options or decides otherwise: an abi.opts note)"
      | none => l
    | _ => l
  return { program := (p.withExts exts.toList).withAdts (lay.adts.toList.map (·.2)),
           abi, mismatches := mismatchLines p.decls misses, layout := lay, facts := fac, providers }

end Hpl.Abi
