module

public import Lean.Compiler.IR.Basic
import Hpl.Front.PrimSym
public import Hpl.Base.Io
import Hpl.Base.Options
import Hpl.Base.Platform
import Hpl.Front.IrFold
import Hpl.Front.Par
import Lean.Compiler.IR.CompilerM
public import Hpl.Front.Import.Ty
public import Hpl.Front.Import.Monad
public import Hpl.Front.Import.RtStore
import Leaner.Annot.Ext
import Hpl.Front.Import.Clone
import Hpl.Front.Import.Code
import Hpl.Front.Import.RtEntry
import Hpl.Front.Import.Layout
import Hpl.Front.Import.Monad
import Hpl.Front.MapLoop
import Hpl.Front.IRKey
import Gear.Cache
import Gear.Codec
import Hpl.Front.Import.LiveFact
public import Hpl.Front.IR.Decl
import Hpl.Front.Codec
import Hpl.Front.Import.Lty
import Lean.Compiler.LCNF.PhaseExt

open Leaner
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Import

def entryName : Name := `main

def entryOf (decls : Array Hpl.Decl) : Option Name := if decls.any (·.name == entryName) then some entryName else none

structure RtSource where
  env : Environment
  exports : Std.HashMap String Name
  facts : IO.Ref Layout.Facts

def RtSource.ofEnv (env : Environment) : BaseIO RtSource := do
  return { env, exports := exportImpls env, facts := ← IO.mkRef {} }

initialize rtSourceExt : EnvExtension (Option (Option RtSource)) ← registerEnvExtension (pure none)

def rtOLean? (io : Hpl.Io.Ctx) : IO (Option System.FilePath) := io.runtime.findOLean? `HplRt

def rtEnv (io : Hpl.Io.Ctx) : CoreM (Option RtSource) := do
  if let some e := rtSourceExt.getState (← getEnv) then return e
  let src? ← (← rtOLean? io).mapM fun found => do
    match ← (io.runtime.importModules #[{ module := `HplRt }]).toBaseIO with
    | .ok env => return ← RtSource.ofEnv env
    | .error ex => throwError "leaner: HplRt ({found}) is on the search path but does not import: {ex}"
  modifyEnv (rtSourceExt.setState · (some src?))
  return src?

def taskSyms : List String :=
  ["lean_task_spawn", "lean_task_spawn_core", "lean_task_pure", "lean_task_map", "lean_task_map_core", "lean_task_bind",
   "lean_task_bind_core", "lean_task_get_own", "lean_task_get", "lean_io_as_task", "lean_io_map_task", "lean_io_bind_task",
   "lean_io_wait", "lean_io_wait_any", "lean_io_wait_any_core", "lean_io_cancel", "lean_io_cancel_core", "lean_io_check_canceled",
   "lean_io_check_canceled_core", "lean_io_get_task_state", "lean_io_get_task_state_core", "lean_io_promise_new",
   "lean_io_promise_resolve", "lean_io_promise_result_opt"]


def irRefs (b : IR.FnBody) : Array Name :=
  FnBody.foldPost (fun acc c => match c with
    | .vdecl _ _ (.fap f _) _ | .vdecl _ _ (.pap f _) _ => acc.push f
    | _ => acc) #[] b

def externSym (env : Environment) (f : Name) : Option String :=
  match getExternAttrData? env f |>.bind (getExternEntryFor · `c) with
  | some (.standard _ s) => some s
  | _ => none

def leanIrNames (p : String → Bool) : CoreM Bool := do
  let env ← getEnv
  for n in ← Compiler.LCNF.getLocalImpureDecls do
    if let some (.fdecl (body := b) ..) := IR.findEnvDecl env n then
      if FnBody.anyExpr (fun e => match e with | .fap f _ | .pap f _ => (externSym env f).any p | _ => false) b then return true
  return false

structure Store where
  dir : System.FilePath
  key : ByteArray
  check : Bool

private def envVar? (io : Hpl.Io.Ctx) (v : String) : CoreM (Option String) := do
  return (← io.getEnv v).filter (· != "")

private def storeDir? (io : Hpl.Io.Ctx) (c : Hpl.Options.FrontCfg) : CoreM (Option System.FilePath) := do
  let given ← if c.store != "" then pure (some c.store) else envVar? io "LEANER_STORE"
  if let some d := given then return if d == "off" then none else some d
  if let some d ← envVar? io "XDG_CACHE_HOME" then return some (System.FilePath.mk d / "hpl" / "store" / "v1")
  return (← envVar? io "HOME").map fun d => System.FilePath.mk d / ".cache" / "hpl" / "store" / "v1"

def rtOptions? (o : Lean.Options) : Option ByteArray := do
  let mut xs : Array (Name × DataValue) := #[]
  for (n, v) in o do
    if n == `hpl.store || n == `hpl.storeCheck then continue
    guard (!(v matches .ofSyntax _))
    xs := xs.push (n, v)
  return Codec.encode (xs.qsort fun a b => Name.quickLt a.1 b.1)

def rtStore? (io : Hpl.Io.Ctx) (c : Hpl.Options.FrontCfg) (olean : System.FilePath) : CoreM (Option Store) := do
  let some dir ← storeDir? io c | return none
  let some hplHash := io.compilerHash? | return none
  let some root := olean.parent | return none
  let pkg ← (do
      let inPkg ← (root / "HplRt").walkDir
      let top := (← root.readDir).map (·.path) |>.filter fun p => p.fileName.any (·.startsWith "HplRt.")
      pure (inPkg ++ top) : IO (Array System.FilePath)).toBaseIO
  let some files := pkg.toOption | return none
  let hashes := (files.filter (·.extension == some "hash")).qsort (·.toString < ·.toString)
  if hashes.isEmpty then return none
  let some opts := rtOptions? c.toOptions | return none
  let mut dep := #[]
  for f in hashes do
    let some h ← (Hpl.Io.readCache? f : IO _) | return none
    dep := dep.push (f.toString, h.trimAscii.toString)
  let key := Codec.encode ("lifted.2", hplHash, Lean.githash, Lean.versionString, dep, opts)
  return some { dir, key, check := c.storeCheck }

def Store.keyOf (s : Store) (n : Name) : ByteArray := Cache.entry s.key (Codec.encode n)

private def ofRtIn (env : Environment) (g : Name) : Bool :=
  g.getRoot == `HplRt || (env.getModuleIdxFor? g).any fun i => (env.header.moduleNames[i.toNat]?.any (·.getRoot == `HplRt))

private def rtEntryOf (env : Environment) (n : Name) (d : Hpl.Decl) (es : Array ExtFn) (delta : RtStore.Delta) : CoreM RtStore.Entry := do
  let ns := es.foldl (fun s e => addNameAndPrefixes s e.name) (d.refNames (addNameAndPrefixes {} n))
  return { decl := d, exts := es, delta
           prims := (prims d.body).toArray.filter (ofRtIn env)
           paps := (papCalls d.body).toArray.filter (ofRtIn env)
           inline := Compiler.hasInlineAttribute env n
           cold := Compiler.hasNoInlineAttribute env n || Compiler.hasNoInlineAttribute env (Prim.specOrigin n)
           facts := ns.toList.toArray.filterMap fun m => if env.contains m then some (m, Driver.liveFact env m) else none }

private def monoOf (env : Environment) (n : Name) : CoreM (Compiler.LCNF.Decl .pure) := do
  let some md := Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt n | throwError "leaner: `{n}` has no mono-phase LCNF in HplRt"
  return md

def declKeys (s : Std.HashSet Ty.Lean) (d : Hpl.Decl) : Std.HashSet Ty.Lean :=
  d.foldBinders (fun s _ t => s.insert t.key) (s.insert d.ret.key)

def extKeys (s : Std.HashSet Ty.Lean) (e : ExtFn) : Std.HashSet Ty.Lean :=
  match e.keys with
  | some (ps, r) => ps.foldl (·.insert ·) (s.insert r)
  | none => s

def sortedKeys (s : Std.HashSet Ty.Lean) : List Ty.Lean :=
  s.toList.mergeSort fun a b => a.render ≤ b.render

@[noinline] def isolated {α : Type} (cfg : Hpl.Options.FrontCfg) (src : RtSource) (x : ImportIn → ImportTables → CoreM (α × ImportTables)) : CoreM α := do
  let env0 ← getEnv
  let env := runtimeAliases.toEnvExtension.setState src.env ([], {})
  setEnv (privateEnvExt.setState env none)
  try
    let (a, t) ← x { cx := ImportCx.ofEnv cfg src.env, exports := src.exports } { layout := { memo := some {} }, facts := ← src.facts.swap {} }
    src.facts.set t.facts
    return a
  finally
    setEnv env0

private def importAlone (cfg : Hpl.Options.FrontCfg) (src : RtSource) (n : Name) : CoreM (Option RtStore.Entry) := do
  let md ← monoOf src.env n
  isolated cfg src fun inp t => do
    let ((d, _, es), t) ← importDecl inp t md (name := n)
    let s := t.layout
    unless s.unboxedMiss.isEmpty do return (none, t)
    let ldata := t.lty.ldata.toArray
    let linst := t.lty.linst.toArray
    let (rows, facts) ← Layout.repAll inp.cx.layout t.facts (sortedKeys (linst.foldl (fun s (k, _) => s.insert k) (es.foldl extKeys (declKeys {} d))))
    let delta : RtStore.Delta := { drops := t.drops.toArray, adts := s.adts.toArray, exprs := s.exprs.toList.toArray, ldata, linst, rows := rows.toArray }
    return (some (← rtEntryOf src.env n d es delta), { t with facts })

private def importHere (src : RtSource) (inp : ImportIn) (t : ImportTables) (n : Name) : CoreM (RtStore.Entry × ImportTables) := do
  let md ← monoOf src.env n
  let env0 ← getEnv
  setEnv src.env
  try
    let inp := { inp with cx := ImportCx.ofEnv inp.cx.cfg src.env, exports := src.exports }
    let ((d, _, es), t) ← importDecl inp t md (name := n)
    let (rows, facts) ← Layout.repAll inp.cx.layout t.facts (sortedKeys (es.foldl extKeys (declKeys {} d)))
    return (← rtEntryOf src.env n d es { rows := rows.toArray }, { t with facts })
  finally
    setEnv env0

private def needEnv (io : Hpl.Io.Ctx) : CoreM RtSource := do
  let some env ← rtEnv io | throwError "leaner: internal: HplRt was found but its environment is not (Hpl/Front/Import/Rt.lean)"
  return env

private def fetch (io : Hpl.Io.Ctx) (cfg : Hpl.Options.FrontCfg) (store? : Option Store) (n : Name) : CoreM (Option RtStore.Entry) := do
  let slot := store?.map fun s =>
    let key := s.keyOf n
    (key, RtStore.file s.dir key, s.check)
  let mut replace := false
  if let some (key, file, check) := slot then
    if let some b ← (Hpl.Io.readBinCache? file : IO _) then
      if let some e := RtStore.readBlob key b then
        if check then
          let src ← needEnv io
          let fresh := (← importAlone cfg { src with facts := ← IO.mkRef {} } n).bind RtStore.canon
          unless fresh.map Codec.encode == some (Codec.encode e) do
            throwError "leaner: internal: -T store-check: the store's entry for `{n}` in {file} differs from this run's (Hpl/Front/Import/Rt.lean)"
        return some e
      replace := true
  let some e ← importAlone cfg (← needEnv io) n | return none
  let some c := RtStore.canon e | return some e
  if let some (key, file, _) := slot then
    try Hpl.Io.installBlob file (RtStore.blob key c) replace catch _ => pure ()
  return some c

private def differs [Codec.Codec β] (old : α → Option β) (xs : Array (α × β)) : Bool :=
  xs.any fun (k, v) => (old k).any fun w => Codec.encode w != Codec.encode v

private def clashes (t : ImportTables) (d : RtStore.Delta) : Bool :=
  let s := t.layout
  let ld := t.lty.ldata
  let li := t.lty.linst
  differs (s.adts[·]?) d.adts || differs s.exprs.find? d.exprs ||
    differs (ld[·]?) d.ldata || differs (li[·]?) d.linst

private def replay (t : ImportTables) (rt : RtStore.Tables) (e : RtStore.Entry) : CoreM (ImportTables × RtStore.Tables) := do
  let d := e.delta
  let s := t.layout
  let layout := { s with
    lay := s.lay.replay d.adts
    exprs := d.exprs.foldl (fun m (k, v) => if m.contains k then m else m.insert k v) s.exprs }
  let lty := { t.lty with
    ldata := d.ldata.foldl (fun m (k, v) => if m.contains k then m else m.insert k v) t.lty.ldata
    linst := d.linst.foldl (fun m (k, v) => if m.contains k then m else m.insert k v) t.lty.linst }
  let mut drops := t.drops
  for (k, dt) in d.drops do
    match drops[k]? with
    | some u => unless u == dt do throwError "leaner: internal: the runtime library's drop type of `{k.render}` differs from the program's (Hpl/Front/Import/Rt.lean)"
    | none => drops := drops.insert k dt
  let rows := d.rows.foldl (fun m (k, v) => if m.contains k then m else m.insert k v) rt.rows
  let facts := e.facts.foldl (fun m (k, f) => m.insert k f) rt.facts
  return ({ t with layout, lty, drops }, { rows, facts })

def rtImport (io : Hpl.Io.Ctx) (inp : ImportIn) (t : ImportTables) (rt : RtStore.Tables) (names : List Name) (exts : Std.HashMap Name ExtFn) (hot : Bool := false) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables × RtStore.Tables) := do
  if names.isEmpty then return (#[], exts, t, rt)
  let some olean ← rtOLean? io | return (#[], exts, t, rt)
  let alone := !(← getEnv).header.moduleNames.any (·.getRoot == `HplRt)
  let store? ← if alone then rtStore? io inp.cx.cfg olean else pure none
  let taken := inp.hpl
  let mut t := t
  let mut rt := rt
  let mut todo : List Name := names
  let mut done : NameSet := {}
  let mut rts : Array Hpl.Decl := #[]
  let mut exts := exts
  while true do
    let n :: rest := todo | break
    todo := rest
    if done.contains n then continue
    done := done.insert n
    let e? ← if alone then fetch io inp.cx.cfg store? n else pure none
    let (e, t') ← match e? with
      | some e =>
        if e.exts.any (fun x => (x.kind matches .static ..) && taken.contains x.name) || clashes t e.delta then importHere (← needEnv io) inp t n
        else pure (e, t)
      | none => importHere (← needEnv io) inp t n
    t := t'
    let (t', rt') ← replay t rt e
    t := t'
    rt := rt'
    exts ← match mergeExts n exts e.exts with
      | .ok m => pure m
      | .error e => e.throw
    rts := rts.push { e.decl with internal := true, cinline := e.inline || (hot && names.contains n), ccold := e.cold, entry := names.contains n }
    for g in e.prims do
      if exts[g]?.any (·.kind matches .lean _) then todo := g :: todo
    for g in e.paps do
      if !(exts[g]?.any (·.kind matches .standard ..)) then todo := g :: todo
  let mine : NameSet := rts.foldl (·.insert ·.name) {}
  let out := rts.map fun d => { d with body := mapPrims (fun g xs => if mine.contains g then some (.call g xs) else none) d.body }
  return (out, rts.foldl (fun m d => m.erase d.name) exts, t, rt)

structure RtNeeds where
  perms : Bool := false
  par : Bool := false
  tasks : Bool := false
  detach : Bool := false
  alloc : Bool := false
  span : Bool := false
  stdin : Bool := false

def RtNeeds.names (needs : RtNeeds) : List Name :=
  let groups := [(needs.perms, Rt.Group.perms), (needs.par || needs.tasks || needs.detach, Rt.Group.par),
    (needs.tasks, Rt.Group.task), (needs.detach, Rt.Group.parDetach), (needs.alloc, Rt.Group.alloc),
    (needs.span, Rt.Group.span), (needs.stdin, Rt.Group.stdin)]
  groups.flatMap fun (on, g) => if on then g.decls else []

private def rtMainGroups : List Rt.Group := [.copy, .release, .once, .ref, .console]

def rtMainNames : List Name := `HplRt.IO.uncaught :: rtMainGroups.flatMap (·.decls)

def bnNames (mode : String) : List Name × List Name :=
  if mode == "lean" || mode == "gmp" then
    (Rt.Group.bn.decls, if mode == "lean" then Prim.bignum.map (·.2.2.2) else [])
  else ([], [])

def rtLib (io : Hpl.Io.Ctx) (inp : ImportIn) (t : ImportTables) (rt : RtStore.Tables) (decls : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables × RtStore.Tables) := do
  let c := inp.cx.cfg
  unless c.rt || c.rtHpl do return (decls, exts, t, rt)
  let hplMode := c.rtHpl
  let opt := c.rt
  let symOf (g : Name) : Option Name := exts[g]?.bind fun e => match e.kind with
    | .standard c => Prim.redirect? (·.on hplMode opt) c
    | _ => none
  let used := decls.foldl (fun s d => (prims d.body ++ papCalls d.body).foldl (fun s g => if (symOf g).isSome then s.insert g else s) s) ({} : NameSet)
  let perms := c.rtPerms || decls.any fun d => (prims d.body).contains (Prim.redArg ``Array.extract)
  let par := decls.any fun d => (Par.kind? d).isSome
  let alloc := c.rtAlloc && (entryOf decls).isSome
  let span ← if alloc || !hplMode || (entryOf decls).isNone then pure false else do
    let pname := if c.platform.isEmpty then inp.cx.cfg.target.platforms.headD "linux" else c.platform
    match ← (Hpl.Platform.find? io pname : IO _) with
    | .ok p => pure (!p.provides.contains "pages" && p.provides.contains "arena")
    | .error _ => pure false
  let isTask (g : Name) : Bool := exts[g]?.any fun e => match e.kind with
    | .standard c => taskSyms.contains c
    | _ => false
  let tasks ← if c.rtTask then pure true else if !hplMode then pure false else
    if decls.any (fun d => (prims d.body).any isTask || (papCalls d.body).any isTask) then pure true
    else leanIrNames taskSyms.contains
  let stdin ← if !hplMode then pure false else leanIrNames Rt.Group.stdin.leanSyms.contains
  let needs : RtNeeds := { perms, par, tasks, detach := c.rtPar, alloc, span, stdin }
  let syms := used.toList.filterMap symOf
  let (out, exts, t, rt) ← rtImport io inp t rt (syms ++ needs.names) exts
  let (out, exts, t, rt) ← if hplMode && out.any (·.name == `HplRt.IO.hNew) then do
      let (more, exts, t, rt) ← rtImport io inp t rt Rt.Group.handle.decls exts
      pure (out ++ more.filter (fun d => !out.any (·.name == d.name)), exts, t, rt)
    else pure (out, exts, t, rt)
  return (decls ++ out.filter (fun d => !decls.any (·.name == d.name)), exts, t, rt)

def uncaughtName : Name := Made.uncaught.name entryName

def uncaughtEntry (u : Hpl.Decl) : Except String Hpl.Decl := do
  let [(_, p)] := u.params | throw "leaner: expected one argument for `HplRt.IO.uncaught`"
  let pk := p.key
  let rk := u.ret.key
  let body : Hpl.Code := .let 1 (.stated rk .obj) false (Expr.call `HplRt.IO.uncaught [0]) (Code.ret 1)
  let entry : Hpl.Decl := { name := uncaughtName, formals := [{ x := 0, tl := .stated pk .obj }], ret := .stated rk .obj, body, made := [(entryName, .uncaught)] }
  return entry

def addUncaught (io : Hpl.Io.Ctx) (inp : ImportIn) (t : ImportTables) (rt : RtStore.Tables) (decls : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables × RtStore.Tables) := do
  unless inp.cx.cfg.rtHpl do return (decls, exts, t, rt)
  unless (entryOf decls).isSome do return (decls, exts, t, rt)
  let gs := rtMainGroups
  let (rts, exts, t, rt) ← rtImport io inp t rt rtMainNames exts
  unless rts.any (·.name == `HplRt.IO.uncaught) && (Rt.Group.missing gs fun n => rts.any (·.name == n)).isNone do
    throwError "leaner: --runtime leaner: {Rt.orList ("HplRt.IO.uncaught" :: gs.map (toString ·.ns))} was not found (hpl's lib/lean or the search path has no HplRt)"
  let some u := rts.find? (·.name == `HplRt.IO.uncaught) | throwError "leaner: missing uncaught exception handler"
  let entry ← match uncaughtEntry u with
    | .ok d => pure d
    | .error e => throwError e
  return (decls.push entry ++ rts, exts, t, rt)

def ffiEntryName (d : Name) : Name := Made.ffi.name d

def ffiEntry (e : ExtFn) (call : Name → List Operand → Hpl.Expr) : Except String Hpl.Decl := do
  let d := e.name
  let some (pks, rk) := e.keys | throw s!"leaner: cannot derive the logical signature of FFI export `{d}`"
  unless pks.length == e.params.length do throw s!"leaner: logical and runtime parameter counts differ for FFI export `{d}`"
  let formals := (e.params.zip pks).zipIdx.map fun ((p, k), x) => ({ x, tl := .stated k p.ty, borrowed := p.borrow } : Hpl.Decl.Param)
  let r := formals.length
  let body : Hpl.Code := .let r (.stated rk e.ret) false (call d (formals.map (Operand.of ·.x))) (Code.ret (.of r))
  return { name := ffiEntryName d, formals, ret := .stated rk e.ret, body, made := [(d, .ffi)] }

def addFfiExports (inp : ImportIn) (t : ImportTables) (ffi : List (String × Name)) (decls : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables) := do
  unless inp.cx.cfg.rtHpl do return (decls, exts, t)
  unless (entryOf decls).isSome do return (decls, exts, t)
  let mut t := t
  let mut out := decls
  let mut exts := exts
  for (_, d) in ffi do
    let (r, t') ← callExtE inp t d
    t := t'
    let .ok e := r | continue
    match ffiEntry e Expr.prim with
    | .ok entry => out := out.push entry
    | .error reason => throwError reason
    exts ← match mergeExts d exts #[e] with
      | .ok m => pure m
      | .error e => e.throw
  return (out, exts, t)

def objLib (io : Hpl.Io.Ctx) (inp : ImportIn) (t : ImportTables) (rt : RtStore.Tables) (decls : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables × RtStore.Tables) := do
  unless inp.cx.cfg.rtHpl do return (decls, exts, t, rt)
  let gs := [Rt.Group.obj, Rt.Group.apply]
  let (out, exts, t, rt) ← rtImport io inp t rt Rt.objRoots exts (hot := true)
  if let some g := Rt.Group.missing gs fun n => out.any (·.name == n) then throwError "leaner: --runtime leaner: {toString g.ns} was not found in HplRt"
  return (decls ++ out.filter (fun d => !decls.any (·.name == d.name)), exts, t, rt)

private def rowsIn (ds : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) : List Hpl.Rt.Row :=
  (ds.foldl (fun acc d => (prims d.body).foldl (fun acc g => match exts[g]? with
    | some e => match e.kind with | .standard c => acc ++ Prim.rtRows c | _ => acc
    | none => acc) acc) []).eraseDups

def roomLib (io : Hpl.Io.Ctx) (inp : ImportIn) (t : ImportTables) (rt : RtStore.Tables) (decls : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables × RtStore.Tables) := do
  let mut t := t
  let mut rt := rt
  let mut all := decls
  let mut exts := exts
  let mut asked : List Hpl.Rt.Row := []
  let mut todo := rowsIn decls exts
  while true do
    let new := todo.filter (!asked.contains ·)
    asked := asked ++ new
    let names := (new.filterMap (·.decl?)).eraseDups.filter fun n => !all.any (·.name == n)
    if names.isEmpty then break
    let (out, exts', t', rt') ← rtImport io inp t rt names exts (hot := true)
    exts := exts'
    t := t'
    rt := rt'
    if out.isEmpty then return (all, exts, t, rt)
    if let some n := names.find? fun n => !out.any (·.name == n) then throwError "leaner: {n} was not found in HplRt"
    let fresh := out.filter fun d => !all.any (·.name == d.name)
    all := all ++ fresh
    todo := rowsIn fresh exts
  return (all, exts, t, rt)

def bnLib (io : Hpl.Io.Ctx) (inp : ImportIn) (t : ImportTables) (rt : RtStore.Tables) (decls : Array Hpl.Decl) (exts : Std.HashMap Name ExtFn) :
    CoreM (Array Hpl.Decl × Std.HashMap Name ExtFn × ImportTables × RtStore.Tables) := do
  let mode := inp.cx.cfg.bignum
  let (hot, names) := bnNames mode
  if hot.isEmpty then return (decls, exts, t, rt)
  let some _ ← rtOLean? io | throwError "leaner: -Z bignum={mode}: HplRt is neither on the search path nor in hpl's lib/lean"
  let (out, exts, t, rt) ← rtImport io inp t rt hot exts (hot := true)
  let (out', exts, t, rt) ← rtImport io inp t rt names exts
  let out := out ++ out'.filter fun d => !out.any (·.name == d.name)
  if let some g := Rt.Group.missing [.bn] fun n => out.any (·.name == n) then throwError "leaner: -Z bignum={mode}: {toString g.ns} was not found in HplRt"
  return (decls ++ out.filter (fun d => !decls.any (·.name == d.name)), exts, t, rt)

def unboxedAttrs (env : Environment) : List Name := Id.run do
  let mut ns := unboxedAttr.ext.getState env |>.toList
  for i in [0:env.header.moduleNames.size] do
    ns := ns ++ (unboxedAttr.ext.getModuleEntries env i).toList
  return ns

def unboxedNames (cs : List Ty) : CoreM (List Ty.Key) := do
  return ((unboxedAttrs (← getEnv)).map fun n => Ty.Key.lean (.app n [] [])) ++ cs.map (·.key)

end Hpl.Import
