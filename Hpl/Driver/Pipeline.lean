module

public import Hpl.Base.Target
public import Hpl.Back.ConstEval
public import Hpl.Spec.Pipeline
public import Hpl.Base.Options
import Hpl.Driver.PassCache
public import Hpl.Front.Rep
public import Hpl.Pass.Wf
public import Hpl.Pass.Layout
public import Hpl.Pass.Unique
public import Hpl.Pass.UniqueDeep
public import Hpl.Pass.Extract
public import Hpl.Pass.PassM
public import Hpl.Pass.Linkage
public import Hpl.Pass.Narrow
public import Hpl.Pass.ArgProj
public import Hpl.Pass.Closure
public import Hpl.Pass.Cse
public import Hpl.Pass.Drop
public import Hpl.Pass.Elems
public import Hpl.Pass.EmitFacts
public import Hpl.Pass.FloatIn
public import Hpl.Pass.Fold
public import Hpl.Pass.Fuse.Program
public import Hpl.Pass.Hoist
public import Hpl.Pass.InPlacePerm
public import Hpl.Pass.IntRange
public import Hpl.Pass.Kjp
public import Hpl.Pass.Late
public import Hpl.Pass.Lower
public import Hpl.Pass.Nest
public import Hpl.Pass.NestHoist
public import Hpl.Pass.Nonblocking
public import Hpl.Pass.OpenPrim
public import Hpl.Pass.ParJoin
public import Hpl.Pass.PlaceElab
public import Hpl.Pass.RefCell
public import Hpl.Pass.SlotMove
public import Hpl.Pass.Soa
public import Hpl.Pass.StrList
public import Hpl.Pass.StrRun
public import Hpl.Pass.Take
public import Hpl.Pass.Trmc
public import Hpl.Pass.Tuple
public import Hpl.Pass.Unbox.Const
public import Hpl.Pass.Unbox.Loop
public import Hpl.Pass.Unbox.Program
public import Hpl.Pass.Unbox.Rebox
public import Hpl.Pass.Version
public import Hpl.Pass.WalkTuple
public import Hpl.Pass.Realize
public import Hpl.Pass.CellLeaves
public import Hpl.Pass.Sink
public import Hpl.Pass.Redirect
public import Hpl.Pass.RevPrefix
public import Hpl.Pass.Unique.RedArg
public import Hpl.Pass.Acc
public import Hpl.Pass.Inline
public import Hpl.Pass.CallPat
public import Hpl.Pass.RC
public import Hpl.Pass.Imply
public import Hpl.Driver.PassText
import Gear.Text.Derive

public section

namespace Hpl.Pipeline
open Lean Hpl Hpl.Driver

structure Hooks (m : Type → Type) where
  pass : String → Array String → m Unit
  events : String → Events → m Unit
  snap : Snap → m (Option Program)
  unique : Unique.Result → m (Array String)
  note : Diag → m Unit
  warn : List Diag → m Unit
  survey : Program → m (Option (Array String))
  tick : String → m Unit
  input : Option (String → Cfg → Options.TestOpts → Program → m Unit) := none
  output : Option (String → (Unit → String) → m Unit) := none
  given : Option (String → Phase → Phase → Program → Array Snap → m (Option String)) := none

def Hooks.none {m : Type → Type} [Monad m] : Hooks m :=
  { pass := fun _ _ => pure (), events := fun _ _ => pure (), snap := fun _ => pure Option.none, unique := fun _ => pure #[], note := fun _ => pure (), warn := fun _ => pure (),
    survey := fun _ => pure Option.none, tick := fun _ => pure () }

def Hooks.replay {m : Type → Type} [Monad m] (h : Hooks m) (label : String) (items : Array Item) : m Unit :=
  items.forM fun
    | .lines ls => h.pass label ls
    | .linesAs l ls => h.pass l ls
    | .events es@(.consteval _) => h.events "consteval" es
    | .events es@(.hoistUnique _) => h.events "rc" es
    | .events es => h.events label es
    | .unique r => do
      h.pass "unique" (← h.unique r)
      r.notes.forM h.note
    | .warn ds => h.warn ds
    | .survey p => do
      if let some ls ← h.survey p then h.pass "onewalk" ls

def Cfg.eff (c : Cfg) : Cfg :=
  let ks := if c.flags.off .namerules then [.revprefix, .strarr, .slice] else []
  { c with flags := { c.flags with disabled := c.flags.disabled ++ ks } }

def hideOf (c : Cfg) (p0 : Program) : Fresh.Hide :=
  let names := PassCache.names p0
  Fresh.Hide.of c.pre.hplNames names.contains (names.toList ++ c.pre.hplNames ++ c.facts.tab.map (·.1))

def hideCfg (hide : Fresh.Hide) (c : Cfg) : Cfg :=
  let facts : PassCache.Facts := {
    tab := c.facts.tab.map fun (n, f) => (hide.name n, f)
    origins := c.facts.origins.map fun (n, b) => (hide.name n, hide.name b)
    locals := c.facts.locals.map hide.name
    localOrigins := c.facts.localOrigins.map (·.map hide.name) }
  { c with facts, outside := c.outside.map hide.name, pre := { c.pre with hplNames := c.pre.hplNames.map hide.name } }

namespace Passes
open LogM

def survey : Pass Unit Unit {} {} where
  name := "survey"
  run _ _ p := do
    item (.survey p)
    return (.out p, ())

structure ExtractP where
  index : PassCache.Facts.Index
  lib : LibTable
  p0 : List Decl
  facts0 : PassCache.Facts
  gates : Gates
  outside : Outside
  pre : Pre
  rules : Unique.Rules
  word : Nat

structure ExtractIn where
  made : Fresh.MadeMap
  ends : List (Name × List Nat)

structure ExtractOut where
  judged : Std.HashSet Name := {}
  constEvents : Array ConstEval.Event := #[]
  deriving Inhabited

def extract : Pass ExtractIn ExtractOut phN phN :=
  let ks : List Knob := [.extract, .unique, .inferUnique, .reuse, .borrow, .paramReset, .projBorrow, .jpBorrow]
  { name := "extract"
    Params := ExtractP
    params c t := { index := c.facts.index, lib := c.lib, p0 := c.p0, facts0 := c.facts0, gates := gates ks c, outside := c.outside, pre := c.pre, rules := Unique.Rules.of t, word := c.flags.word }
    enabled c := !c.flags.off .extract
    finish := .snapS
    run prm i narrowed := do
      let off := prm.gates.off
      let ix := prm.index
      let judge? : Option Extract.Judge := if prm.pre.bake then
          let base := ConstEval.bakeCtx prm.lib prm.p0 prm.pre prm.facts0 narrowed
          some (ConstEval.judge prm.lib base prm.p0 prm.pre narrowed prm.word)
        else none
      let inferred : Std.HashMap Name (List (Var × Bool)) := if off .unique || off .inferUnique then {} else
        let linked := Linked.of prm.outside (abiDefsOf prm.pre) narrowed
        let scope := linked.scope (ix.forDecls narrowed.decls) prm.outside i.made (!off .inferUnique)
        scope.inferredModes off prm.rules narrowed
      let tabs := RC.ReuseTabs.of narrowed
      let supplied : Decl → Std.HashSet Var := if off .reuse then fun _ => {} else RC.reusedAllocs narrowed tabs (paramReset := !off .paramReset)
      let (narrowed, xlog, constEvents, judged, clash) := Extract.program prm.word ix narrowed judge? i.ends (!off .unique) inferred supplied
      if let some n := clash[0]? then
        throw (.msg s!"leaner: two closed constants of different content hash to the same name: {n}")
      return (.out (← logged (narrowed, xlog)), { judged, constEvents }) }

structure UniqueCheckP where
  index : PassCache.Facts.Index
  lib : LibTable
  p0 : List Decl
  facts0 : PassCache.Facts
  gates : Gates
  pre : Pre
  wantFacts : Bool
  word : Nat
  rules : Unique.Rules
  deep : Unique.Deep.Rules

structure UniqueIn where
  hide : Fresh.Hide
  extract : ExtractOut
  seeds : Narrow.Seeds
  versioned : Program
  joined : Program
  made : Fresh.MadeMap
  demands : List (Name × List Nat)

structure UniqueOut where
  result : Option Unique.Result := none
  nbKept : List (Name × Name × List Var × List Nat) := []
  deep : List Diag := []
  cold : List Name := []
  deriving Inhabited

derive_text ConstEval.Reason ConstEval.Status ConstEval.Attempt ConstEval.Event

derive_text ParJoin.Out ExtractOut UniqueOut

def uniqueCheck : Pass UniqueIn UniqueOut phN phN :=
  let ks : List Knob := [.inferUnique, .smallwords]
  { name := "unique-check"
    Params := UniqueCheckP
    params c t := { index := c.facts.index, lib := c.lib, p0 := c.p0, facts0 := c.facts0, gates := gates ks c, pre := c.pre, wantFacts := c.wantFacts, word := c.flags.word, rules := Unique.Rules.of t, deep := Unique.Deep.Rules.of t }
    run prm i narrowed := do
      let off := prm.gates.off
      let ix := prm.index
      let (narrowed, baked) := if prm.pre.bake then ConstEval.bakeProgram prm.lib prm.p0 prm.facts0 narrowed prm.pre i.extract.judged.contains else (narrowed, #[])
      events (.consteval (i.extract.constEvents ++ baked))
      let v := i.seeds
      let nseeds := v.seeds.map fun (n, s, _) => (n, s)
      let nlows := v.seeds.map fun (n, _, l) => (n, l)
      let p0 := i.joined
      let coldL := p0.decls.filterMap fun d => if d.cold then some d.name else none
      let cold := Unique.coldOf coldL
      let versioned := i.versioned
      let kept (sel : Decl → Bool) (stop : Name → Bool) := match versioned.decls.filterMap fun d => if sel d then some d.name else none with
        | [] => []
        | roots => Narrow.nbKept prm.word versioned nseeds nlows v.clones v.entries (!off .smallwords) roots stop (Extract.Quiet.of ix versioned).pure
      let nbKept := kept (·.nonblocking) (fun _ => false) ++ kept (fun d => d.noAlloc && !d.nonblocking) cold
      let rb := prm.pre.refinedBase.foldl (fun m (k, v) => m.insert (i.hide.name k) (i.hide.name v)) ({} : Std.HashMap Name Name)
      let baseOf (tag : Made) (n : Name) : Name := (Fresh.asOf i.made n tag).getD (if tag == .refined then rb.getD n n else n)
      let ix := ix.forDecls narrowed.decls
      let present (n : Name) := (ix.find? (baseOf .refined n)).any (·.present)
      let ures := Unique.check prm.rules p0 narrowed (fun n => ix.noinline (baseOf .lib n)) present
        (infer := !off .inferUnique) (wantFacts := prm.wantFacts) nbKept (word := prm.word)
      let diags := Diag.dropTwins (baseOf .refined) ures.diags
      let ddiags := Unique.Deep.check prm.deep p0 present i.demands
      unless diags.isEmpty do
        throw (.unique diags (some (p0.withDecls (p0.decls ++ narrowed.decls.filter fun d => !p0.declMap.contains d.name))) s!"leaner: {diags.length} uniqueness error(s); nothing written")
      item (.unique ures)
      return (.out narrowed, { result := some ures, nbKept, deep := ddiags, cold := coldL }) }

end Passes

structure Trace where
  on : Bool
  next : Nat := 0
  snaps : Array Snap := #[]

abbrev RunM (m : Type → Type) := ExceptT Err (StateT Trace m)

private def Pass.snapshot {In Out : Type} {pin pout : Phase} (P : Pass In Out pin pout)
    (role : StageRole) (k : Nat) (q : At pout) : Snap :=
  { name := P.name, role, pos := some k, phase := pout, prog := q.prog }

private def Pass.snapWith {m : Type → Type} [Monad m] {In Out : Type} {pin pout : Phase} (P : Pass In Out pin pout)
    (h : Hooks m) (role : StageRole) (k : Nat) (q : At pout) : RunM m (At pout) := do
  if let some why := Wf.binderNames (!pout.narrowed) q.prog then throw (.msg s!"leaner: internal: after pass {P.name}: {why} (report this)")
  let pruned := q.prune
  let some p ← (h.snap (P.snapshot role k pruned) : m (Option Program)) | return pruned
  match At.checked (ph := pout) p with
  | .error why => throw (.msg s!"leaner: internal: snapshot after pass {P.name}: {why} (report this)")
  | .ok q => return q

def Pass.finishWith {m : Type → Type} [Monad m] {In Out : Type} {pin pout : Phase} (P : Pass In Out pin pout) (h : Hooks m) (wfStrict : Bool)
    (role : StageRole) (k : Nat) (q : At pout) : RunM m (At pout) :=
  match P.finish with
  | .note => pure q
  | .snap _ => P.snapWith h role k q
  | .snapS _ => do
    if wfStrict then (h.pass Wf.staleRecord (Wf.stale P.name q.prog) : m Unit)
    let q ← P.snapWith h role k q
    if wfStrict then
      if let some why := Wf.tables q.prog then throw (.msg s!"leaner: internal: after pass {P.name}: {why} (report this)")
    pure q

structure Run (m : Type → Type) where
  h : Hooks m
  c : Cfg
  t : Options.TestOpts

def Run.go {m : Type → Type} [Monad m] {In Out : Type} [Gear.Text.Text Out] {pin pout : Phase} (r : Run m) (P : Pass In Out pin pout) (i : In) (p : At pin)
    (role : StageRole := .plain) :
    RunM m (At pout × Out) := do
  if let some f := r.h.input then (f P.name r.c r.t p.prog : m Unit)
  if let some g := r.h.given then
    if let some text ← (g P.name pin pout p.prog (← get).snaps : m (Option String)) then
      match Gear.Text.decode text with
      | .ok o => return (p.rephase, o)
      | .error e => throw (.msg s!"leaner pass: the recorded output of {P.name}: {e}")
  let (res, log) := LogM.run (P.stepAt r.c r.t i p)
  (r.h.replay P.label log : m Unit)
  let (s, o) ← MonadExcept.ofExcept res
  let k ← modifyGet fun tr => (tr.next, { tr with next := tr.next + 1 })
  let q ← match s with
    | none => pure (p.rephase (pout := pout))
    | some q =>
      match q.settle with
      | .error (f, x, why) =>
        throw (.msg s!"leaner: internal: after pass {P.name}: {f} x_{x}: {why}: the keys of a conversion between an object and a machine word cannot tell a Nat from a boxed word (report this)")
      | .ok q => do
        let q ← P.finishWith r.h (r.c.flags.on .wfStrict) role k q
        modify fun tr => if tr.on then { tr with snaps := tr.snaps.push (P.snapshot role k q) } else tr
        pure q
  (r.h.tick P.name : m Unit)
  if let some f := r.h.output then (f P.name (fun _ => Gear.Text.encode o) : m Unit)
  pure (q, o)

def Run.go_ {m : Type → Type} [Monad m] {In : Type} {pin pout : Phase} (r : Run m) (P : Pass In Unit pin pout) (i : In) (p : At pin)
    (role : StageRole := .plain) : RunM m (At pout) :=
  (·.1) <$> r.go P i p role

def runCfg (c : Cfg) (hide : Fresh.Hide) : Cfg :=
  (if hide.isEmpty then c else hideCfg hide c).eff

structure Result where
  prog : Program
  notes : List Unbox.Note
  asked : Array Name
  unique : Option Unique.Result
  noAlloc : Array Diag

open Passes in
set_option maxRecDepth 4096 in
private def Run.passesAt {m : Type → Type} [Monad m] (r : Run m) (hide : Fresh.Hide) (p : At phR) : RunM m Result := do
  MonadExcept.ofExcept (r.c.checkExts p.prog)
  let p ← r.go_ Passes.hide hide p
  let (p, made) ← r.go unshare () p
  let p ← r.go_ revprefix () p
  let p ← r.go_ revprefixPerms () p
  let p ← r.go_ lateCallsEarly () p
  let p ← r.go_ «import» () p .placeElab
  let p ← r.go_ survey () p
  let p ← r.go_ redarg () p
  let (p, par) ← r.go join () p
  let (p, joined) ← r.go callpat () p
  let (p, copies) ← r.go argproj () p .argproj
  let p ← r.go_ (acc .early) () p
  let p ← r.go_ strrunPass () p
  let p ← r.go_ rtlibEarly () p
  let p ← r.go_ (checkpoint "strrun") () p
  let p ← r.go_ inline () p
  let (p, lateInline) ← r.go closure () p .closure
  let p ← r.go_ inlineLate lateInline p
  let p ← r.go_ argprojLate copies p
  let p ← r.go_ strlist () p
  let p ← r.go_ fuse () p
  let (p, sent) ← r.go lateCallsLate () p
  let p ← r.go_ inlineLibcall sent p
  let p ← r.go_ libcallInst () p
  let p ← r.go_ copyrets () p
  let p ← r.go_ (checkpoint "libcall") () p
  let p ← r.go_ walks hide p
  let p ← r.go_ late () p
  let p ← r.go_ trmc () p
  let p ← r.go_ (acc .late) () p
  let p ← r.go_ kjp () p
  let p ← r.go_ inplacePerm () p
  let p ← r.go_ tuplePass () p
  let p ← r.go_ tupleHints () p
  let p ← r.go_ (checkpoint "tuple") () p
  let (p, seeds) ← r.go version () p
  let p ← r.go_ «open» () p
  let (p, versioned) ← r.go narrow { seeds } p
  let p ← r.go_ rtlibLate () p
  let p ← r.go_ cse { ends := par.ends } p .cse
  let (p, extracted) ← r.go extract { made, ends := par.ends } p
  let (p, uq) ← r.go uniqueCheck { hide, extract := extracted, seeds, versioned, joined, made, demands := par.demands } p
  let p ← r.go_ hoist () p
  let p ← r.go_ refcell () p
  let p ← r.go_ take () p
  let p ← r.go_ fixed () p
  let (p, notes) ← r.go (withLeaves unbox) () p .unbox
  let p ← r.go_ lower () p
  let p ← r.go_ constconv () p
  let p ← r.go_ loopconv () p
  let p ← r.go_ rebox () p
  let p ← r.go_ (withLeaves realize) () p
  let p ← r.go_ uswaps () p
  let p ← r.go_ sink () p
  let p ← r.go_ floatin () p
  let (p, linked) ← r.go bexts () p
  let scope := linked.scope (r.c.facts.index.forDecls p.prog.decls) r.c.outside made (!r.c.flags.off .inferUnique)
  let p ← r.go_ rcInsert scope p
  let p ← r.go_ rc () p
  let p ← r.go_ nestHoist () p
  let p ← r.go_ nest () p
  let p ← r.go_ imply () p
  let p ← r.go_ hoistLate () p
  let p ← r.go_ jpfields () p
  let p ← r.go_ kjpLate () p
  let p ← r.go_ soa () p
  let (p, noAlloc) ← r.go facts { unique := uq.result, cold := uq.cold, scope, nbKept := uq.nbKept } p
  let (p, moveOutFns) ← r.go drop () p
  let p ← r.go_ dropLower { jobs := par.jobs, parDiags := par.diags, deep := uq.deep, moveOutFns } p
  let p ← r.go_ frozen () p
  let (p, entered) ← r.go elems { linked } p
  let p ← r.go_ slotmove () p
  let p ← r.go_ fold { linked, entered } p
  let (p, notes) ← r.go restore { hide, notes } p
  let p ← r.go_ emitFacts (r.c.outside.map hide.unname) p
  return { prog := p.prog, notes, asked := par.asked, unique := uq.result, noAlloc }

private def inputAt (p : Program) : Except Err (At phR) :=
  (At.checked (ph := phR) p).mapError fun why => .msg s!"leaner: invalid input program: {why}"

def Run.passes {m : Type → Type} [Monad m] (r : Run m) (hide : Fresh.Hide) (p0 : Program) : RunM m Result := do
  r.passesAt hide (← MonadExcept.ofExcept (inputAt p0))

def runWith {m : Type → Type} [Monad m] (h : Hooks m) (c : Cfg) (t : Options.TestOpts) (trace : Bool) (p0 : Program) :
    ExceptT Err m (Result × Array Snap) := do
  let p ← MonadExcept.ofExcept (inputAt p0)
  let hide := hideOf c p0
  let h := if hide.isEmpty then h else { h with pass := fun n ls => h.pass n (ls.map hide.str) }
  let c := { runCfg c hide with p0 := p0.decls, facts0 := c.facts }
  let (r, tr) ← ((Run.passesAt { h, c, t } (if hide.isEmpty then {} else hide) p).run.run
    { on := trace, snaps := if trace then #[{ name := "imported", prog := p0 }] else #[] } : m _)
  let r ← MonadExcept.ofExcept r
  if let some (f, why) := (Layout.program r.prog)[0]? then
    throw (.msg s!"leaner: internal: after the passes, {hide.str (toString f)}: {why}; a value is never reinterpreted in another layout (report this)")
  pure (r, tr.snaps)

def pipelineWith (t : Options.TestOpts) (c : Cfg) (p0 : Program) : Except String (Program × Array Snap) :=
  match Id.run (runWith (m := Id) Hooks.none c t true p0).run with
  | .ok (r, snaps) => .ok (r.prog, snaps)
  | .error e => .error e.text

def pipeline (c : Cfg) (p0 : Program) : Except String (Program × Array Snap) := pipelineWith {} c p0

end Hpl.Pipeline
