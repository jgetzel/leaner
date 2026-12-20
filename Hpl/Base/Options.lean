module

public import Hpl.Base.Target
public import Hpl.Spec.Flags
public import Lean.Data.Options
public import Lean.Data.Json.FromToJson.Basic
public import Gear.OptCodec
public import Hpl.Base.InlineLimit
import Gear.Spell.Derive
import Gear.OptCodec.Derive
import Gear.Dedup
open Gear

public section

namespace Hpl.Options
open Lean

inductive Tier where
  | user | internal | test
  deriving BEq, Inhabited

inductive HplMode where
  | compile | trustSurface | cHeader | checkHeader | top | cliffs | traceExport | profileDiff | pass
  deriving BEq, Inhabited

inductive CheckMode where
  | oracleCode | semCheck | oracle
  deriving BEq, Inhabited

inductive Mode where
  | hpl (m : HplMode)
  | check (m : CheckMode)
  deriving BEq, Inhabited

@[match_pattern] abbrev Mode.compile : Mode := .hpl .compile
@[match_pattern] abbrev Mode.trustSurface : Mode := .hpl .trustSurface
@[match_pattern] abbrev Mode.cHeader : Mode := .hpl .cHeader
@[match_pattern] abbrev Mode.checkHeader : Mode := .hpl .checkHeader
@[match_pattern] abbrev Mode.top : Mode := .hpl .top
@[match_pattern] abbrev Mode.cliffs : Mode := .hpl .cliffs
@[match_pattern] abbrev Mode.traceExport : Mode := .hpl .traceExport
@[match_pattern] abbrev Mode.profileDiff : Mode := .hpl .profileDiff
@[match_pattern] abbrev Mode.pass : Mode := .hpl .pass
@[match_pattern] abbrev Mode.oracleCode : Mode := .check .oracleCode
@[match_pattern] abbrev Mode.semCheck : Mode := .check .semCheck
@[match_pattern] abbrev Mode.oracle : Mode := .check .oracle

def Mode.name : Mode → String
  | .compile => "compiling" | .trustSurface => "--trust-surface"
  | .cHeader => "--c-header without -o" | .checkHeader => "--check-header" | .oracleCode => "-T oracle-code"
  | .semCheck => "-T sem-check" | .oracle => "-T oracle" | .top => "--top" | .cliffs => "cliffs" | .traceExport => "trace-export"
  | .profileDiff => "profile-diff" | .pass => "pass"

private inductive Arg where
  | flag | value (shown : String) | rest
  deriving BEq, Inhabited

inductive Runtime where
  | leaner | lean
  deriving DecidableEq, Hashable, Repr, Inhabited, ToJson

inductive Alloc where
  | mimalloc | platform | leaner
  deriving DecidableEq, Hashable, Repr, Inhabited, ToJson

inductive UniqueMutant where
  | liveness | borrow | proj | join | elem | ensure
  deriving DecidableEq, Hashable, Repr, Inhabited, ToJson

inductive PermMutant where
  | noguard
  deriving DecidableEq, Hashable, Repr, Inhabited, ToJson

inductive DriverTest where
  | retry
  deriving DecidableEq, Hashable, Repr, Inhabited, ToJson

inductive DumpForm where
  | ir | repr
  deriving DecidableEq, Hashable, Repr, Inhabited, ToJson

derive_spell Runtime Alloc UniqueMutant PermMutant DriverTest DumpForm

def _root_.Hpl.Flags.off (f : Flags) (k : Knob) : Bool := f.disabled.contains k

def _root_.Hpl.Flags.on (f : Flags) (e : Exp) : Bool := f.exp.contains e

def _root_.Hpl.Flags.targetOrHost (f : Flags) : Target.Target := f.target.getD Target.host

def _root_.Hpl.Flags.word (f : Flags) : Nat := f.targetOrHost.bits

def reportKinds : List String := ["site", "fn", "mode", "loop", "note", "miss", "conv-loop"]

structure Opts where
  files : Array String := #[]
  inputs : Array String := #[]
  given : Array String := #[]
  help : Option Tier := none
  listPasses : Bool := false
  out : Option String := none
  decls : Array String := #[]
  likes : Array String := #[]
  typed : Bool := false
  setup : Option String := none
  depHash : Option String := none
  strict : Bool := false
  report : Bool := false
  json : Bool := false
  explain : Bool := false
  debug : Bool := false
  profile : Bool := false
  trace : Option (Array String) := none
  levels : Array Nat := #[]
  disabled : Array Knob := #[]
  exp : Array Exp := #[]
  soaAll : Bool := false
  strictLayout : Bool := false
  allowBoxed : Bool := false
  checkOwn : Bool := false
  certify : Bool := false
  closed : Bool := false
  runtime : Runtime := .leaner
  platform : Option String := none
  allocator : Option Alloc := none
  stack : Option Nat := none
  threads : Option Nat := none
  abortOnPanic : Bool := false
  allowRt : Bool := false
  ffi : Array String := #[]
  roots : Array String := #[]
  target : Option Target.Target := none
  noUnbox : Bool := false
  lower : Option Nat := none
  timings : Bool := false
  units : Bool := false
  split : Option String := none
  hpli : Option String := none
  deferFree : Array (String × Nat) := #[]
  only : Array String := #[]
  expect : Option String := none
  expectWrite : Bool := false
  passCache : Option String := none
  passCacheCheck : Bool := false
  bignum : Option String := none
  store : Option String := none
  storeCheck : Bool := false
  cloneDepth : Option Nat := none
  cloneThreshold : Option Nat := none
  cHeader : Option String := none
  leanOut : Option String := none
  convLoop : Option String := none
  passCacheDump : Option String := none
  cModel : Bool := false
  tyCheck : Bool := false
  repReport : Bool := false
  edges : Bool := false
  mutantUnique : Option String := none
  mutantPerm : Option String := none
  trustSurface : Bool := false
  checkHeaders : Array String := #[]
  cflags : Array String := #[]
  oracleCode : Bool := false
  semCheck : Bool := false
  oracle : Bool := false
  oracleKey : Bool := false
  cases : Option Nat := none
  seed : Option Nat := none
  steps : Option Nat := none
  oracleThreads : Option Nat := none
  plant : Option String := none
  dump : Array String := #[]
  dumpForm : DumpForm := .ir
  dumpInput : Option String := none
  dumpFailure : Option String := none
  types : Bool := false
  castCheck : Bool := false
  oracleMain : Option (List String) := none
  oracleTrace : Bool := false
  oracleNoBake : Bool := false
  noRoots : Bool := false
  checkLog : Option String := none
  oracleCache : Option String := none
  checkCommit : Option String := none
  top : Option Nat := none
  driverTest : Option DriverTest := none
  deriving BEq, Inhabited

private structure Spec where
  name : String
  tier : Tier := .user
  arg : Arg := .flag
  input : Bool := false
  modes : List Mode := [.compile]
  needs : Opts → Bool → Option String := fun _ _ => none
  help : String
  set : Opts → String → Except String Opts

private def Spec.spell (s : Spec) : String := match s.tier with
  | .user => if s.name.length ≤ 2 then "-" ++ s.name else "--" ++ s.name
  | .internal => "-Z " ++ s.name
  | .test => "-T " ++ s.name

private def nat (v : String) : Except String Nat := match v.toNat? with
  | some n => .ok n
  | none => .error s!"expected a number, got `{v}`"

private def oneOf (xs : List String) (v : String) : Except String String :=
  if xs.contains v then .ok v else .error s!"expected {" or ".intercalate xs}, got `{v}`"

private def spelled (α : Type) [Spell α] (v : String) : Except String α :=
  match Spell.find? v with
  | some a => .ok a
  | none => .error s!"expected {" or ".intercalate (Spell.names α)}, got `{v}`"

private def named (α : Type) [Spell α] (what : String) (v : String) : Except String (List α) :=
  (v.splitOn ",").mapM fun p => match Spell.find? p with
    | some a => .ok a
    | none => .error s!"no {what} `{p}` (known: {", ".intercalate (Spell.names α)})"

private def nonEmpty (v : String) : Except String String := if v.isEmpty then .error "the value is empty" else .ok v

private def importModes : List Mode := [.compile, .oracle, .pass]

private def unboxedOnly (unbox : Bool) : Option String :=
  if unbox then none else some "the layout is Lean's: -Z no-unbox, or -O0 and no attribute of the program needs the unboxed layout"

private def cloneOnly (o : Opts) (_ : Bool) : Option String :=
  if o.disabled.contains .clone then some "nothing is cloned: -Z disable=clone" else none

private def cacheBlockers : List (String × String × (Opts → Bool)) := [
  ("--report", "--report or --json, which print records", fun o => o.report || o.json),
  ("--explain", "--explain", (·.explain)),
  ("--profile", "--profile or --trace", (·.profile)),
  ("--expect", "--expect or --expect-write", fun o => o.expect.isSome || o.expectWrite),
  ("-Z allow-boxed", "-Z allow-boxed", (·.allowBoxed))]

def Opts.cacheBlock (o : Opts) : Option String := (cacheBlockers.find? (·.2.2 o)).map (·.2.1)

private def cacheOnly (o : Opts) : Option String := o.cacheBlock.map (s!"it is not used with {·}")

private def cacheBlockerList : String :=
  let ns := cacheBlockers.map (·.1)
  s!"{", ".intercalate ns.dropLast} or {ns.getLastD ""}"

private def rtOnly (o : Opts) : Option String := if o.runtime == .leaner then none else some "it is a setting of --runtime leaner"

private def table : List Spec := [
  { name := "o", arg := .value "OUT.c", modes := [.compile, .pass], help := "write the module's C to OUT.c and its interface to OUT.hpli; with leaner pass, the program and inputs after the last pass",
    set := fun o v => pure { o with out := some v } },
  { name := "decl", arg := .value "NAME", help := "show the per-function records, notes and decisions of NAME and the functions of the module it calls only; the whole module is compiled (repeatable)",
    set := fun o v => pure { o with decls := o.decls.push v } },
  { name := "setup", arg := .value "FILE", input := true, modes := [.compile, .oracle], help := "Lake's module setup JSON for FILE.lean",
    set := fun o v => pure { o with setup := some v } },
  { name := "dep-hash", needs := fun o _ => if o.setup.isSome then none else some "it needs --setup", arg := .value "HASH", modes := [.compile, .oracle], help := "Lake's input hash of the module --setup names; hpl runs its own linked copy of that module only when the hashes agree",
    set := fun o v => pure { o with depHash := some v } },
  { name := "strict", help := "exit 1 if a call through Lean's ABI converts a contiguous array",
    set := fun o _ => pure { o with strict := true } },
  { name := "report", modes := [.compile], help := "print the report records on stdout", set := fun o _ => pure { o with report := true } },
  { name := "json", modes := [.compile, .trustSurface, .checkHeader, .oracle, .top, .cliffs, .profileDiff],
    help := "records as JSON lines (alone: --report as JSON)", set := fun o _ => pure { o with json := true } },
  { name := "only", arg := .value "KIND,...", modes := [.compile, .oracle],
    help := s!"with --report: only these kinds ({", ".intercalate reportKinds}); with -T oracle: only functions with this suffix",
    set := fun o v => pure { o with only := o.only.push v } },
  { name := "explain", help := "print hpl's decisions on stderr", set := fun o _ => pure { o with explain := true } },
  { name := "debug", help := "C for debuggers: hpl's functions get #line directives to the Lean source and Lean variable names", set := fun o _ => pure { o with debug := true } },
  { name := "profile", help := "C that counts allocations and layout conversions, with bytes, per source site and writes the counts at exit", set := fun o _ => pure { o with profile := true } },
  { name := "trace", help := "--profile, and the C also records an event trace", set := fun o _ => pure { o with profile := true, trace := some (o.trace.getD #[]) } },
  { name := "trace-fn", arg := .value "NAME", help := "--trace, recording events of function NAME only (repeatable)",
    set := fun o v => pure { o with profile := true, trace := some ((o.trace.getD #[]).push v) } },
  { name := "O0", help := "the minimal pipeline: Lean's layouts and reference counting, no optional pass; only what the program's attributes (no_alloc, nonblocking, parallel loops, unique, unboxed, --strict-layout) need stays", set := fun o _ => pure { o with levels := o.levels.push 0 } },
  { name := "O1", help := "hpl skips its slowest optional passes unless the program's attributes need them (as -O0 would keep them)", set := fun o _ => pure { o with levels := o.levels.push 1 } },
  { name := "split", arg := .value "K|auto", help := "write hpl's functions to K files OUT.part1.c ... and the rest to OUT.c (auto: units by size)",
    set := fun o v => if v == "auto" || (v.toNat?.any (· > 0)) then pure { o with split := some v } else throw s!"expected auto or a number > 0, got `{v}`" },
  { name := "hpli", arg := .value "DIR", help := "the interfaces of imported modules are DIR/<Module/Path>.hpli",
    set := fun o v => pure { o with hpli := some v } },
  { name := "strict-layout", help := "a layout conversion inside a loop is an error",
    set := fun o _ => pure { o with strictLayout := true } },
  { name := "closed", help := "fail, writing nothing, if any call, closure or conversion leaves hpl's code", set := fun o _ => pure { o with closed := true } },
  { name := "runtime", arg := .value "leaner|lean", modes := [.compile, .oracle], help := "the runtime the program links (default leaner)",
    set := fun o v => do pure { o with runtime := ← spelled Runtime v } },
  { name := "platform", needs := fun o _ => rtOnly o, arg := .value "NAME", help := "--runtime leaner: the platform layer runtime/platform/NAME.desc (default: the target's first platform, linux on x86_64-linux)",
    set := fun o v => pure { o with platform := some v } },
  { name := "allocator", needs := fun o _ => rtOnly o, arg := .value "mimalloc|platform|leaner", help := "--runtime leaner: the provider of the allocation entry points (default leaner)",
    set := fun o v => do pure { o with allocator := some (← spelled Alloc v) } },
  { name := "stack", needs := fun o _ => rtOnly o, arg := .value "N", help := "--runtime leaner: run main on a thread with a stack of N bytes",
    set := fun o v => do
      let n ← nat v
      if n == 0 then throw "the stack size must be > 0"
      pure { o with stack := some n } },
  { name := "threads", needs := fun o _ => rtOnly o, arg := .value "N", help := "--runtime leaner: worker threads beside the entering one",
    set := fun o v => do pure { o with threads := some (← nat v) } },
  { name := "abort-on-panic", needs := fun o _ => rtOnly o, help := "--runtime leaner: a panic ends the program through the platform's abort",
    set := fun o _ => pure { o with abortOnPanic := true } },
  { name := "ffi", needs := fun o _ => rtOnly o, arg := .value "PATH", input := true, help := "--runtime leaner: a C object or static archive of the program (repeatable)",
    set := fun o v => do pure { o with ffi := o.ffi.push (← nonEmpty v) } },
  { name := "root", arg := .value "SYM", help := "a C symbol that a link input other than --ffi references: kept and global (repeatable)",
    set := fun o v => do pure { o with roots := o.roots.push (← nonEmpty v) } },
  { name := "target", arg := .value "NAME", modes := importModes ++ [.cHeader, .checkHeader], help := s!"the target ({", ".intercalate (Target.all.map (·.name))})",
    set := fun o v => do
      let some t := Spell.find? v | throw s!"the targets are {", ".intercalate (Target.all.map (·.name))}"
      pure { o with target := some t } },
  { name := "defer-free", arg := .value "FN[=BUDGET]", help := "FN queues the releases of its values; each call of FN frees up to BUDGET words of the queue (default 10000)",
    set := fun o v => match v.splitOn "=" with
      | [n] => pure { o with deferFree := o.deferFree.push (n, 10000) }
      | [n, b] => do pure { o with deferFree := o.deferFree.push (n, ← nat b) }
      | _ => throw s!"expected FN or FN=BUDGET, got `{v}`" },
  { name := "expect", arg := .value "FILE", input := true, help := "check the module against the limits in FILE",
    set := fun o v => pure { o with expect := some v } },
  { name := "expect-write", help := "print the expect records of the module", set := fun o _ => pure { o with expectWrite := true } },
  { name := "pass-cache", needs := fun o _ => cacheOnly o, arg := .value "DIR", help := s!"keep and reuse the module's result after the passes in DIR (not used with {cacheBlockerList})",
    set := fun o v => pure { o with passCache := some v } },
  { name := "c-header", arg := .value "H", modes := [.compile, .cHeader], help := "write the C header of the module's C structs, @[c_ffi] functions and @[c_callback] functions to H",
    set := fun o v => pure { o with cHeader := some v } },
  { name := "lean-out", arg := .value "BASE", help := "with -o: also write the module as Lean elaborates it: BASE.olean and BASE.ilean",
    set := fun o v => pure { o with leanOut := some v } },
  { name := "trust-surface", modes := [.trustSurface], help := "print what the module's proofs trust",
    set := fun o _ => pure { o with trustSurface := true } },
  { name := "check-header", arg := .value "H", input := true, modes := [.checkHeader],
    help := "check the module's @[c_ffi] declarations against the C header H (repeatable)",
    set := fun o v => pure { o with checkHeaders := o.checkHeaders.push v } },
  { name := "cflags", arg := .value "FLAGS", modes := [.checkHeader], help := "C compiler flags for --check-header",
    set := fun o v => pure { o with cflags := o.cflags ++ ((v.splitOn " ").filter (· != "")).toArray } },
  { name := "top", arg := .value "N", modes := [.top, .cliffs], help := "print the N profile rows with the highest counts (with cliffs: at most N cliffs)",
    set := fun o v => do pure { o with top := some (← nat v) } },
  { name := "typed", tier := .internal, modes := [.compile, .oracle], help := "compile the module from typed base LCNF (experimental)",
    set := fun o _ => pure { o with typed := true } },
  { name := "decl-like", tier := .internal, arg := .value "S", help := "like --decl, for every function of the module whose name contains S",
    set := fun o v => pure { o with likes := o.likes.push v } },
  { name := "disable", tier := .internal, arg := .value "PASS,...", modes := importModes, help := "turn the named passes off",
    set := fun o v => do pure { o with disabled := o.disabled ++ (← named Knob "pass" v).toArray } },
  { name := "enable", tier := .internal, arg := .value "PASS,...", modes := importModes,
    help := s!"turn experimental passes on ({", ".intercalate (Spell.names Exp)})",
    set := fun o v => do pure { o with exp := o.exp ++ (← named Exp "experimental pass" v).toArray } },
  { name := "list-passes", tier := .internal, help := "print the names -Z disable accepts, one per line, and exit", set := fun o _ => pure { o with listPasses := true } },
  { name := "no-unbox", tier := .internal, help := "keep every value in Lean's layout", set := fun o _ => pure { o with noUnbox := true } },
  { name := "lower", tier := .internal, modes := importModes, help := "check after the lower pass that every binder has its key's layout from layoutOf, or the layout an edge of it asks for",
    set := fun o _ => pure { o with lower := some 0 } },
  { name := "soa", tier := .internal, needs := fun _ u => unboxedOnly u, arg := .value "auto|all", help := "structure-of-arrays layout: where it pays (auto) or for every array",
    set := fun o v => do
      let v ← oneOf ["auto", "all"] v
      pure { o with soaAll := o.soaAll || v == "all" } },
  { name := "allow-boxed", tier := .internal, needs := fun _ u => unboxedOnly u, help := "the @[unboxed] errors are warnings",
    set := fun o _ => pure { o with allowBoxed := true } },
  { name := "allow-rt", tier := .internal, needs := fun o _ => rtOnly o, help := "--runtime leaner: link what hpl cannot close from Lean's runtime and compiled code, with a warning, instead of failing",
    set := fun o _ => pure { o with allowRt := true } },
  { name := "timings", tier := .internal, help := "one time<TAB>phase<TAB>ms line per phase on stderr",
    set := fun o _ => pure { o with timings := true } },
  { name := "units", modes := [.compile], help := "move each library copy that needs nothing of its module to OUT.u/HASH.c, named by its content; OUT.u/HEAD.h is the head the units are compiled with, and OUT.units lists HEAD then the units",
    set := fun o _ => pure { o with units := true } },
  { name := "bignum", tier := .internal, arg := .value "lean|gmp", modes := importModes,
    help := "big-number slow paths from HplRt.Nat (lean) or a C shim over gmp (default lean with --runtime leaner)",
    set := fun o v => do pure { o with bignum := some (← oneOf ["lean", "gmp"] v) } },
  { name := "store", tier := .internal, arg := .value "DIR|off", modes := importModes,
    help := "the store of imported runtime-library declarations (default $LEANER_STORE, else $XDG_CACHE_HOME/hpl/store/v1 or ~/.cache/hpl/store/v1); off: none",
    set := fun o v => pure { o with store := some v } },
  { name := "clone-depth", tier := .internal, needs := cloneOnly, arg := .value "N", modes := importModes, help := "rounds of library copies (default unlimited)",
    set := fun o v => do pure { o with cloneDepth := some (← nat v) } },
  { name := "clone-threshold", tier := .internal, needs := cloneOnly, arg := .value "N", modes := importModes,
    help := "override automatic worker reuse by copying compatible callees up to N nodes (typed counts base LCNF, mono counts HPL IR)",
    set := fun o v => do pure { o with cloneThreshold := some (← nat v) } },
  { name := "conv-loop", tier := .internal, arg := .value "FILE", help := "append the O(n) conversions inside loops to FILE",
    set := fun o v => do pure { o with convLoop := some (← nonEmpty v) } },
  { name := "pass-cache-dump", tier := .internal, arg := .value "DIR", help := "write DIR/MODULE.HASH.tsv: a hash of each function before and after the passes",
    set := fun o v => pure { o with passCacheDump := some v } },
  { name := "dump-input", tier := .internal, arg := .value "PASS", modes := [.compile, .oracle], help := "write PASS.ir before the named pass runs, for leaner pass (also on a pass cache hit). With -T oracle -Z dump, keep only the dumped functions and their callees",
    set := fun o v => pure { o with dumpInput := some v } },
  { name := "dump-failure", tier := .internal, arg := .value "FILE", needs := fun o _ =>
      if o.dumpInput.isSome then some "choose either -Z dump-input or -Z dump-failure" else none,
    help := "write the failing pass input to FILE for leaner pass if compilation fails inside a pass",
    set := fun o v => do pure { o with dumpFailure := some (← nonEmpty v) } },
  { name := "dump", tier := .internal, arg := .value "STAGE", modes := [.oracle], help := "-T oracle: print, after every stage, the IR of each function whose name ends with the value (repeatable)",
    set := fun o v => pure { o with dump := o.dump.push v } },
  { name := "dump-form", tier := .internal, arg := .value "ir|repr", modes := [.oracle], help := "-T oracle: how -Z dump prints a function: ir (default) the IR text that leaner pass reads back, one line per statement, repr the Lean Repr of the Decl on one record line",
    set := fun o v => do pure { o with dumpForm := ← spelled DumpForm v } },
  { name := "types", tier := .internal, modes := [.oracle], help := "-T oracle: print, after every stage, the census of recorded Lean types (binders at any, flows the types break, binders the closing weakens; per binder for -Z dump names)",
    set := fun o _ => pure { o with types := true } },
  { name := "cast-check", tier := .internal, modes := [.oracle], help := "-T oracle: every stage runs with the cast check: a flagged operand's or a marked let's value that is not of its recorded type is a bug",
    set := fun o _ => pure { o with castCheck := true } },
  { name := "oracle-trace", tier := .internal, modes := [.oracle], help := "-T oracle: an oracle-phase line per phase and an oracle-trace line per case on stderr, no oracle cache",
    set := fun o _ => pure { o with oracleTrace := true } },
  { name := "no-bake", tier := .internal, modes := [.oracle], help := "-T oracle: the passes run without constant folding, as leaner -Z disable=consteval",
    set := fun o _ => pure { o with oracleNoBake := true } },
  { name := "certify", tier := .test, help := "the C asserts every fact EmitC reads", set := fun o _ => pure { o with certify := true } },
  { name := "check-own", tier := .test, help := "check the reference counts of the final IR statically; an error writes nothing",
    set := fun o _ => pure { o with checkOwn := true } },
  { name := "store-check", tier := .test, modes := importModes, needs := fun o _ => if o.store == some "off" then some "-Z store=off has no store" else none, help := "on a store hit compute the entry anyway and compare",
    set := fun o _ => pure { o with storeCheck := true } },
  { name := "pass-cache-check", tier := .test, needs := fun o _ => if o.passCache.isSome then none else some "it needs --pass-cache", help := "on a pass cache hit run the passes anyway and compare",
    set := fun o _ => pure { o with passCacheCheck := true } },
  { name := "ty-check", tier := .test, help := "check every layout predicate of Ty against its previous definition after the import and at every pass snapshot", set := fun o _ => pure { o with tyCheck := true, repReport := true } },
  { name := "edges", tier := .test, needs := fun o _ => if o.lower.isSome then none else some "it needs -Z lower", help := "with -Z lower: print one JSON line per conversion after the lower pass (decl, site, key, src, dst, mode, inLoop), one per binder the pass moves to its key's layout, per round trip it keeps, per binder whose key's layout is by value but stays an object (refused; boxedBy: a port that asks for the object, or the engine), per issue, and a summary", set := fun o _ => pure { o with edges := true } },
  { name := "rep-report", tier := .test, help := "print the ty-rep lines (repClass, repMismatch, variantRep, walkOffSite, leanRead, erasedSite, loopCount, loopSet, convStale) for the program after the passes, without the layout predicate checks of ty-check", set := fun o _ => pure { o with repReport := true } },
  { name := "c-model", tier := .test, help := "print the C model's counts on stderr: functions, modelled, unparsed", set := fun o _ => pure { o with cModel := true } },
  { name := "mutant-unique", tier := .test, arg := .value "M", help := "plant mutant M in the uniqueness checker",
    set := fun o v => do pure { o with mutantUnique := some (← nonEmpty v) } },
  { name := "mutant-perm", tier := .test, arg := .value "M", help := "plant mutant M (noguard) in -Z enable=inplace-perm",
    set := fun o v => do pure { o with mutantPerm := some (← nonEmpty v) } },
  { name := "oracle-code", tier := .test, modes := [.oracleCode], help := "print the hash of the oracle's code",
    set := fun o _ => pure { o with oracleCode := true } },
  { name := "sem-check", tier := .test, modes := [.semCheck], help := "compare Sem with Lean's evaluation on generated inputs for each function of FILE.lean and each primitive; exit 1 on a difference",
    set := fun o _ => pure { o with semCheck := true } },
  { name := "oracle", tier := .test, modes := [.oracle], help := "the per-pass oracle on FILE.lean", set := fun o _ => pure { o with oracle := true } },
  { name := "oracle-key", tier := .test, modes := [.oracle], help := "-T oracle: print the parts of the oracle's cache key",
    set := fun o _ => pure { o with oracleKey := true } },
  { name := "no-roots", tier := .test, modes := [.oracle], help := "-T oracle: run no function; only the checks of the stages (a planted bug, the look-behind check)",
    set := fun o _ => pure { o with noRoots := true } },
  { name := "cases", tier := .test, arg := .value "N", modes := [.oracle, .semCheck], help := "generated inputs per function (default 8)",
    set := fun o v => do pure { o with cases := some (← nat v) } },
  { name := "seed", tier := .test, arg := .value "S", modes := [.oracle, .semCheck], help := "the generator's seed (default 1)",
    set := fun o v => do pure { o with seed := some (← nat v) } },
  { name := "steps", tier := .test, arg := .value "N", modes := [.oracle], help := "the interpreter's steps per case (default 200000)",
    set := fun o v => do pure { o with steps := some (← nat v) } },
  { name := "oracle-threads", tier := .test, arg := .value "N", modes := [.oracle], help := "the fork/join model's thread limit (default 1)",
    set := fun o v => do pure { o with oracleThreads := some (← nat v) } },
  { name := "plant", tier := .test, arg := .value "PASS", modes := [.oracle, .semCheck], help := "plant a bug in PASS's output (-T sem-check: sem)",
    set := fun o v => pure { o with plant := some v } },
  { name := "oracle-main", tier := .test, arg := .rest, modes := [.oracle], help := "-T oracle: run main with the remaining arguments",
    set := fun o _ => pure o },
  { name := "check-log", tier := .test, arg := .value "FILE", modes := [.oracle], help := "append the oracle cache's check records to FILE",
    set := fun o v => pure { o with checkLog := some v } },
  { name := "oracle-cache", tier := .test, arg := .value "DIR", modes := [.oracle], help := "keep and reuse the oracle's results in DIR",
    set := fun o v => pure { o with oracleCache := some v } },
  { name := "check-commit", tier := .test, arg := .value "ID", modes := [.oracle], help := "the commit recorded with an oracle cache entry",
    set := fun o v => pure { o with checkCommit := some v } },
  { name := "driver", tier := .test, arg := .value "retry",
    help := "make the driver retry a compile that succeeded",
    set := fun o v => do pure { o with driverTest := some (← spelled DriverTest v) } }]

private def lookup (t : Tier) (n : String) : Option Spec := table.find? fun s => s.tier == t && s.name == n

private def commands : List (String × Mode) := [("cliffs", .cliffs), ("trace-export", .traceExport), ("profile-diff", .profileDiff), ("pass", .pass)]

private def apply (o : Opts) (s : Spec) (v : String) : Except String Opts :=
  match s.set { o with given := o.given.push s.name, inputs := if s.input then o.inputs.push v else o.inputs } v with
  | .ok o => .ok o
  | .error e => .error s!"{s.spell}: {e}"

private def tierOf (a : String) : Option Tier := if a == "-Z" then some .internal else if a == "-T" then some .test else none

def parse (args : List String) : Except String Opts := go {} args
where
  go (o : Opts) : List String → Except String Opts
    | [] => .ok o
    | a :: rest =>
      match tierOf a with
      | none =>
        if a == "--help" then go { o with help := some .user } rest
        else if a.startsWith "-" then
          match table.find? fun s => s.tier == .user && s.spell == a with
          | none => .error s!"{a}: no such option (--help lists them)"
          | some s => match s.arg, rest with
            | .value _, v :: rest => do go (← apply o s v) rest
            | .value m, [] => .error s!"{a} {m}: the value is missing"
            | _, rest => do go (← apply o s "") rest
        else
          let cmd := o.files.isEmpty && (List.lookup a commands).isSome
          go { o with files := o.files.push a, inputs := if cmd then o.inputs else o.inputs.push a } rest
      | some t => match rest with
      | nv :: rest =>
        let (n, v?) := match nv.splitOn "=" with
          | n :: v :: vs => (n, some ("=".intercalate (v :: vs)))
          | _ => (nv, none)
        if n == "help" then go { o with help := some t } rest else
        match lookup t n, v? with
        | none, _ => .error s!"{a} {n}: no such option (`{a} help` lists them)"
        | some s, none => match s.arg with
          | .flag => do go (← apply o s "") rest
          | .value m => .error s!"{s.spell}={m}: the value is missing"
          | .rest => do pure { (← apply o s "") with oracleMain := some rest }
        | some s, some v => match s.arg with
          | .value _ => do go (← apply o s v) rest
          | _ => .error s!"{s.spell} takes no value"
      | [] => .error s!"{a} needs NAME or NAME=VALUE (`{a} help` lists them)"
  termination_by l => l.length

def Opts.unused (o : Opts) (unbox : Bool) : Except String Unit := do
  for n in o.given do
    if let some s := table.find? (·.name == n) then
      if let some why := s.needs o unbox then throw s!"{s.spell} has no effect: {why}"

def Opts.mode (o : Opts) : Except String Mode := do
  let cmd := o.files[0]? >>= (List.lookup · commands)
  let flags : List (Bool × Mode) := [(o.trustSurface, .trustSurface),
    (!o.checkHeaders.isEmpty, .checkHeader), (o.oracleCode, .oracleCode), (o.semCheck, .semCheck), (o.oracle, .oracle),
    (o.top.isSome && cmd != some .cliffs, .top), (o.cHeader.isSome && o.out.isNone && cmd.isNone, .cHeader)]
  let m ← match cmd.toList ++ (flags.filter (·.1)).map (·.2) with
    | [] => pure Mode.compile
    | [m] => pure m
    | m :: m' :: _ => throw s!"{m.name} and {m'.name} are separate modes"
  if let some t := o.target then
    if t.bits == 32 && m == .oracle then
      throw s!"{m.name} on {t.name}: the model (Hpl/Sem/Interp.lean) is Lean on a 64-bit word; on a 32-bit target use TARGET={t.name} tests/fuzz/fuzz.sh"
  if o.levels.contains 0 && o.levels.contains 1 then throw "-O0 and -O1 together: the last one would win; give one"
  for n in o.given do
    if let some s := table.find? (·.name == n) then
      unless s.modes.contains m do throw s!"{s.spell} does not apply to {m.name}"
  return m

def Opts.onlyKinds (o : Opts) : List String :=
  if o.expectWrite || ((o.expect.isSome) && !o.report && o.out.isNone) then ["expect"]
  else o.only.toList.flatMap (·.splitOn ",")

def Opts.reportOn (o : Opts) : Bool := o.report || ((o.expect.isSome || o.expectWrite) && o.out.isNone)

def Opts.rep (o : Opts) : Option Bool := if o.reportOn || o.json then some o.json else none

inductive ToolchainLayout where
  | native | linkedLean | sharedLean
  deriving BEq, Repr, Inhabited, Hashable

derive_spell ToolchainLayout

instance : OptVal ToolchainLayout where
  put k v o := o.set k v.name
  get o k d := ((o.get? k).bind Spell.find?).getD d

structure LayoutPolicy where
  toolchainLayout : ToolchainLayout := .native
  int : Bool := true
  sum : Bool := true
  cellStruct : Bool := true
  recField : Bool := true
  sumProd : Bool := true
  stride : Bool := true
  deriving Inhabited, BEq, Repr, Hashable

def LayoutPolicy.ofOff (off : Knob → Bool) (unbox : Bool) : LayoutPolicy :=
  { int := unbox && !off .int, sum := !off .sum, cellStruct := !off .cellstruct, recField := !off .recfield,
    sumProd := !off .sumprod, stride := !off .stride }

def LayoutPolicy.of (fl : Flags) (unbox : Bool) : LayoutPolicy := .ofOff fl.off unbox

derive_options LayoutPolicy `hpl
attribute [inline] LayoutPolicy.ofOptions

structure FrontOptions extends LayoutPolicy where
  copy : Bool := true
  modes : Bool := true
  cloneArr : Bool := true
  cloneDepth : Option Nat := none
  cloneThreshold : Option Nat := none
  inline : Bool := true
  unbox : Bool := true
  rtHpl : Bool := true
  native : Bool := true
  nameRules : Bool := true
  rt : Bool := true
  rtPerms : Bool := false
  rtPar : Bool := false
  rtTask : Bool := false
  rtAlloc : Bool := true
  platform : String := ""
  bignum : String := ""
  store : String := ""
  storeCheck : Bool := false
  deriving Inhabited, BEq, Repr

derive_options FrontOptions `hpl

structure FrontCfg extends FrontOptions where
  target : Target.Target := Target.host
  deriving Inhabited, BEq, Repr

def FrontCfg.toOptions (c : FrontCfg) (o : Lean.Options := {}) : Lean.Options :=
  (c.toFrontOptions.toOptions o).set `hpl.target c.target.name

def FrontCfg.ofOptions (o : Lean.Options) : Except String FrontCfg := do
  let target ← match o.find? `hpl.target with
    | none => pure Target.host
    | some (.ofString name) =>
      let some t := Spell.find? name | throw s!"leaner: unknown target {name}"
      pure t
    | some _ => throw "leaner: expected a target name"
  return { toFrontOptions := .ofOptions o, target }

structure LinkOpts where
  runtime : Runtime := .leaner
  alloc : Alloc := .leaner
  platform : Option String := none
  stack : Option Nat := none
  threads : Option Nat := none
  ffi : Array String := #[]
  roots : Array String := #[]
  abortOnPanic : Bool := false
  allowRt : Bool := false
  closed : Bool := false
  deriving Inhabited, ToJson

structure OutOpts where
  report : Option (String × Bool) := none
  profile : Option String := none
  dbg : Option String := none
  dumpDir : Option String := none
  convLoop : Option String := none
  expect : Option String := none
  passCache : Option String := none
  trace : Option (List String) := none
  explain : Bool := false
  timings : Bool := false
  expectWrite : Bool := false
  units : Bool := false
  split : Nat := 0
  auto : Nat × Bool := (0, false)
  defer : List (String × Nat) := []
  diag : String × Bool := ("", false)
  own : Option Bool := none
  only : List String := []
  tyCheck : Bool := false
  repReport : Bool := false
  edges : Bool := false
  deriving Inhabited

structure TestOpts where
  mutantUnique : Option UniqueMutant := none
  mutantPerm : Option PermMutant := none
  certify : Bool := false
  passCacheCheck : Bool := false
  cModel : Bool := false
  deriving Inhabited

def TestOpts.onlyRemovesRefusals (t : TestOpts) : Prop :=
  let u : TestOpts := { t with certify := false, passCacheCheck := false, cModel := false }
  u = {} ∨ u = { mutantUnique := some .elem }

structure Config where
  unbox : Bool := true
  lower : Option Nat := none
  flags : Flags := {}
  frontOptions : FrontOptions := {}
  link : LinkOpts := {}
  out : OutOpts := {}
  test : TestOpts := {}
  deriving Inhabited

def Config.target (c : Config) : Target.Target := c.flags.targetOrHost

def Config.front (c : Config) : FrontCfg := { toFrontOptions := c.frontOptions, target := c.target }

def Config.edges (c : Config) : Bool := c.out.explain || c.link.closed || c.link.runtime == .leaner

def Opts.outOpts (o : Opts) : OutOpts :=
  let file := (o.files[0]?).getD ""
  let own := o.explain && o.out.isNone && !o.reportOn
  let passCache := if o.cacheBlock.isSome then none else o.passCache.map fun d =>
    if o.typed then (System.FilePath.mk d / "typed").toString else d
  { report := if own then none else o.rep.map (file, ·), profile := if o.profile then some file else none,
    dbg := if o.debug then some file else none, dumpDir := o.passCacheDump,
    convLoop := o.convLoop, expect := o.expect, passCache, trace := o.trace.map (·.toList),
    explain := o.explain && !own, timings := o.timings, expectWrite := o.expectWrite, units := o.units,
    split := ((o.split.getD "0").toNat?).getD 0,
    auto := if o.split == some "auto" then (if o.levels.contains 0 then 1048576 else 131072, o.levels.contains 0) else (0, false),
    defer := o.deferFree.toList, diag := (file, o.json), own := if own then some o.json else none, only := o.onlyKinds,
    tyCheck := o.tyCheck, repReport := o.repReport, edges := o.edges }

def Opts.bignumName (o : Opts) : String :=
  o.bignum.getD (if o.runtime == .leaner then "lean" else ({} : FrontCfg).bignum)

def Opts.config (o : Opts) (attrs : List Attr) : Config :=
  let attrs := (if o.strictLayout then [.strictLayout] else []) ++ attrs
  let level : OptLevel := match o.levels.back? with | some 0 => .o0 | some 1 => .o1 | _ => .full
  let uniform := level.uniform attrs
  let unbox := !(o.noUnbox || uniform)
  let flags : Flags := {
    disabled := o.disabled.toList ++ Target.knobsOff (o.target.getD Target.host).bits ++ level.off attrs, exp := o.exp.toList,
    level, soaAll := o.soaAll, strictLayout := o.strictLayout,
    allowBoxed := o.allowBoxed, strict := o.strict, checkOwn := o.checkOwn, target := o.target }
  let rtHpl := o.runtime == .leaner
  let alloc := o.allocator.getD (if rtHpl then .leaner else .mimalloc)
  let d : FrontOptions := {}
  let toolchainLayout : ToolchainLayout :=
    if rtHpl then .native
    else if o.typed then .sharedLean
    else if !o.closed && !o.strict && o.cloneDepth.isNone && o.cloneThreshold.isNone then .linkedLean
    else .native
  let copy := !o.disabled.contains .clone && !(uniform && toolchainLayout == .linkedLean)
  let frontOptions : FrontOptions := {
    toLayoutPolicy := { LayoutPolicy.of flags unbox with toolchainLayout }, copy, modes := !flags.off .unique, cloneArr := !(flags.off .clone || !unbox),
    cloneDepth := o.cloneDepth, cloneThreshold := o.cloneThreshold, inline := !flags.off .inline, unbox, rtHpl,
    native := !flags.off .native, nameRules := !flags.off .namerules, rt := !flags.off .rtlib, rtPerms := flags.on .inplacePerm,
    rtPar := flags.on .parRt, rtTask := flags.on .taskRt, rtAlloc := alloc == .leaner, platform := o.platform.getD d.platform,
    bignum := o.bignumName,
    store := o.store.getD d.store, storeCheck := o.storeCheck }
  let out := o.outOpts
  { unbox, lower := o.lower, flags, frontOptions, out,
    link := { runtime := o.runtime, alloc, platform := o.platform, stack := o.stack, threads := o.threads, ffi := o.ffi, roots := o.roots,
              abortOnPanic := o.abortOnPanic, allowRt := o.allowRt, closed := o.closed }
    test := { mutantUnique := o.mutantUnique.bind Spell.find?, mutantPerm := o.mutantPerm.bind Spell.find?, certify := o.certify,
              passCacheCheck := o.passCacheCheck, cModel := o.cModel } }

def Config.layoutKey (c : Config) : String :=
  let ks : List Knob := [.soa, .sum, .int, .stride, .cellstruct, .recfield, .sumprod]
  ",".intercalate (dedup ((c.flags.disabled.filter ks.contains).map Knob.name ++ (if c.flags.soaAll then ["soa=all"] else []) ++
    (if c.front.toolchainLayout == .native then [] else [c.front.toolchainLayout.name]) ++ (c.flags.target.map ("target=" ++ ·.name)).toList ++ (if c.unbox then [] else ["no-unbox"]) ++ (c.lower.map (s!"lower={·}")).toList).mergeSort)

private def Spec.usage (s : Spec) : String :=
  s.spell ++ match s.arg, s.tier with
    | .flag, _ => ""
    | .value m, .user => " " ++ m
    | .value m, _ => "=" ++ m
    | .rest, _ => " ARG..."

private def Spec.line (s : Spec) : String := s!"  {s.usage}: {s.help}"

def help (t : Tier) : String :=
  let head := match t with
    | .user => "usage: leaner FILE.lean (-o OUT.c | --report | --explain) [OPTION ...]\n" ++
      "       leaner FILE.lean --c-header H | --check-header H ... | --trust-surface | --top N PROFILE\n" ++
      "       leaner cliffs PROFILE [PROFILE] [--top N] | leaner trace-export TRACE | leaner profile-diff A B\n" ++
      "       leaner pass PASS[,PASS...] FILE.ir [-o OUT.ir] [-Z disable=K] | leaner pass list\n" ++
      "options (-Z help: internal and debug options; -T help: test hooks):"
    | .internal => "internal and debug options, -Z NAME or -Z NAME=VALUE:"
    | .test => "usage: leaner FILE.lean -T oracle [OPTION ...] | leaner FILE.lean -T sem-check [OPTION ...] | leaner -T oracle-code\n" ++
      "test hooks, -T NAME or -T NAME=VALUE:"
  "\n".intercalate (head :: (table.filter (·.tier == t)).map Spec.line)

def usage (msg : String) : List String :=
  [s!"leaner: {msg}", help .user,
   "note: hpl is not `lean`: it takes only the arguments above. A file whose elaboration runs IO.appPath (an #eval that spawns the running frontend) is unsupported under leaner: compile that file with `lean -c`."]

inductive HplCmd where
  | compile
  | trustSurface (file : String)
  | cHeader (file : String)
  | checkHeader (file : String)
  | top (profile : String)
  | cliffs (report : String) (profile : Option String)
  | traceExport (trace : String)
  | profileDiff (a b : String)
  | pass (passes : String) (file : Option String)
  deriving BEq, Inhabited

inductive CheckCmd where
  | oracleCode
  | semCheck (file : String)
  | oracle (file : String)
  deriving BEq, Inhabited

inductive Cmd where
  | hpl (c : HplCmd)
  | check (c : CheckCmd)
  deriving BEq, Inhabited

def Cmd.needsLean : Cmd → Bool
  | .hpl (.top _) | .hpl (.cliffs ..) | .hpl (.traceExport _) | .hpl (.profileDiff ..) | .hpl (.pass ..) | .check .oracleCode => false
  | _ => true

def Opts.settings (o : Opts) : Except String Unit := do
  if o.typed then
    for s in table do
      if o.given.contains s.name && (["store-check", "driver"].contains s.name ||
          (o.oracle && ["clone-depth", "clone-threshold"].contains s.name)) then
        throw s!"-Z typed does not support {s.spell}"
    if o.store.any (· != "off") then throw "-Z typed does not support the runtime declaration store"
  let hplRt := o.runtime == .leaner
  if let some t := o.target then
    if t.bits == 32 && o.bignumName == "gmp" then
      throw s!"-Z bignum=gmp on {t.name}: hpl's gmp glue is written for 64-bit limbs (Hpl/Base/Bignum.lean); use -Z bignum=lean"
    if !t.platforms.contains "linux" && !hplRt then
      throw s!"--target {t.name} needs --runtime leaner (Lean's runtime is not built for it)"
    if t.bits == 32 && !hplRt then
      throw s!"--target {t.name} needs --runtime leaner (lean.h's static 64-bit scalars on a 32-bit target: Hpl/Back/RtC.lean)"
    let plat := o.platform.getD (t.platforms.headD "linux")
    if hplRt && !t.platforms.contains plat then
      throw s!"--platform {plat} does not run on --target {t.name} (its platforms: {" ".intercalate t.platforms})"

def Opts.cmd (o : Opts) (m : Mode) : Except String Cmd := do
  let one : Except String String := match o.files.toList with
    | [f] => pure f
    | _ => throw s!"{m.name}: one FILE"
  let rest := o.files.toList.drop 1
  match m with
  | .compile =>
    o.settings
    let kinds := o.only.toList.flatMap (·.splitOn ",")
    if !o.only.isEmpty && (!o.report || kinds.any (!reportKinds.contains ·)) then
      throw s!"--only KIND[,KIND]: with --report, kinds {", ".intercalate reportKinds}"
    if o.leanOut.isSome && o.out.isNone then throw "--lean-out BASE needs -o"
    let [_] := o.files.toList | throw "one FILE.lean"
    if o.out.isNone && o.rep.isNone && !o.explain then throw "-o OUT.c, --report or --explain"
    if o.profile && (o.rep.isSome || o.split.isSome) then throw "--profile and --trace take no --report and no --split"
    return .hpl .compile
  | .trustSurface => return .hpl (.trustSurface (← one))
  | .cHeader => return .hpl (.cHeader (← one))
  | .checkHeader => return .hpl (.checkHeader (← one))
  | .top => return .hpl (.top (← one))
  | .cliffs => match rest with
    | [a] => return .hpl (.cliffs a none)
    | [a, b] => return .hpl (.cliffs a (some b))
    | _ => throw "cliffs PROFILE [PROFILE]"
  | .traceExport => match rest with
    | [f] => return .hpl (.traceExport f)
    | _ => throw "trace-export TRACE"
  | .profileDiff => match rest with
    | [a, b] => return .hpl (.profileDiff a b)
    | _ => throw "profile-diff A B"
  | .pass => match rest with
    | ["list"] => return .hpl (.pass "list" none)
    | [ps, f] =>
      o.unused (o.config []).unbox
      return .hpl (.pass ps (some f))
    | _ => throw "pass PASS[,PASS...] FILE.ir, or pass list"
  | .oracleCode =>
    unless o.files.isEmpty do throw "-T oracle-code takes no FILE"
    return .check .oracleCode
  | .semCheck =>
    if o.plant.any (· != "sem") then throw "-T sem-check: -T plant=sem only"
    return .check (.semCheck (← one))
  | .oracle =>
    o.settings
    let c := o.config []
    o.unused c.unbox
    if let some k := c.flags.disabled.find? (![Knob.sum, .untyped].contains ·) then throw s!"-T oracle: -Z disable=sum or untyped only, not {k.name}"
    if let some t := c.flags.target then throw s!"-T oracle: -Z disable=sum or untyped only, not target={t.name}"
    return .check (.oracle (← one))

end Hpl.Options
