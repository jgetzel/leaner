import Harness.Base
import Hpl.Front.Import.RtEntry
import Lean.Data.Json
import Std.Data.HashSet.Basic

open System Harness.Base
open Lean (Json)

namespace Harness.RtTable

abbrev Pat := List Char → List (List Char)

def lit (s : String) : Pat := fun cs => if s.toList.isPrefixOf cs then [cs.drop s.length] else []

def seqP : List Pat → Pat
  | [] => fun cs => [cs]
  | p :: ps => fun cs => (p cs).flatMap (seqP ps)

def altP (ps : List Pat) : Pat := fun cs => ps.flatMap (· cs)

def alts (xs : List String) : Pat := altP (xs.map lit)

def optP (p : Pat) : Pat := altP [seqP [], p]

def runOf (f : Char → Bool) : Pat := fun cs => (List.range ((cs.takeWhile f).length + 1)).map cs.drop

def charP (f : Char → Bool) : Pat := fun cs => match cs with
  | c :: r => if f c then [r] else []
  | [] => []

def notP (p : Pat) : Pat := fun cs => if (p cs).isEmpty then [cs] else []

def eos : Pat := fun cs => if cs.isEmpty then [cs] else []

def digits : Pat := runOf Char.isDigit

def wordRun : Pat := runOf wordCh

def anyP : Pat := runOf fun _ => true

def zLean (xs : List String) : Pat := seqP [lit "_ZN4lean", digits, alts xs]

def matchesP (p : Pat) (s : String) : Bool := !(p s.toList).isEmpty

def ioGetters : List String :=
  ([Hpl.Rt.Group.console, .handle, .stdin].flatMap (·.leanSyms)).filter (·.startsWith "lean_get_")

def areas : List (String × Pat) := [
  ("apply", alts ["lean_apply", "lean_closure_max_args"]),
  ("alloc", altP [seqP [lit "lean_alloc", notP (lit "_mpz")], alts ["lean_free", "lean_small", "lean_inc_heartbeat", "lean_alloc_small", "lean_mi_"],
    zLean ["alloc", "small", "page", "heap", "segment"],
    alts ["malloc", "free", "calloc", "realloc", "posix_memalign", "aligned_alloc", "operator new", "operator delete", "_Znwm", "_ZdlPv", "_int_", "cfree"],
    seqP [optP (lit "_"), lit "mi_"], lit "je_"]),
  ("rc", altP [alts ["lean::lean_del", "lean_del"], seqP [lit "lean::", anyP, alts ["_mark", "mark_"]], alts ["lean_dec_ref", "lean_del", "lean_mark", "lean_inc_ref"],
    seqP [lit "lean_dec", notP (lit "ode")], alts ["lean_inc", "lean_mk_cnstr", "lean_runtime_mark", "lean_runtime_forget"], zLean ["del", "mark", "dec", "inc"]]),
  ("nat-int", altP [lit "lean_nat", seqP [lit "lean_int", notP (lit "ernal")],
    alts ["lean_cstr_to_nat", "lean_cstr_to_int", "lean_big", "lean_usize", "lean_uint64_of_big", "lean_uint32_of_big"],
    seqP [lit "lean_uint", digits, lit "_of_big_nat"], alts ["lean_int64", "lean_isize"], seqP [lit "lean_uint", digits, lit "_of_nat"],
    alts ["lean_float_of_nat", "lean_float_of_scientific"], seqP [lit "lean_float_to", notP (lit "_string")],
    alts ["lean_scientific", "lean_float_of_bits", "lean_float32", "lean_float_to_bits", "lean_float_frexp", "lean_float_scaleb", "lean_float_is",
      "lean_max_small_nat", "lean_alloc_mpz", "lean_extract_mpz"],
    zLean ["mpz", "nat", "int"], alts ["__gmp", "mpn_", "mpz_", "lean_mpz"]]),
  ("hash", altP [lit "lean::hash", zLean ["hash"],
    alts ["lean_string_hash", "lean_uint64_mix_hash", "lean_usize_mix_hash", "lean_name_hash", "lean_hash", "lean_slice_hash"]]),
  ("string", altP [seqP [lit "lean::", alts ["validate_utf8", "utf8", "next_utf8", "string", "push_unicode", "get_utf8"]],
    alts ["lean_string", "lean_mk_string", "lean_mk_ascii_string", "lean_copy_string", "lean_decode_lossy_utf8", "lean_utf8", "lean_string_utf8",
      "lean_substring", "lean_str", "lean_nat_repr", "lean_float_to_string"],
    zLean ["string", "utf8"]]),
  ("array", alts ["lean_array", "lean_copy_expand", "lean_mk_array", "lean_byte_array", "lean_float_array", "lean_copy_byte", "lean_copy_float",
    "lean_copy_sarray", "lean_sarray", "lean_byteslice", "lean_slice", "lean_ensure_exclusive", "lean_list_to_array", "lean_array_mk", "lean_copy_array"]),
  ("thunk", alts ["lean_thunk", "lean_mk_thunk", "lean_thunk_pure"]),
  ("task", altP [alts ["lean_task", "lean_io_as_task", "lean_io_wait", "lean_io_cancel", "lean_io_map_task", "lean_io_bind_task", "lean_io_get_task",
      "lean_io_check_canceled", "lean_promise", "lean_io_promise"],
    seqP [lit "lean_io_base", wordRun, lit "mutex"], alts ["lean_io_condvar", "lean_io_get_tid"], zLean ["task"],
    alts ["lean_io_has_finished", "pthread", "__pthread", "futex", "clone", "sem_", "lean_io_get_num_heartbeats"]]),
  ("st-ref", alts ["lean_st_ref", "lean_io_ref", "lean_st_"]),
  ("panic", alts ["lean_panic", "lean_internal_panic", "lean_notify_assert", "lean_sorry", "lean_dbg", "lean_backtrace", "lean_set_panic"]),
  ("init", altP [alts ["lean_initialize", "initialize_", "lean_init", "lean_set_exit", "lean_io_mark_end_initialization", "lean_io_initializing",
      "lean_run_main", "lean_run_init", "lean_run_mod_init", "lean_setup_args"],
    seqP [lit "lean_", charP wordCh, wordRun, lit "_once_cold"], alts ["lean_system_platform", "lean_internal", "_start", "_init", "_fini", "__libc_start"],
    seqP [lit "main", eos], alts ["_dl_", "__cxa", "__static_init", "lean_register", "lean_finalize"]]),
  ("io", altP [seqP [alts ioGetters, eos], alts ["lean_io", "lean_decode_io", "lean_decode_uv_error", "lean_uv_", "lean_mk_io", "lean_stream",
    "lean_mk_file", "lean_io_prim", "lean_io_error", "lean_chmod", "read", "write", "open", "close", "fwrite", "fread", "fflush", "fputs", "puts",
    "printf", "fprintf", "__libc_", "_IO_", "__GI_", "clock", "gettimeofday", "nanosleep", "getenv", "lean_io_getenv", "uv_"]]),
  ("mem-libc", altP [alts ["mem", "str", "__mem", "__str", "__wmem", "__wcs", "__libc_"],
    seqP [optP (lit "_"), optP (lit "_"), alts ["avx", "evex", "sse", "erms"]],
    alts ["bcmp", "memcpy", "memmove", "memset", "__memcpy", "__memmove", "__memset"]]),
  ("c++-std", alts ["std::", "operator ", "__cxa", "__gxx", "_Unwind", "__dynamic_cast", "typeinfo"]),
  ("math-libc", alts ["sin", "cos", "tan", "exp", "log", "pow", "sqrt", "fmod", "floor", "ceil", "round", "trunc", "atan", "asin", "acos", "__ieee754",
    "__sin", "__cos", "__exp", "__log", "__pow", "cbrt", "hypot", "fabs", "ldexp", "frexp", "scalb"])]

def area (s : String) : String :=
  if s == "lean_g_tls" then "alloc" else
    match areas.find? fun (_, p) => matchesP p s with
    | some (a, _) => a
    | none => if s.startsWith "lean" then "lean-other" else "other"

def byArea : List (String × String) := [("apply", "emitted"), ("alloc", "alloc"), ("rc", "emitted"), ("nat-int", "hplrt"), ("hash", "hplrt"),
  ("string", "hplrt"), ("array", "hplrt"), ("thunk", "emitted"), ("task", "hplrt"), ("st-ref", "emitted"), ("panic", "hplrt"), ("init", "emitted"),
  ("mem-libc", "platform"), ("math-libc", "platform")]

def ioNone (s : String) : Bool :=
  s.startsWith "uv_" || ["_uv_", "process", "spawn", "child", "pipe", "signal", "tcp", "udp", "dns", "socket", "_net_", "async"].any (has s ·)

def ioHplrt (s : String) : Bool :=
  ioGetters.contains s || ["handle", "stream", "decode_io", "mk_io", "io_error", "io_result", "io_prim_put_str", "io_timeit", "create_temp",
    "hard_link", "lean_chmod"].any (has s ·)

def release : List String := ["lean_dec_ref_cold", "lean_inc_ref_huge_n", "lean_mark_mt", "lean_mark_persistent", "lean_runtime_mark_multi_threaded",
  "lean_runtime_mark_persistent", "lean_runtime_forget", "lean_object_byte_size", "lean_object_data_byte_size", "lean_register_external_class"]

def provider (s a : String) : String :=
  if s == "lean_inc_heartbeat" then "emitted"
  else if s == "lean_name_eq" || release.contains s then "hplrt"
  else if a == "io" then (if ioNone s then "none" else if ioHplrt s then "hplrt" else "platform")
  else ((byArea.find? (·.1 == a)).map (·.2)).getD "none"

def ident (s : String) : Bool :=
  match s.toList with
  | c :: r => (c.isAlpha || c == '_') && r.all wordCh && !s.startsWith "_Z"
  | [] => false

def sortedUnique (xs : Array String) : List String :=
  (xs.qsort (· < ·)).toList.foldr (fun s acc => if acc.head? == some s then acc else s :: acc) []

def defined (lib : FilePath) : IO (Array String) := do
  let r ← exec "nm" #["--defined-only", "--extern-only", lib.toString]
  return ((lns r.out).filterMap fun l => match (String.ofList (l.toList.map fun c => if c.isWhitespace then ' ' else c)).splitOn " " |>.filter (· != "") with
    | [_, _, s] => if ident s then some s else none
    | _ => none).toArray

def key (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null

def str? (j : Json) (k : String) : Option String := (key j k).getStr?.toOption

def kids (j : Json) : Array Json := (key j "inner").getArr?.toOption.getD #[]

def atLoc (st : String) (l : Json) : String :=
  [l, key l "spellingLoc", key l "expansionLoc"].foldl (fun st x => (str? x "file").getD st) st

def atNode (st : String) (n : Json) : String :=
  let r := key n "range"
  [key n "loc", key r "begin", key r "end"].foldl atLoc st

partial def after (st : String) (n : Json) : String := (kids n).foldl after (atNode st n)

def tops (tu : Json) : Array (String × Json) := Id.run do
  let mut st := ""
  let mut out := #[]
  for d in kids tu do
    out := out.push (atLoc st (key d "loc"), d)
    st := after st d
  return out

def implicit (d : Json) : Bool := match key d "isImplicit" with
  | .bool b => b
  | _ => false

def hasBody (d : Json) : Bool := (kids d).any (str? · "kind" == some "CompoundStmt")

def target (vars : Std.HashSet String) (r : Json) : Array String :=
  match str? r "kind", str? r "name" with
  | some "FunctionDecl", some g => #[g]
  | some "VarDecl", some g => if vars.contains ((str? r "id").getD "") then #[g] else #[]
  | _, _ => #[]

partial def refsIn (vars : Std.HashSet String) (j : Json) : Array String :=
  match j with
  | .arr xs => xs.foldl (· ++ refsIn vars ·) #[]
  | .obj kv =>
    let here := if str? j "kind" == some "DeclRefExpr" then target vars (key j "referencedDecl") else #[]
    kv.foldl (fun acc _ v => acc ++ refsIn vars v) here
  | _ => #[]

structure Facts where
  edges : Array String
  declared : Array String
  defined : Array String
  inline : Array String := #[]

def facts (dir : String) (tu : Json) : Facts := Id.run do
  let ts := tops tu
  let vars : Std.HashSet String := ts.foldl (fun s (_, d) => if str? d "kind" == some "VarDecl" then s.insert ((str? d "id").getD "") else s) {}
  let mut r : Facts := { edges := #[], declared := #[], defined := #[] }
  for (file, d) in ts do
    unless file.startsWith dir && !implicit d do continue
    let isStatic := str? d "storageClass" == some "static"
    match str? d "kind", str? d "name" with
    | some "FunctionDecl", some f =>
      if hasBody d then
        r := { r with defined := r.defined.push f, inline := r.inline.push f, edges := r.edges ++ ((refsIn vars d).filter (· != f)).map (s!"{f}\t{·}") }
      else if !isStatic then r := { r with declared := r.declared.push f }
    | some "VarDecl", some v =>
      if isStatic then pure ()
      else if str? d "storageClass" == some "extern" && (str? d "init").isNone then r := { r with declared := r.declared.push v }
      else r := { r with defined := r.defined.push v }
    | _, _ => pure ()
  return r

def systemIncludes : IO (Array String) := do
  let r ← ok (← exec "cc" #["-E", "-v", "-x", "c", "/dev/null"]) "cc -E -v"
  let inc := ((lns r.err).dropWhile (!·.startsWith "#include <...>")).takeWhile (!·.startsWith "End")
  return (inc.filter (fun l => l.startsWith " /" && has l "glibc")).toArray.flatMap fun l => #["-isystem", l.trimAscii.toString]

def headerFacts (pfx : FilePath) : IO (List String × List String × List String × List String) := do
  let sys ← systemIncludes
  let dir := (pfx / "include" / "lean").toString ++ "/"
  IO.FS.withTempDir fun tmp => do
    let src := tmp / "lean.c"
    IO.FS.writeFile src "#include <lean/lean.h>\n"
    let mut all : Facts := { edges := #[], declared := #[], defined := #[] }
    let mut nd : Array String := #[]
    for flags in [#["-DNDEBUG"], #[]] do
      let r ← ok (← exec (pfx / "bin" / "clang").toString
        (#["-fsyntax-only", "-Xclang", "-ast-dump=json"] ++ flags ++ #["-I", (pfx / "include").toString, "-isystem", (pfx / "include" / "clang").toString] ++ sys ++ #[src.toString])) "clang -ast-dump=json lean.h"
      match Json.parse r.out with
      | .ok tu =>
        let f := facts dir tu
        if nd.isEmpty then nd := f.edges
        all := { edges := all.edges ++ f.edges, declared := all.declared ++ f.declared, defined := all.defined ++ f.defined, inline := all.inline ++ f.inline }
      | .error e => fail s!"clang -ast-dump=json lean.h: not JSON: {e}"
    let abi := all.declared.filter (!all.defined.contains ·)
    must (!all.edges.isEmpty && !abi.isEmpty) "clang -ast-dump=json lean.h: no header facts"
    let ndebug := sortedUnique nd
    return (ndebug, (sortedUnique all.edges).filter (!ndebug.contains ·), sortedUnique abi, sortedUnique all.inline)

def escape (t : String) : String :=
  String.join (t.toList.map fun
    | '\\' => "\\\\"
    | '"' => "\\\""
    | '\t' => "\\t"
    | '\n' => "\\n\\\n"
    | c => c.toString)

def path : FilePath := "Hpl" / "Back" / "RtTable.lean"

def main (args : List String) : IO UInt32 := do
  let pfx := (← runOk "lean --print-prefix" "lean" #["--print-prefix"]).trimAscii.toString
  let version := (← runOk "lean --version" "lean" #["--version"]).trimAscii.toString
  let lib : FilePath := pfx / "lib" / "lean"
  let rt ← defined (lib / "libleanrt.a")
  let cpp ← defined (lib / "libleancpp.a")
  let exports := sortedUnique (rt ++ cpp)
  let source (s : String) := if rt.contains s then "S" else "C"
  let (edges, debugEdges, abi, inl) ← headerFacts pfx
  let text := String.join (exports.map fun s => s!"{source s}\t{s}\t{area s}\t{provider s (area s)}\n")
    ++ String.join (edges.map fun e => s!"H\t{e}\n") ++ String.join (debugEdges.map fun e => s!"A\t{e}\n") ++ String.join (abi.map fun d => s!"D\t{d}\n") ++ String.join (inl.map fun f => s!"I\t{f}\n")
  let out := s!"module\n\npublic section\n\nnamespace Hpl.RtTable\n\nprivate def toolchain : String := \"{version}\"\n\ndef text : String := \"{escape text}\"\n\nend Hpl.RtTable\n"
  if args.contains "--check" then
    let cur := (← (IO.FS.readFile path).toBaseIO).toOption.getD ""
    if cur != out then
      IO.eprintln "rt-table: Hpl/Back/RtTable.lean is not what lake exe hpltest --rt-table gives for this toolchain: run it and commit the file"
      return 1
    IO.println s!"rt-table: ok symbols={exports.length} edges={edges.length} abi={abi.length}"
  else
    IO.FS.writeFile path out
    IO.println s!"rt-table: wrote {path} symbols={exports.length} edges={edges.length} abi={abi.length}"
    let as := (exports.map area).eraseDups.toArray.qsort (· < ·)
    IO.println (" ".intercalate (as.toList.map fun a => s!"{a}={(exports.filter (area · == a)).length}"))
  return 0

end Harness.RtTable
