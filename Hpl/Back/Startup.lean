module

public import Hpl.Back.C
import Hpl.Back.EmitC.Names
import Hpl.Back.RtStart
import Hpl.Front.Import.RtEntry
import Gear.CText
import Lean.Compiler.NameDemangling
open Gear

public section

open Lean

namespace Hpl.Startup
open EmitC

def runtimeCallsInit : List String :=
  ["lean_array_to_list_impl", "lean_io_eprintln", "lean_io_error_to_string", "lean_list_to_array", "lean_stream_of_handle",
   "lean_mk_io_user_error", "lean_nat_extended_gcd_fallback"] ++
  (["already_exists", "already_exists_file", "eof", "hardware_fault", "illegal_operation", "inappropriate_type",
    "inappropriate_type_file", "interrupted", "invalid_argument", "invalid_argument_file", "no_file_or_directory", "no_such_thing",
    "no_such_thing_file", "other_error", "permission_denied", "permission_denied_file", "protocol_error", "resource_busy",
    "resource_exhausted", "resource_exhausted_file", "resource_vanished", "time_expired", "unsatisfied_constraints",
    "unsupported_operation"].map ("lean_mk_io_error_" ++ ·))

def patternNames (p : String) : List String :=
  (p.split (fun c => !CText.idCharC c)).toList.map (·.toString) |>.filter (·.startsWith "lean_")

inductive Step where
  | value (sym : String) (ty : C.Ty) (init : String)
  | fill (sym : String) (ty : C.Ty) (fn : String)
  | run (fn : String)
  deriving Inhabited, BEq

structure Phase where
  fn : String
  flag : String
  rt : Option String := none
  calls : List String := []
  steps : List Step := []
  deriving Inhabited, BEq

structure Init where
  phases : List Phase
  local_ : C.Scope
  deriving Inhabited

private def unboxFn (t : C.Ty) : Option String :=
  [(C.Ty.u8, "lean_unbox"), (.u16, "lean_unbox"), (.bool, "lean_unbox"), (.u32, "lean_unbox_uint32"), (.u64, "lean_unbox_uint64"),
   (.size, "lean_unbox_usize"), (.f64, "lean_unbox_float"), (.f32, "lean_unbox_float32")].lookup t

private def res : C.Expr := .var "res"

private def checked (f : String) (args : List C.Expr) : List C.Stmt :=
  [.call (some "res") (cfn f) args, .when (.call (.var "lean_io_result_is_error") [res]) (.ret res)]

private def decRes : C.Stmt := cst "lean_dec_ref" [res]

private def persist (t : C.Ty) (sym : String) : List C.Stmt :=
  if t == .obj then [cst "lean_mark_persistent" [.var sym]] else []

def Step.stmts : Step → List C.Stmt
  | .value sym t init => [.set (.var sym) (.call (.var init) [])] ++ persist t sym
  | .fill sym t fn =>
    let v : C.Expr := .call (.var "lean_io_result_get_value") [res]
    checked fn [] ++ [.set (.var sym) (match unboxFn t with | some u => .cast t (.call (.var u) [v]) | none => v)] ++ persist t sym ++ [decRes]
  | .run fn => checked fn [] ++ [decRes]

def Step.protos (local_ : C.Scope) : Step → List C.Item
  | .value sym t init => [.global { scope := .extern } t sym none, .proto { scope := local_ } t init []]
  | .fill sym t fn => [.global { scope := .extern } t sym none, .proto { scope := .leanExport } .obj fn []]
  | .run fn => [.proto { scope := .leanExport } .obj fn []]

def Phase.tops (local_ : C.Scope) (p : Phase) : List C.Top :=
  let ok : C.Expr := .call (.var "lean_io_result_mk_ok") [.call (.var "lean_box") [litN 0]]
  let body : List C.Stmt := [.when (.var p.flag) (.ret ok), .set (.var p.flag) (.var "true")] ++ p.rt.toList.map (cst · []) ++
    p.calls.flatMap (fun f => checked f [.var "builtin"] ++ [decRes]) ++ p.steps.flatMap Step.stmts ++ [.ret ok]
  (p.calls.map fun f => C.Top.item (.proto { scope := .plain } .obj f [(.u8, "builtin")])) ++
  (p.rt.toList.map fun f => C.Top.item (.proto { scope := .plain } .void f [])) ++
  (p.steps.flatMap (·.protos local_)).map (C.Top.item ·) ++
  [.item (.global { scope := .static } .bool p.flag (some (.var "false"))),
   .item (.fn { link := { scope := .leanExport }, ret := .obj, sym := p.fn, params := [(.u8, "builtin")], locals := [(.obj, "res")], body })]

def Init.tops (i : Init) : List C.Top := i.phases.flatMap (Phase.tops i.local_)

def staggerText : String := "static void* hpl_stagger_keep;
static void hpl_stagger(void) {
  unsigned i = 0;
  for (unsigned sz = 16; sz <= MI_SMALL_SIZE_MAX; sz += (sz < 64 ? 8 : 1u << (29 - __builtin_clz(sz))))
    for (unsigned k = i++ * 1024 / sz; k > 0; k--) hpl_stagger_keep = mi_malloc_small(sz);
}
"

def thpText : String := "#ifdef __linux__
#include <fcntl.h>
#include <unistd.h>
#include <sys/mman.h>
__attribute__((constructor)) static void hpl_thp(void) {
  char b[512]; ssize_t n; long tot = 0, v = 0; int col = 0, in = 0;
  int fd = open(\"/proc/buddyinfo\", O_RDONLY | O_CLOEXEC);
  if (fd < 0) return;
  while ((n = read(fd, b, sizeof b)) > 0)
    for (ssize_t i = 0; i < n; i++)
      if (b[i] == ' ' || b[i] == '\\n') { if (in && col >= 13) tot += v << (col - 13); col = b[i] == '\\n' ? 0 : col + in; in = 0; v = 0; }
      else { in = 1; v = v * 10 + (b[i] - '0'); }
  close(fd);
  if (tot >= 512) return;
  mi_option_set(mi_option_allow_thp, 0);
  mi_arena_id_t id; size_t sz, h = (size_t)(tot / 2) << 21;
  if (h > 0 && mi_reserve_os_memory_ex((size_t)1 << 30, true, false, false, &id) == 0) {
    char* p = mi_arena_area(id, &sz);
    if (p) madvise(p, h < sz ? h : sz, MADV_HUGEPAGE);
  }
}
#endif
"

structure HplMain where
  uncaught : String
  args : Bool
  impl : String
  deriving Inhabited

structure Main where
  entry : String
  args : Bool
  exitCode : Bool
  init : String
  stagger : Bool := false
  thp : Bool := false
  hpl : Option HplMain := none
  deriving Inhabited

private def Main.runMainTop (m : Main) : C.Top :=
  let call (f : String) (as : List C.Expr) : C.Expr := .call (.var f) as
  let n : C.Expr := .var "n"
  let build : List C.Stmt :=
    [.assign "in" (call "lean_box" [litN 0]), .assign "i" (.var "argc"),
     .forLoop [] (.bin .gt (.var "i") (litN 1)) [] (.block [
       .assign "i" (.bin .sub (.var "i") (litN 1)),
       .assign "n" (call "lean_alloc_ctor" [litN 1, litN 2, litN 0]),
       cst "lean_ctor_set" [n, litN 0, call "lean_mk_string" [.index (.var "argv") (.var "i")]],
       cst "lean_ctor_set" [n, litN 1, .var "in"],
       .assign "in" n])]
  let body := (if m.stagger then [cst "hpl_stagger" []] else []) ++
    (if m.args then build ++ [.ret (call m.entry [.var "in"])] else [.ret (call m.entry [])])
  let locals : List (C.Ty × String) := if m.args then [(.obj, "in"), (.int, "i"), (.obj, "n")] else []
  .item (.fn { link := { scope := .plain }, ret := .obj, sym := "run_main", params := [(.int, "argc"), (.ptr (.ptr .char), "argv")], locals, body })

private def Main.retLine (m : Main) : String :=
  "    int ret = " ++ (if m.exitCode then "lean_unbox_uint32(lean_io_result_get_value(res));" else "0;")

private def Main.leanMain (m : Main) : String :=
  "\n".intercalate [
    "int main(int argc, char ** argv) {",
    "#if defined(WIN32) || defined(_WIN32)",
    "  SetErrorMode(SEM_FAILCRITICALERRORS);",
    "  SetConsoleOutputCP(CP_UTF8);",
    "#endif",
    "  lean_object* res;",
    "  argv = lean_setup_args(argc, argv);",
    s!"  res = {m.init}(1 /* builtin */);",
    "  lean_io_mark_end_initialization();",
    "  if (lean_io_result_is_ok(res)) {",
    "    lean_dec_ref(res);",
    "    lean_init_task_manager();",
    "    res = lean_run_main(&run_main, argc, argv);",
    "  }",
    "  lean_finalize_task_manager();",
    "  if (lean_io_result_is_ok(res)) {",
    m.retLine,
    "    lean_dec_ref(res);",
    "    return ret;",
    "  } else {",
    "    lean_io_result_show_error(res);",
    "    lean_dec_ref(res);",
    "    return 1;",
    "  }",
    "}", ""]

private def Main.leanMainTop (m : Main) : C.Top :=
  .legacy m.leanMain ["main"]
    (["lean_setup_args", m.init, "lean_io_mark_end_initialization", "lean_io_result_is_ok", "lean_dec_ref", "lean_init_task_manager", "lean_run_main",
      "run_main", "lean_finalize_task_manager", "lean_io_result_show_error", "SetErrorMode", "SetConsoleOutputCP"] ++
      (if m.exitCode then ["lean_io_result_get_value", "lean_unbox_uint32"] else [])) ["main"]

private def Main.startTop (m : Main) (h : HplMain) : C.Top :=
  .legacy (RtStart.startText s!"  res = {m.init}(1 /* builtin */);" m.retLine h.uncaught h.args ++ "\n")
    ["hpl_start_main", "hpl_start_rc", "hpl_start_done", "hpl_start_entry", "hpl_start"]
    ([h.uncaught, m.init, "run_main", "hpl_thread_attach", "hpl_rt_main_heap", Rt.Row.tkFinalizeRt.name, Rt.Row.exitFlush.name, "lean_io_result_is_ok",
      "lean_dec_ref", "lean_io_result_get_error", "lean_inc", "lean_dec", "HPL_STACK_SIZE", "hpl_plat_thread_start", "hpl_plat_park", "hpl_plat_unpark"] ++
      (if h.args then ["hpl_plat_args"] else []) ++ (if m.exitCode then ["lean_io_result_get_value", "lean_unbox_uint32"] else [])) ["hpl_start"]

def Main.tops (m : Main) : List C.Top :=
  let entry := C.Top.item (.proto { scope := .leanExport } .obj m.entry (if m.args then [(.obj, "")] else []))
  let thp := C.Top.legacy thpText []
    ["open", "read", "close", "madvise", "mi_option_set", "mi_reserve_os_memory_ex", "mi_arena_area"]
  let stagger := C.Top.legacy staggerText ["hpl_stagger_keep", "hpl_stagger"] ["mi_malloc_small"]
  let pre := (if m.thp then [thp] else []) ++ (if m.stagger then [stagger] else [])
  match m.hpl with
  | some h =>
    [entry] ++ pre ++ [m.runMainTop, .legacy "__attribute__((weak)) void lean_initialize_runtime_module(void) { hpl_thread_attach(); }\n" ["lean_initialize_runtime_module"] ["hpl_thread_attach"] ["lean_initialize_runtime_module"],
      m.startTop h, .legacy (h.impl ++ "\n") [] Platform.implRefs]
  | none =>
    [.legacy "char ** lean_setup_args(int argc, char ** argv);\n#if defined(WIN32) || defined(_WIN32)\n#include <windows.h>\n#endif\n", entry] ++
      pre ++ [m.runMainTop, m.leanMainTop]

end Hpl.Startup
