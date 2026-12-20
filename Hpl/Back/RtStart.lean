module

public import Hpl.Base.Platform
public import Hpl.Back.C
public import Hpl.Back.Live
import Hpl.Front.Import.RtEntry
import Hpl.Back.RtGlue
public import Hpl.Base.Target

public section

namespace Hpl.RtStart

private def renamesIn (p : Option Rt.Group → Bool) : List (String × String) :=
  Rt.order.filterMap fun r => do
    let l ← r.entry.leanSym
    if p r.group? then some (l, r.name) else none

def renames : List (String × String) := renamesIn fun g => g != some Rt.Group.task && g != some Rt.Group.apply

def taskRenames : List (String × String) := renamesIn (· == some Rt.Group.task)

def applyRenames : List (String × String) := renamesIn (· == some Rt.Group.apply)

def renameList (apply tasks : Bool) : List (String × String) :=
  renames ++ (if apply then applyRenames else []) ++ (if tasks then taskRenames else [])

def owned (s : String) : Bool :=
  ["HPL_ALLOC_PLATFORM", "HPL_ALLOC_HPL", "HPL_ABORT_ON_PANIC", "HPL_STACK_SIZE", "HPL_THREAD_WORKERS", "HPL_PLAT_USE_THREADS",
   "HPL_RT_APPLY", "HPL_RT_MAIN", "HPL_RT_CHUNKED", "HPL_MAIN_MODULE"].contains s ||
  s.startsWith "HPL_RT_WRAPPED_" || s.startsWith "HPL_PLAT_HAS_"

private def allocDefines (alloc : String) : String :=
  if alloc == "platform" then "#define HPL_ALLOC_PLATFORM 1\n" else
  if alloc == "leaner" then "#define HPL_ALLOC_HPL 1\n" else
  "#ifndef _DEFAULT_SOURCE\n#define _DEFAULT_SOURCE\n#endif\n#define MI_DEBUG 0\n#ifndef HPL_MI_SECURE\n#define HPL_MI_SECURE 0\n#endif\n" ++
  "#define MI_SECURE HPL_MI_SECURE\n#define MI_MAX_ALIGN_SIZE 8\n#define MI_SHARED_LIB 1\n#define MI_SHARED_LIB_EXPORT 1\n#define MI_WIN_NOREDIRECT 1\n"

def pieces (p : Platform.Platform) (abort : Bool) (stack : Option Nat) (alloc : String := "mimalloc") (threads : Option Nat := none)
    (forks : Bool := false) (apply : Bool := false) (wrapped : List String := []) (tasks : Bool := false)
    (target : Target.Target := Target.host) (closed : Bool := false) : List Live.Piece :=
  [.text (allocDefines alloc)] ++
  (if closed then [.tops [.item (.global { scope := .plain, attrs := [.weak] } (.const .char) "hpl_link_closed" (some (.lit (.dec 1))))]] else []) ++
  [.text ("#define HPL_RT_START\n" ++ String.join (target.platformTests.map fun (c, v) => s!"#define HPL_{((c.dropPrefix? "lean_").map toString |>.getD c).toUpper} {v.toNat}\n") ++
  (if abort then "#define HPL_ABORT_ON_PANIC 1\n" else "") ++
  (match stack with | some n => s!"#define HPL_STACK_SIZE {n}\n" | none => "") ++
  (match threads with | some n => s!"#define HPL_THREAD_WORKERS {n}\n" | none => "") ++
  (if forks || stack.isSome then "#define HPL_PLAT_USE_THREADS 1\n" else "") ++
  (if apply then "#define HPL_RT_APPLY 1\n" else "") ++
  String.join (wrapped.map fun w => s!"#define HPL_RT_WRAPPED_{w} 1\n") ++
  String.join ((renameList apply tasks).map fun (l, h) => s!"#define {l} {h}\n") ++ Platform.defines p ++ p.header ++ "\n"),
   .tops (RtGlue.plainTops .scalar)]

def linkCfg (p : Platform.Platform) (stack : Option Nat) (alloc : String) (threads : Option Nat) (apply rtMain : Bool) : C.LinkCfg :=
  { rtStart := true, rtMain, rtApply := apply, allocHpl := alloc == "leaner", stackSize := stack.isSome, threadWorkers := threads.isSome,
    platThreads := p.provides.contains "threads" }

private def realRefs : List String := Rt.order.filterMap fun r => if r.entry.realRef then r.entry.leanSym else none

def wrapText (wraps : List (String × Option String)) : String :=
  if wraps.isEmpty then "" else
  String.join (wraps.map fun (s, h) =>
    let t := h.getD s!"__wrap_{s}"
    (match h with
      | some h => s!"extern __typeof__({h}) __wrap_{s} __attribute__((alias(\"{h}\")));\n"
      | none => "") ++
    (if realRefs.contains s then "" else
      s!"extern __typeof__({t}) hpl_rt_weak_{s} HPL_RT_SYM(\"{s}\") __attribute__((weak, alias(\"{t}\")));\n"))

def startText (init ret uncaught : String) (args : Bool) : String :=
  "\n".intercalate ([
    s!"lean_object* {uncaught}(lean_object*);",
    s!"extern void {Rt.Row.tkFinalizeRt.name}(void) __attribute__((weak));",
    "static int hpl_start_main(void) {"] ++
    (if args then ["  int argc;", "  char** argv = hpl_plat_args(&argc);"] else ["  int argc = 0;", "  char** argv = NULL;"]) ++ [
    "  lean_object* res;",
    "  hpl_thread_attach();",
    init,
    "  if (lean_io_result_is_ok(res)) {",
    "    lean_dec_ref(res);",
    "    hpl_rt_main_heap();",
    "    res = run_main(argc, argv);",
    "  }",
    s!"  if ({Rt.Row.tkFinalizeRt.name}) {Rt.Row.tkFinalizeRt.name}();",
    "  if (lean_io_result_is_ok(res)) {",
    ret,
    "    lean_dec_ref(res);",
    s!"    {Rt.Row.exitFlush.name}();",
    "    return ret;",
    "  } else {",
    "    lean_object* e = lean_io_result_get_error(res);",
    "    lean_inc(e);",
    s!"    lean_dec({uncaught}(e));",
    "    lean_dec_ref(res);",
    s!"    {Rt.Row.exitFlush.name}();",
    "    return 1;",
    "  }",
    "}",
    "#if defined(HPL_STACK_SIZE) && HPL_PLAT_HAS_THREADS && defined(HPL_PLAT_USE_THREADS)",
    "static int hpl_start_rc;",
    "static uint32_t hpl_start_done;",
    "static void hpl_start_entry(void* p) {",
    "  (void)p;",
    "  hpl_start_rc = hpl_start_main();",
    "  __atomic_store_n(&hpl_start_done, 1, __ATOMIC_SEQ_CST);",
    "  hpl_plat_unpark(&hpl_start_done);",
    "}",
    "int hpl_start(void) {",
    "  if (hpl_plat_thread_start(hpl_start_entry, NULL, (size_t)HPL_STACK_SIZE) != 0) return hpl_start_main();",
    "  while (!__atomic_load_n(&hpl_start_done, __ATOMIC_SEQ_CST)) hpl_plat_park(&hpl_start_done, 0);",
    "  return hpl_start_rc;",
    "}",
    "#else",
    "int hpl_start(void) { return hpl_start_main(); }",
    "#endif"])

end Hpl.RtStart
