module

public import Hpl.Back.C

public section

namespace Hpl.RtC

inductive Alloc | mimalloc | platform | hpl
  deriving DecidableEq, Inhabited

def Alloc.ofName : String → Alloc
  | "platform" => .platform
  | "leaner" => .hpl
  | _ => .mimalloc

structure Cfg where
  main : Bool
  chunked : Bool
  alloc : Alloc
  abort : Bool
  groups : List String
  wrapped : List String
  deriving Inhabited

private structure Blk where
  text : String
  syms : List String := []
  refs : List String := []
  ext : List String := []
  decls : List String := []
  top : Option C.Top := none

private def blk (text : String) (syms refs : List String := []) : Blk := { text, syms, refs }

private def globalDef (text : String) (syms refs : List String := []) : Blk := { text, syms, refs, ext := syms }

private def decl (text : String) (names : List String) : Blk := { text, decls := names }

private def proto (attrs : List C.Attr) (ret : C.Ty) (sym : String) (params : List (C.Ty × String)) : Blk :=
  { text := "", top := some (.item (.proto { scope := .plain, attrs } ret sym params)) }

private def own (k : Cfg) : Bool := k.alloc != .mimalloc

private def la (k : Cfg) (op : String) : String := (if k.main && !k.chunked then "hpl_lam_" else "hpl_la_") ++ op

private def stubs : List (String × String × String) := [
  ("clock", "hpl_rt_clock_mono", "static uint64_t hpl_rt_clock_mono(void)"),
  ("clock", "hpl_rt_clock_wall", "static uint64_t hpl_rt_clock_wall(void)"),
  ("clock", "hpl_rt_sleep_ns", "static void hpl_rt_sleep_ns(uint64_t ns)"),
  ("random", "hpl_rt_random", "static lean_obj_res hpl_rt_random(lean_obj_arg b)"),
  ("env", "hpl_rt_env_get", "static lean_obj_res hpl_rt_env_get(b_lean_obj_arg name, lean_obj_arg b)"),
  ("files", "hpl_rt_realpath", "static lean_obj_res hpl_rt_realpath(b_lean_obj_arg p, lean_obj_arg b)"),
  ("files", "hpl_rt_current_dir", "static lean_obj_res hpl_rt_current_dir(lean_obj_arg b)"),
  ("files", "hpl_rt_app_path", "static lean_obj_res hpl_rt_app_path(lean_obj_arg b)"),
  ("files", "hpl_rt_stat", "static uint64_t hpl_rt_stat(b_lean_obj_arg p, uint8_t follow)"),
  ("files", "hpl_rt_remove", "static uint64_t hpl_rt_remove(b_lean_obj_arg p)"),
  ("files", "hpl_rt_rename", "static uint64_t hpl_rt_rename(b_lean_obj_arg a, b_lean_obj_arg b)"),
  ("files", "hpl_rt_dir_create", "static uint64_t hpl_rt_dir_create(b_lean_obj_arg p)"),
  ("files", "hpl_rt_dir_create_private", "static uint64_t hpl_rt_dir_create_private(b_lean_obj_arg p)"),
  ("files", "hpl_rt_link", "static uint64_t hpl_rt_link(b_lean_obj_arg a, b_lean_obj_arg b)"),
  ("files", "hpl_rt_chmod", "static uint64_t hpl_rt_chmod(b_lean_obj_arg p, uint32_t mode)"),
  ("files", "hpl_rt_dir_remove", "static uint64_t hpl_rt_dir_remove(b_lean_obj_arg p)"),
  ("files", "hpl_rt_dir_open", "static uint64_t hpl_rt_dir_open(b_lean_obj_arg p)"),
  ("files", "hpl_rt_dir_next", "static lean_obj_res hpl_rt_dir_next(uint64_t d, lean_obj_arg b)"),
  ("files", "hpl_rt_dir_close", "static lean_obj_res hpl_rt_dir_close(uint64_t d)"),
  ("files", "hpl_mem_file_read", "static uint64_t hpl_mem_file_read(uint64_t f, size_t p, size_t n)"),
  ("files", "hpl_mem_file_write", "static uint64_t hpl_mem_file_write(uint64_t f, size_t p, size_t n)"),
  ("files", "hpl_mem_file_write_quiet", "static uint8_t hpl_mem_file_write_quiet(uint64_t f, size_t p, size_t n)"),
  ("files", "hpl_mem_file_close", "static uint8_t hpl_mem_file_close(uint64_t f)"),
  ("files", "hpl_mem_file_seek", "static uint64_t hpl_mem_file_seek(uint64_t f, uint64_t off, uint32_t whence)"),
  ("files", "hpl_mem_file_truncate", "static uint64_t hpl_mem_file_truncate(uint64_t f, uint64_t size)"),
  ("files", "hpl_mem_file_is_tty", "static uint8_t hpl_mem_file_is_tty(uint64_t f)"),
  ("files", "hpl_mem_file_lock", "static uint64_t hpl_mem_file_lock(uint64_t f, uint8_t exclusive, uint8_t wait)"),
  ("files", "hpl_mem_file_unlock", "static uint64_t hpl_mem_file_unlock(uint64_t f)"),
  ("files", "hpl_rt_open", "static uint64_t hpl_rt_open(b_lean_obj_arg p, uint32_t mode)")]

private def stubsOf (g : String) : List Blk :=
  stubs.filterMap fun (g', n, head) => if g' == g then some (decl (head ++ s!" HPL_PLAT_MISSING(\"{g}\");\n") [n]) else none

private def group (k : Cfg) (g : String) (impl : List Blk) : List Blk := if k.groups.contains g then impl else stubsOf g

def lean32 : String := "\
#if UINTPTR_MAX == UINT32_MAX && !defined(LEAN_EMSCRIPTEN)
#undef LEAN_SCALAR_PTR_LITERAL
#define LEAN_SCALAR_PTR_LITERAL(b1, b2, b3, b4, b5, b6, b7, b8) (lean_object*)((uint32_t)b1 | ((uint32_t)b2 << 8) | ((uint32_t)b3 << 16) | ((uint32_t)b4 << 24)), (lean_object*)((uint32_t)b5 | ((uint32_t)b6 << 8) | ((uint32_t)b7 << 16) | ((uint32_t)b8 << 24))
#endif
"

private def head : List Blk := [
  blk lean32,
  blk "#include <string.h>\n",
  globalDef "__attribute__((weak)) __thread uint64_t hpl_rt_x[8];\n" ["hpl_rt_x"],
  globalDef "__attribute__((weak)) __thread const char* hpl_rt_etext;\n" ["hpl_rt_etext"],
  blk "static uint64_t hpl_rt_pack(hpl_plat_err e) { hpl_rt_etext = e.text; hpl_rt_x[0] = ((uint64_t)(uint32_t)e.raw << 32) | (uint32_t)e.kind; return hpl_rt_x[0]; }\n" ["hpl_rt_pack"] ["hpl_rt_etext", "hpl_rt_x"],
  blk "static uint64_t hpl_rt_slot(uint32_t i) { return hpl_rt_x[i]; }\n" ["hpl_rt_slot"] ["hpl_rt_x"],
  blk "static inline __attribute__((always_inline)) size_t hpl_mem_etext(void) { return (size_t)hpl_rt_etext; }\n" ["hpl_mem_etext"] ["hpl_rt_etext"],
  blk "static inline __attribute__((always_inline)) lean_obj_res hpl_mem_as_ba(size_t a) { return (lean_object*)a; }\n" ["hpl_mem_as_ba"],
  blk "static inline __attribute__((always_inline)) lean_obj_res hpl_mem_as_str(size_t a) { return (lean_object*)a; }\n" ["hpl_mem_as_str"],
  globalDef "__attribute__((weak)) __thread size_t hpl_rt_cur_std[3];\n" ["hpl_rt_cur_std"],
  globalDef "__attribute__((weak)) size_t hpl_rt_std_in[3];\n" ["hpl_rt_std_in"],
  blk "static inline __attribute__((always_inline)) size_t hpl_mem_cur_std(void) { return (size_t)hpl_rt_cur_std; }\n" ["hpl_mem_cur_std"] ["hpl_rt_cur_std"],
  blk "static inline __attribute__((always_inline)) size_t hpl_mem_std_in(void) { return (size_t)hpl_rt_std_in; }\n" ["hpl_mem_std_in"] ["hpl_rt_std_in"],
  blk "static inline __attribute__((always_inline)) size_t hpl_mem_obj_addr(lean_obj_arg o) { return (size_t)o; }\n" ["hpl_mem_obj_addr"],
  globalDef "__attribute__((weak)) lean_obj_res hpl_rt_system_platform_nbits(lean_obj_arg u) { (void)u; return lean_box(HPL_SYSTEM_PLATFORM_NBITS); }\n" ["hpl_rt_system_platform_nbits"] ["lean_box"],
  globalDef "__attribute__((weak)) uint8_t hpl_rt_system_platform_windows(lean_obj_arg u) { (void)u; return HPL_SYSTEM_PLATFORM_WINDOWS; }\n" ["hpl_rt_system_platform_windows"],
  globalDef "__attribute__((weak)) uint8_t hpl_rt_system_platform_osx(lean_obj_arg u) { (void)u; return HPL_SYSTEM_PLATFORM_OSX; }\n" ["hpl_rt_system_platform_osx"],
  globalDef "__attribute__((weak)) uint8_t hpl_rt_system_platform_linux(lean_obj_arg u) { (void)u; return HPL_SYSTEM_PLATFORM_LINUX; }\n" ["hpl_rt_system_platform_linux"],
  globalDef "__attribute__((weak)) uint8_t hpl_rt_system_platform_emscripten(lean_obj_arg u) { (void)u; return HPL_SYSTEM_PLATFORM_EMSCRIPTEN; }\n" ["hpl_rt_system_platform_emscripten"]]

private def envPresent (k : Cfg) : Blk :=
  let name := C.Expr.var "name"
  let zero := C.Expr.lit (.dec 0)
  let get := C.Expr.call (.var "hpl_plat_env_get")
    [.call (.var "lean_string_cstr") [name], .var "NULL", zero, .addr (.var "n")]
  let body : List C.Stmt := if k.groups.contains "env" then
    [.decl .size "n" zero, .ret (.bin .eq (.member get "kind") (.var "HPL_PLAT_OK"))]
    else [.expr (.cast .void name), .ret zero]
  { text := "", top := some (.staticFn .u8 "hpl_mem_env_present" [(.named "b_lean_obj_arg", "name")] body) }

private def io (k : Cfg) : List Blk :=
  group k "clock" [
    blk "static uint64_t hpl_rt_clock_mono(void) { return hpl_plat_clock_mono_ns(); }\n" ["hpl_rt_clock_mono"] ["hpl_plat_clock_mono_ns"],
    blk "static uint64_t hpl_rt_clock_wall(void) { int64_t s = 0; uint32_t n = 0; uint64_t e = hpl_rt_pack(hpl_plat_clock_wall(&s, &n)); hpl_rt_x[1] = (uint64_t)s; hpl_rt_x[2] = n; return e; }\n" ["hpl_rt_clock_wall"] ["hpl_rt_pack", "hpl_plat_clock_wall", "hpl_rt_x"],
    blk "static void hpl_rt_sleep_ns(uint64_t ns) { hpl_plat_sleep_ns(ns); }\n" ["hpl_rt_sleep_ns"] ["hpl_plat_sleep_ns"]] ++
  group k "random" [
    blk "static lean_obj_res hpl_rt_random(lean_obj_arg b) { hpl_rt_pack(hpl_plat_random(lean_sarray_cptr(b), lean_sarray_size(b))); return b; }\n" ["hpl_rt_random"] ["hpl_rt_pack", "hpl_plat_random", "lean_sarray_cptr", "lean_sarray_size"]] ++
  group k "env" [
    blk "static lean_obj_res hpl_rt_env_get(b_lean_obj_arg name, lean_obj_arg b) { size_t n = 0; hpl_rt_pack(hpl_plat_env_get(lean_string_cstr(name), (char*)lean_sarray_cptr(b), lean_sarray_size(b), &n)); hpl_rt_x[1] = n; return b; }\n" ["hpl_rt_env_get"] ["hpl_rt_pack", "hpl_plat_env_get", "lean_string_cstr", "lean_sarray_cptr", "lean_sarray_size", "hpl_rt_x"]] ++
  [envPresent k] ++
  group k "files" [
    blk "static inline __attribute__((always_inline)) uint64_t hpl_mem_file_read(uint64_t f, size_t p, size_t n) { size_t got = 0; uint64_t e = hpl_rt_pack(hpl_plat_file_read((hpl_plat_file)f, (void*)p, n, &got)); hpl_rt_x[1] = got; return e; }\n" ["hpl_mem_file_read"] ["hpl_rt_pack", "hpl_plat_file_read", "hpl_rt_x"],
    blk "static inline __attribute__((always_inline)) uint64_t hpl_mem_file_write(uint64_t f, size_t p, size_t n) { return hpl_rt_pack(hpl_plat_file_write((hpl_plat_file)f, (const void*)p, n)); }\n" ["hpl_mem_file_write"] ["hpl_rt_pack", "hpl_plat_file_write"],
    blk "static inline __attribute__((always_inline)) uint8_t hpl_mem_file_write_quiet(uint64_t f, size_t p, size_t n) { (void)hpl_plat_file_write((hpl_plat_file)f, (const void*)p, n); return 0; }\n" ["hpl_mem_file_write_quiet"] ["hpl_plat_file_write"],
    blk "static inline __attribute__((always_inline)) uint8_t hpl_mem_file_close(uint64_t f) { (void)hpl_plat_file_close((hpl_plat_file)f); return 0; }\n" ["hpl_mem_file_close"] ["hpl_plat_file_close"],
    blk "static inline __attribute__((always_inline)) uint64_t hpl_mem_file_seek(uint64_t f, uint64_t off, uint32_t whence) { uint64_t pos = 0; uint64_t e = hpl_rt_pack(hpl_plat_file_seek((hpl_plat_file)f, (int64_t)off, (int)whence, &pos)); hpl_rt_x[1] = pos; return e; }\n" ["hpl_mem_file_seek"] ["hpl_rt_pack", "hpl_plat_file_seek", "hpl_rt_x"],
    blk "static inline __attribute__((always_inline)) uint64_t hpl_mem_file_truncate(uint64_t f, uint64_t size) { return hpl_rt_pack(hpl_plat_file_truncate((hpl_plat_file)f, size)); }\n" ["hpl_mem_file_truncate"] ["hpl_rt_pack", "hpl_plat_file_truncate"],
    blk "static inline __attribute__((always_inline)) uint8_t hpl_mem_file_is_tty(uint64_t f) { return (uint8_t)hpl_plat_file_is_terminal((hpl_plat_file)f); }\n" ["hpl_mem_file_is_tty"] ["hpl_plat_file_is_terminal"],
    blk "static inline __attribute__((always_inline)) uint64_t hpl_mem_file_lock(uint64_t f, uint8_t exclusive, uint8_t wait) { int got = 1; uint64_t e = hpl_rt_pack(hpl_plat_file_lock((hpl_plat_file)f, exclusive, wait, &got)); hpl_rt_x[1] = (uint64_t)got; return e; }\n" ["hpl_mem_file_lock"] ["hpl_rt_pack", "hpl_plat_file_lock", "hpl_rt_x"],
    blk "static inline __attribute__((always_inline)) uint64_t hpl_mem_file_unlock(uint64_t f) { return hpl_rt_pack(hpl_plat_file_unlock((hpl_plat_file)f)); }\n" ["hpl_mem_file_unlock"] ["hpl_rt_pack", "hpl_plat_file_unlock"],
    blk "static lean_obj_res hpl_rt_realpath(b_lean_obj_arg p, lean_obj_arg b) { size_t n = 0; hpl_rt_pack(hpl_plat_realpath(lean_string_cstr(p), (char*)lean_sarray_cptr(b), lean_sarray_size(b), &n)); hpl_rt_x[1] = n; return b; }\n" ["hpl_rt_realpath"] ["hpl_rt_pack", "hpl_plat_realpath", "lean_string_cstr", "lean_sarray_cptr", "lean_sarray_size", "hpl_rt_x"],
    blk "static lean_obj_res hpl_rt_current_dir(lean_obj_arg b) { size_t n = 0; hpl_rt_pack(hpl_plat_current_dir((char*)lean_sarray_cptr(b), lean_sarray_size(b), &n)); hpl_rt_x[1] = n; return b; }\n" ["hpl_rt_current_dir"] ["hpl_rt_pack", "hpl_plat_current_dir", "lean_sarray_cptr", "lean_sarray_size", "hpl_rt_x"],
    blk "static lean_obj_res hpl_rt_app_path(lean_obj_arg b) { size_t n = 0; hpl_rt_pack(hpl_plat_app_path((char*)lean_sarray_cptr(b), lean_sarray_size(b), &n)); hpl_rt_x[1] = n; return b; }\n" ["hpl_rt_app_path"] ["hpl_rt_pack", "hpl_plat_app_path", "lean_sarray_cptr", "lean_sarray_size", "hpl_rt_x"],
    blk "static uint64_t hpl_rt_stat(b_lean_obj_arg p, uint8_t follow) { hpl_plat_stat st; uint64_t e = hpl_rt_pack(hpl_plat_stat_path(lean_string_cstr(p), follow, &st)); hpl_rt_x[1] = st.size; hpl_rt_x[2] = st.nlink; hpl_rt_x[3] = (uint64_t)st.atime_s; hpl_rt_x[4] = (uint64_t)st.mtime_s; hpl_rt_x[5] = st.atime_ns; hpl_rt_x[6] = st.mtime_ns; hpl_rt_x[7] = st.type; return e; }\n" ["hpl_rt_stat"] ["hpl_rt_pack", "hpl_plat_stat_path", "lean_string_cstr", "hpl_rt_x"],
    blk "static uint64_t hpl_rt_remove(b_lean_obj_arg p) { return hpl_rt_pack(hpl_plat_remove(lean_string_cstr(p))); }\n" ["hpl_rt_remove"] ["hpl_rt_pack", "hpl_plat_remove", "lean_string_cstr"],
    blk "static uint64_t hpl_rt_rename(b_lean_obj_arg a, b_lean_obj_arg b) { return hpl_rt_pack(hpl_plat_rename(lean_string_cstr(a), lean_string_cstr(b))); }\n" ["hpl_rt_rename"] ["hpl_rt_pack", "hpl_plat_rename", "lean_string_cstr"],
    blk "static uint64_t hpl_rt_dir_create(b_lean_obj_arg p) { return hpl_rt_pack(hpl_plat_dir_create(lean_string_cstr(p))); }\n" ["hpl_rt_dir_create"] ["hpl_rt_pack", "hpl_plat_dir_create", "lean_string_cstr"],
    blk "static uint64_t hpl_rt_dir_create_private(b_lean_obj_arg p) { return hpl_rt_pack(hpl_plat_dir_create_private(lean_string_cstr(p))); }\n" ["hpl_rt_dir_create_private"] ["hpl_rt_pack", "hpl_plat_dir_create_private", "lean_string_cstr"],
    blk "static uint64_t hpl_rt_link(b_lean_obj_arg a, b_lean_obj_arg b) { return hpl_rt_pack(hpl_plat_link(lean_string_cstr(a), lean_string_cstr(b))); }\n" ["hpl_rt_link"] ["hpl_rt_pack", "hpl_plat_link", "lean_string_cstr"],
    blk "static uint64_t hpl_rt_chmod(b_lean_obj_arg p, uint32_t mode) { return hpl_rt_pack(hpl_plat_chmod(lean_string_cstr(p), mode)); }\n" ["hpl_rt_chmod"] ["hpl_rt_pack", "hpl_plat_chmod", "lean_string_cstr"],
    blk "static uint64_t hpl_rt_dir_remove(b_lean_obj_arg p) { return hpl_rt_pack(hpl_plat_dir_remove(lean_string_cstr(p))); }\n" ["hpl_rt_dir_remove"] ["hpl_rt_pack", "hpl_plat_dir_remove", "lean_string_cstr"],
    blk "static uint64_t hpl_rt_dir_open(b_lean_obj_arg p) { hpl_plat_dir d = 0; uint64_t e = hpl_rt_pack(hpl_plat_dir_open(lean_string_cstr(p), &d)); hpl_rt_x[1] = (uint64_t)d; return e; }\n" ["hpl_rt_dir_open"] ["hpl_rt_pack", "hpl_plat_dir_open", "lean_string_cstr", "hpl_rt_x"],
    blk "static lean_obj_res hpl_rt_dir_next(uint64_t d, lean_obj_arg b) { size_t n = 0; hpl_rt_pack(hpl_plat_dir_next((hpl_plat_dir)d, (char*)lean_sarray_cptr(b), lean_sarray_size(b), &n)); hpl_rt_x[1] = n; return b; }\n" ["hpl_rt_dir_next"] ["hpl_rt_pack", "hpl_plat_dir_next", "lean_sarray_cptr", "lean_sarray_size", "hpl_rt_x"],
    blk "static lean_obj_res hpl_rt_dir_close(uint64_t d) { hpl_plat_dir_close((hpl_plat_dir)d); return lean_box(0); }\n" ["hpl_rt_dir_close"] ["hpl_plat_dir_close", "lean_box"],
    blk "static uint64_t hpl_rt_open(b_lean_obj_arg p, uint32_t mode) { hpl_plat_file f = 0; uint64_t e = hpl_rt_pack(hpl_plat_file_open(lean_string_cstr(p), mode, &f)); hpl_rt_x[1] = (uint64_t)f; return e; }\n" ["hpl_rt_open"] ["hpl_rt_pack", "hpl_plat_file_open", "lean_string_cstr", "hpl_rt_x"]]

private def handles : List Blk := [
  globalDef "__attribute__((weak)) size_t hpl_rt_h_reg[2];\n" ["hpl_rt_h_reg"],
  globalDef "__attribute__((weak)) void (*hpl_rt_h_flush_hook)(void);\n" ["hpl_rt_h_flush_hook"],
  decl "extern lean_external_class hpl_rt_h_class;\n" ["hpl_rt_h_class"],
  decl "extern void hpl_rt_h_flush_all(void);\n" ["hpl_rt_h_flush_all"],
  blk "static inline __attribute__((always_inline)) size_t hpl_mem_h_reg(void) { return (size_t)hpl_rt_h_reg; }\n" ["hpl_mem_h_reg"] ["hpl_rt_h_reg"],
  blk "static inline __attribute__((always_inline)) lean_obj_res hpl_mem_h_external(size_t d) {
  __atomic_store_n(&hpl_rt_h_flush_hook, hpl_rt_h_flush_all, __ATOMIC_RELAXED);
  lean_object* r = lean_alloc_ctor(1, 1, 0); lean_ctor_set(r, 0, lean_alloc_external(&hpl_rt_h_class, (void*)d)); return r;
}\n" ["hpl_mem_h_external"] ["hpl_rt_h_flush_hook", "hpl_rt_h_flush_all", "lean_alloc_ctor", "lean_ctor_set", "lean_alloc_external", "hpl_rt_h_class"],
  blk "static inline __attribute__((always_inline)) size_t hpl_mem_h_data(b_lean_obj_arg h) { return (size_t)lean_get_external_data(h); }\n" ["hpl_mem_h_data"] ["lean_get_external_data"]]

private def panics (k : Cfg) : List Blk := [
  blk "#define HPL_RT_OUT_MAX 8192\n",
  globalDef "__attribute__((weak)) size_t hpl_rt_con[5 + HPL_RT_OUT_MAX / sizeof(size_t)];\n" ["hpl_rt_con"],
  proto [] .void "hpl_rt_exit_flush" [],
  proto [.cold, .noinline] .obj "hpl_rt_panic_fn" [(.obj, "default_val"), (.obj, "msg")],
  proto [.cold, .noinline] .obj "hpl_rt_panic_fn_borrowed" [(.named "b_lean_obj_arg", "default_val"), (.obj, "msg")],
  proto [.cold, .noinline] .void "hpl_rt_set_panic_messages" [(.bool, "flag")],
  proto [.cold, .noinline] (.named "lean_obj_res") "hpl_rt_array_get_panic" [(.named "lean_obj_arg", "def_val")],
  proto [.cold, .noinline] (.named "lean_obj_res") "hpl_rt_array_set_panic" [(.named "lean_obj_arg", "a"), (.named "lean_obj_arg", "v")],
  proto [.cold, .noinline] .obj "hpl_rt_dbg_trace" [(.named "lean_obj_arg", "s"), (.named "lean_obj_arg", "fn")],
  proto [.cold, .noinline] .obj "hpl_rt_dbg_trace_if_shared" [(.named "b_lean_obj_arg", "s"), (.named "lean_obj_arg", "a")],
  proto [.cold, .noinline] .obj "hpl_rt_dbg_sleep" [(.u32, "ms"), (.named "lean_obj_arg", "fn")],
  proto [.cold, .noinline] (.named "lean_obj_res") "hpl_rt_option_get_or_block" [(.named "lean_obj_arg", "o")],
  globalDef ("__attribute__((weak, cold, noreturn)) void hpl_rt_internal_panic(char const* msg) {
  static const char pre[] = \"INTERNAL PANIC: \";
  char b[512];
  size_t n = strlen(msg), k = sizeof pre - 1;
  if (k + n < sizeof b) { memcpy(b, pre, k); memcpy(b + k, msg, n); b[k + n] = '\\n'; hpl_plat_write(HPL_PLAT_STDERR, b, k + n + 1); }
  else { hpl_plat_write(HPL_PLAT_STDERR, pre, k); hpl_plat_write(HPL_PLAT_STDERR, msg, n); hpl_plat_write(HPL_PLAT_STDERR, \"\\n\", 1); }\n" ++
    (if k.abort then "  hpl_rt_exit_flush();
  hpl_plat_abort();\n" else "") ++
    "  hpl_rt_exit_flush();
  hpl_plat_exit(1);
}\n")
    ["hpl_rt_internal_panic"] (["strlen", "memcpy", "hpl_plat_write", "hpl_rt_exit_flush", "hpl_plat_exit"] ++ if k.abort then ["hpl_plat_abort"] else []),
  globalDef "__attribute__((weak, cold, noreturn)) void hpl_rt_notify_assert(const char* file, int line, const char* cond) {
  static const char head[] = \"LEAN ASSERTION VIOLATION\\nFile: \";
  hpl_plat_write(HPL_PLAT_STDERR, head, sizeof head - 1);
  hpl_plat_write(HPL_PLAT_STDERR, file, strlen(file));
  hpl_plat_write(HPL_PLAT_STDERR, \"\\n\", 1);
  char b[24] = \"Line: \";
  size_t k = 6;
  unsigned long v = line < 0 ? 0UL - (unsigned long)line : (unsigned long)line;
  char d[20];
  size_t nd = 0;
  do { d[nd++] = (char)('0' + v % 10); v /= 10; } while (v);
  if (line < 0) b[k++] = '-';
  while (nd) b[k++] = d[--nd];
  b[k++] = '\\n';
  hpl_plat_write(HPL_PLAT_STDERR, b, k);
  hpl_plat_write(HPL_PLAT_STDERR, cond, strlen(cond));
  hpl_plat_write(HPL_PLAT_STDERR, \"\\n\", 1);
  hpl_plat_abort();
}\n" ["hpl_rt_notify_assert"] ["hpl_plat_write", "strlen", "hpl_plat_abort"],
  globalDef "__attribute__((weak, cold, noreturn)) void hpl_rt_internal_panic_out_of_memory(void) { hpl_rt_internal_panic(\"out of memory\"); }\n" ["hpl_rt_internal_panic_out_of_memory"] ["hpl_rt_internal_panic"],
  globalDef "__attribute__((weak, cold, noreturn)) void hpl_rt_internal_panic_unreachable(void) { hpl_rt_internal_panic(\"unreachable code has been reached\"); }\n" ["hpl_rt_internal_panic_unreachable"] ["hpl_rt_internal_panic"],
  globalDef "__attribute__((weak, cold, noreturn)) void hpl_rt_internal_panic_rc_overflow(void) { hpl_rt_internal_panic(\"reference counter overflowed\"); }\n" ["hpl_rt_internal_panic_rc_overflow"] ["hpl_rt_internal_panic"],
  globalDef "__attribute__((weak, cold, noreturn)) void hpl_rt_internal_panic_overflow(void) { hpl_rt_internal_panic(\"integer overflow in runtime computation\"); }\n" ["hpl_rt_internal_panic_overflow"] ["hpl_rt_internal_panic"],
  globalDef "__attribute__((weak, cold, noreturn)) lean_object* hpl_rt_sorry(uint8_t x) { (void)x; hpl_rt_internal_panic(\"executed 'sorry'\"); }\n" ["hpl_rt_sorry"] ["hpl_rt_internal_panic"],
  globalDef "__attribute__((weak, cold)) lean_obj_res hpl_rt_io_exit(uint8_t code) { hpl_rt_exit_flush(); hpl_plat_exit(code); }\n" ["hpl_rt_io_exit"] ["hpl_rt_exit_flush", "hpl_plat_exit"],
  globalDef "__attribute__((weak, cold)) lean_obj_res hpl_rt_io_force_exit(uint8_t code) { hpl_plat_exit(code); }\n" ["hpl_rt_io_force_exit"] ["hpl_plat_exit"]]

private def tls (k : Cfg) : List Blk := [
  blk "typedef struct { uint64_t heartbeat; void* theap; } hpl_rt_tls_t;\n",
  blk ("#if defined(__ELF__)\n" ++
    (if k.main then "#define HPL_RT_TLS_MODEL __attribute__((tls_model(\"local-exec\")))\n"
    else "#define HPL_RT_TLS_MODEL __attribute__((tls_model(\"initial-exec\")))\n") ++
    "#else\n#define HPL_RT_TLS_MODEL\n#endif\n"),
  decl "extern HPL_RT_TLS_MODEL __thread hpl_rt_tls_t lean_g_tls;\n" ["lean_g_tls"],
  decl "void lean_mi_theap_cache_init(void);\n" ["lean_mi_theap_cache_init"]] ++
  (if own k then [blk "#define HPL_ALLOC_OWN 1\n"] else [])

private def memWords (k : Cfg) : List Blk :=
  (if k.main then [
    globalDef "uint64_t hpl_mem_root_w[512] __attribute__((aligned(64)));\n" ["hpl_mem_root_w"],
    globalDef "HPL_RT_TLS_MODEL __thread size_t hpl_mem_tls_w = (size_t)&hpl_mem_root_w[8];\n" ["hpl_mem_tls_w"] ["hpl_mem_root_w"]]
  else [
    decl "extern uint64_t hpl_mem_root_w[512];\n" ["hpl_mem_root_w"],
    decl "extern HPL_RT_TLS_MODEL __thread size_t hpl_mem_tls_w;\n" ["hpl_mem_tls_w"]]) ++ [
  blk "static inline size_t hpl_mem_tls(void) { return hpl_mem_tls_w; }\n" ["hpl_mem_tls"] ["hpl_mem_tls_w"],
  blk "static inline uint8_t hpl_mem_tls_set(size_t h) { hpl_mem_tls_w = h; return 0; }\n" ["hpl_mem_tls_set"] ["hpl_mem_tls_w"],
  blk "static inline size_t hpl_mem_root(void) { return (size_t)hpl_mem_root_w; }\n" ["hpl_mem_root"] ["hpl_mem_root_w"]] ++
  if k.groups.contains "pages" then [
    blk "static inline size_t hpl_mem_pages(size_t n) {
  void* p = hpl_plat_pages_reserve(n, 65536);
  if (p == NULL) return 0;
  if (hpl_plat_pages_commit(p, n).kind != HPL_PLAT_OK) { hpl_plat_pages_release(p, n); return 0; }
  return (size_t)p;
}\n" ["hpl_mem_pages"] ["hpl_plat_pages_reserve", "hpl_plat_pages_commit", "hpl_plat_pages_release"],
    blk "static inline uint8_t hpl_mem_purge(size_t a, size_t n) { (void)hpl_plat_pages_purge((void*)a, n); return 0; }\n" ["hpl_mem_purge"] ["hpl_plat_pages_purge"]]
  else
    (if k.main then [globalDef "size_t hpl_mem_next, hpl_mem_end;\n" ["hpl_mem_next", "hpl_mem_end"]]
    else [decl "extern size_t hpl_mem_next, hpl_mem_end;\n" ["hpl_mem_next", "hpl_mem_end"]]) ++
    [
    blk "static inline size_t hpl_mem_pages(size_t n) {
  if (hpl_mem_end == 0) { size_t sz = 0; size_t p = (size_t)hpl_plat_arena(&sz); hpl_mem_next = (p + 65535) & ~(size_t)65535; hpl_mem_end = p + sz; }
  if (hpl_mem_next > hpl_mem_end || n > hpl_mem_end - hpl_mem_next) return 0;
  size_t a = hpl_mem_next;
  hpl_mem_next += n;
  return a;
}\n" ["hpl_mem_pages"] ["hpl_mem_end", "hpl_plat_arena", "hpl_mem_next"],
    blk "static inline uint8_t hpl_mem_purge(size_t a, size_t n) { (void)a; (void)n; return 0; }\n" ["hpl_mem_purge"]]

private def allocHpl (k : Cfg) : List Blk :=
  (if k.main && !k.chunked then [
    decl "static inline __attribute__((always_inline)) size_t hpl_lam_alloc_small(size_t sz);\n" ["hpl_lam_alloc_small"],
    decl "static inline size_t hpl_lam_alloc(size_t n);\n" ["hpl_lam_alloc"],
    decl "static inline __attribute__((always_inline)) uint8_t hpl_lam_free(size_t p);\n" ["hpl_lam_free"],
    decl "static inline size_t hpl_lam_usable(size_t p);\n" ["hpl_lam_usable"],
    decl "static inline uint8_t hpl_lam_detach(void);\n" ["hpl_lam_detach"],
    decl "static size_t hpl_lam_live(void);\n" ["hpl_lam_live"],
    blk "#define HPL_LA_ALLOC_SMALL hpl_lam_alloc_small
#define HPL_LA_ALLOC hpl_lam_alloc
#define HPL_LA_FREE hpl_lam_free
#define HPL_LA_USABLE hpl_lam_usable
#define HPL_LA_DETACH hpl_lam_detach
#define HPL_LA_LIVE hpl_lam_live\n"]
  else [
    decl "size_t hpl_la_alloc_small(size_t sz);\n" ["hpl_la_alloc_small"],
    decl "size_t hpl_la_alloc(size_t n);\n" ["hpl_la_alloc"],
    decl "uint8_t hpl_la_free(size_t p);\n" ["hpl_la_free"],
    decl "size_t hpl_la_usable(size_t p);\n" ["hpl_la_usable"],
    decl "uint8_t hpl_la_detach(void);\n" ["hpl_la_detach"],
    decl "size_t hpl_la_live(void);\n" ["hpl_la_live"],
    blk "#define HPL_LA_ALLOC_SMALL hpl_la_alloc_small
#define HPL_LA_ALLOC hpl_la_alloc
#define HPL_LA_FREE hpl_la_free
#define HPL_LA_USABLE hpl_la_usable
#define HPL_LA_DETACH hpl_la_detach
#define HPL_LA_LIVE hpl_la_live\n"]) ++ [
    blk "static inline __attribute__((always_inline)) void* hpl_alloc_small(size_t sz) { return (void*)HPL_LA_ALLOC_SMALL(sz); }\n" ["hpl_alloc_small"] [la k "alloc_small"],
    blk "static inline void* hpl_alloc(size_t n) { return (void*)HPL_LA_ALLOC(n); }\n" ["hpl_alloc"] [la k "alloc"],
    blk "static inline void hpl_free(void* p) { if (p != NULL) (void)HPL_LA_FREE((size_t)p); }\n" ["hpl_free"] [la k "free"],
    blk "static inline void hpl_free_small(void* p) { (void)HPL_LA_FREE((size_t)p); }\n" ["hpl_free_small"] [la k "free"],
    blk "static inline size_t hpl_usable(const void* p) { return HPL_LA_USABLE((size_t)p); }\n" ["hpl_usable"] [la k "usable"],
    blk "static inline void hpl_thread_attach(void) {}\n" ["hpl_thread_attach"],
    blk "static inline void hpl_thread_detach(void) { (void)HPL_LA_DETACH(); }\n" ["hpl_thread_detach"] [la k "detach"]]

private def allocPlatform (k : Cfg) : List Blk :=
  [blk "#define HPL_RT_HDR 16\n"] ++
  (if k.main then [globalDef "size_t hpl_rt_live;\n" ["hpl_rt_live"]] else [decl "extern size_t hpl_rt_live;\n" ["hpl_rt_live"]]) ++ [
    blk "static inline void* hpl_alloc(size_t n) {
  if (LEAN_UNLIKELY(n > SIZE_MAX - HPL_RT_HDR)) return NULL;
  char* p = (char*)hpl_plat_malloc(n + HPL_RT_HDR);
  if (LEAN_UNLIKELY(p == NULL)) return NULL;
  *(size_t*)p = n;
  __atomic_fetch_add(&hpl_rt_live, 1, __ATOMIC_RELAXED);
  return p + HPL_RT_HDR;
}\n" ["hpl_alloc"] ["hpl_plat_malloc", "hpl_rt_live"],
    blk "static inline void hpl_free(void* p) {
  if (p == NULL) return;
  __atomic_fetch_sub(&hpl_rt_live, 1, __ATOMIC_RELAXED);
  hpl_plat_free((char*)p - HPL_RT_HDR);
}\n" ["hpl_free"] ["hpl_rt_live", "hpl_plat_free"],
    blk "static inline size_t hpl_usable(const void* p) { return *(const size_t*)((const char*)p - HPL_RT_HDR); }\n" ["hpl_usable"],
    blk "static inline void* hpl_alloc_small(size_t sz) { return hpl_alloc(sz); }\n" ["hpl_alloc_small"] ["hpl_alloc"],
    blk "static inline void hpl_free_small(void* p) { hpl_free(p); }\n" ["hpl_free_small"] ["hpl_free"],
    blk "static inline void hpl_thread_attach(void) {}\n" ["hpl_thread_attach"],
    blk "static inline void hpl_thread_detach(void) {}\n" ["hpl_thread_detach"]]

private def allocMimalloc (k : Cfg) : List Blk :=
  (if k.main then [decl "__attribute__((always_inline)) void* mi_theap_malloc_small(mi_theap_t* theap, size_t size) mi_attr_noexcept;\n" ["mi_theap_malloc_small"]]
  else [decl "void* mi_theap_malloc_small(mi_theap_t* theap, size_t size) mi_attr_noexcept;\n" ["mi_theap_malloc_small"]]) ++ [
    blk "static inline __attribute__((always_inline)) void* hpl_alloc_small(size_t sz) {
  return mi_theap_malloc_small((mi_theap_t*)lean_g_tls.theap, sz);
}\n" ["hpl_alloc_small"] ["mi_theap_malloc_small", "lean_g_tls"],
    blk "static inline void* hpl_alloc(size_t n) { return mi_malloc(n); }\n" ["hpl_alloc"] ["mi_malloc"],
    blk "static inline void hpl_free(void* p) { mi_free(p); }\n" ["hpl_free"] ["mi_free"],
    blk "static inline void hpl_free_small(void* p) { mi_free(p); }\n" ["hpl_free_small"] ["mi_free"],
    blk "static inline size_t hpl_usable(const void* p) { return mi_usable_size(p); }\n" ["hpl_usable"] ["mi_usable_size"],
    blk "static inline void hpl_thread_attach(void) { lean_mi_theap_cache_init(); }\n" ["hpl_thread_attach"] ["lean_mi_theap_cache_init"],
    blk "static inline void hpl_thread_detach(void) { mi_thread_done(); }\n" ["hpl_thread_detach"] ["mi_thread_done"]]

private def alloc (k : Cfg) : List Blk :=
  match k.alloc with
  | .hpl => allocHpl k
  | .platform => allocPlatform k
  | .mimalloc => allocMimalloc k

private def shims (k : Cfg) : List Blk :=
  [blk ((if k.main then "#define HPL_RT_HOT inline\n" else "#define HPL_RT_HOT extern inline __attribute__((gnu_inline))\n") ++
    "#define HPL_RT_ALWAYS __attribute__((always_inline))\n")] ++
  (if k.main && own k then [
    globalDef "HPL_RT_TLS_MODEL __thread hpl_rt_tls_t lean_g_tls = { 0, 0 };\n" ["lean_g_tls"],
    globalDef "void lean_mi_theap_cache_init(void) {}\n" ["lean_mi_theap_cache_init"],
    globalDef "void* mi_malloc(size_t n) { return hpl_alloc(n); }\n" ["mi_malloc"] ["hpl_alloc"],
    globalDef "void mi_free(void* p) { hpl_free(p); }\n" ["mi_free"] ["hpl_free"],
    globalDef "void mi_free_size(void* p, size_t n) { (void)n; hpl_free(p); }\n" ["mi_free_size"] ["hpl_free"],
    globalDef "void* mi_new_n(size_t count, size_t size) {
  size_t n;
  if (__builtin_mul_overflow(count, size, &n)) lean_internal_panic_out_of_memory();
  void* p = hpl_alloc(n);
  if (p == NULL) lean_internal_panic_out_of_memory();
  return p;
}\n" ["mi_new_n"] ["lean_internal_panic_out_of_memory", "hpl_alloc"],
    globalDef "size_t mi_usable_size(const void* p) { return p == NULL ? 0 : hpl_usable(p); }\n" ["mi_usable_size"] ["hpl_usable"],
    globalDef "void mi_thread_done(void) { hpl_thread_detach(); }\n" ["mi_thread_done"] ["hpl_thread_detach"]]
  else []) ++ [
  globalDef "__attribute__((weak)) void hpl_rt_initialize_thread(void) { hpl_thread_attach(); }\n" ["hpl_rt_initialize_thread"] ["hpl_thread_attach"],
  globalDef "__attribute__((weak)) void hpl_rt_finalize_thread(void) { hpl_thread_detach(); }\n" ["hpl_rt_finalize_thread"] ["hpl_thread_detach"]]

private def objs (k : Cfg) : List Blk :=
  [blk "#define HPL_RT_XSTR(x) HPL_RT_STR1(x)
#define HPL_RT_STR1(x) #x
#define HPL_RT_SYM(s) __asm__(HPL_RT_XSTR(__USER_LABEL_PREFIX__) s)\n",
  if k.wrapped.contains "lean_free_object" then
    decl "extern void hpl_rt_lean_free_object(lean_object* o) HPL_RT_SYM(\"__real_lean_free_object\") __attribute__((weak));\n" ["hpl_rt_lean_free_object"]
  else
    decl "extern void hpl_rt_lean_free_object(lean_object* o) HPL_RT_SYM(\"lean_free_object\") __attribute__((weak));\n" ["hpl_rt_lean_free_object"]] ++ [
  decl "extern void hpl_rt_task_release(lean_object* t) __attribute__((weak));\n" ["hpl_rt_task_release"],
  decl "extern void hpl_rt_promise_release(lean_object* p) __attribute__((weak));\n" ["hpl_rt_promise_release"],
  decl "extern lean_object* hpl_rt_task_wait(lean_object* t) __attribute__((weak));\n" ["hpl_rt_task_wait"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_heartbeat(void) { lean_g_tls.heartbeat++; return 0; }\n" ["hpl_mem_o_heartbeat"] ["lean_g_tls"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_o_small(size_t sz) { return (size_t)hpl_alloc_small(sz); }\n" ["hpl_mem_o_small"] ["hpl_alloc_small"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_o_alloc(size_t n) { return (size_t)hpl_alloc(n); }\n" ["hpl_mem_o_alloc"] ["hpl_alloc"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_free(size_t o) { hpl_free((void*)o); return 0; }\n" ["hpl_mem_o_free"] ["hpl_free"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_lean_free_linked(void) { return hpl_rt_lean_free_object != 0; }\n" ["hpl_mem_o_lean_free_linked"] ["hpl_rt_lean_free_object"],
  blk "static __attribute__((noinline, cold)) uint8_t hpl_mem_o_lean_free(size_t o) { hpl_rt_lean_free_object((lean_object*)o); return 0; }\n" ["hpl_mem_o_lean_free"] ["hpl_rt_lean_free_object"],
  blk "static inline HPL_RT_ALWAYS uint32_t hpl_mem_o_rc_add(size_t o, uint32_t v) {
  return (uint32_t)atomic_fetch_add_explicit(lean_get_rc_mt_addr((lean_object*)o), (int)v, memory_order_acq_rel);
}\n" ["hpl_mem_o_rc_add"] ["lean_get_rc_mt_addr"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_free_small(size_t o) { hpl_free_small((void*)o); return 0; }\n" ["hpl_mem_o_free_small"] ["hpl_free_small"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_task_release(size_t o) { hpl_rt_task_release((lean_object*)o); return 0; }\n" ["hpl_mem_o_task_release"] ["hpl_rt_task_release"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_promise_release(size_t o) { hpl_rt_promise_release((lean_object*)o); return 0; }\n" ["hpl_mem_o_promise_release"] ["hpl_rt_promise_release"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_finalize(size_t f, size_t d) { ((lean_external_finalize_proc)f)((void*)d); return 0; }\n" ["hpl_mem_o_finalize"],
  blk "static __attribute__((noinline, cold, noreturn)) uint8_t hpl_mem_o_unreachable(void) { lean_internal_panic_unreachable(); }\n" ["hpl_mem_o_unreachable"] ["lean_internal_panic_unreachable"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_rc_sub(size_t o, uint32_t v) {
  atomic_fetch_sub_explicit(lean_get_rc_mt_addr((lean_object*)o), (int)v, memory_order_relaxed);
  return 0;
}\n" ["hpl_mem_o_rc_sub"] ["lean_get_rc_mt_addr"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_o_task_wait(size_t o) { return (size_t)hpl_rt_task_wait((lean_object*)o); }\n" ["hpl_mem_o_task_wait"] ["hpl_rt_task_wait"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_foreach(size_t f, size_t d, size_t c) {
  ((lean_external_foreach_proc)f)((void*)d, (lean_object*)c);
  return 0;
}\n" ["hpl_mem_o_foreach"],
  blk "#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define HPL_RT_LSAN 1
#endif
#endif
#if defined(__SANITIZE_ADDRESS__)
#define HPL_RT_LSAN 1
#endif\n",
  decl "#ifdef HPL_RT_LSAN
void __lsan_ignore_object(const void* p);
#endif\n" ["__lsan_ignore_object"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_lsan_ignore(size_t o) {
#ifdef HPL_RT_LSAN
  __lsan_ignore_object((const void*)o);
#endif
  (void)o;
  return 0;
}\n" ["hpl_mem_o_lsan_ignore"] ["__lsan_ignore_object"],
  decl "static inline HPL_RT_ALWAYS lean_object* hpl_rt_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz);\n" ["hpl_rt_alloc_ctor"],
  blk "#define lean_alloc_ctor hpl_rt_alloc_ctor\n"]

private def apply (k : Cfg) : List Blk := [
  blk "typedef lean_object* hpl_o;\n",
  blk "static inline HPL_RT_ALWAYS hpl_o hpl_rt_apply_call(void* f, unsigned n, hpl_o* a) {
  switch (n) {
  case 1: return ((hpl_o (*)(hpl_o))f)(a[0]);
  case 2: return ((hpl_o (*)(hpl_o, hpl_o))f)(a[0], a[1]);
  case 3: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2]);
  case 4: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3]);
  case 5: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3], a[4]);
  case 6: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3], a[4], a[5]);
  case 7: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
  case 8: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
  case 9: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6],
    a[7], a[8]);
  case 10: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3], a[4], a[5],
    a[6], a[7], a[8], a[9]);
  case 11: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3], a[4],
    a[5], a[6], a[7], a[8], a[9], a[10]);
  case 12: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2], a[3],
    a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11]);
  case 13: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1], a[2],
    a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12]);
  case 14: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0], a[1],
    a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13]);
  case 15: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o))f)(a[0],
    a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14]);
  case 16: return ((hpl_o (*)(hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o, hpl_o,
    hpl_o))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15]);
  default: return ((hpl_o (*)(hpl_o*))f)(a);
  }
}\n" ["hpl_rt_apply_call"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_o_apply_call(size_t fn, size_t n, size_t buf) { return (size_t)hpl_rt_apply_call((void*)fn, (unsigned)n, (hpl_o*)buf); }\n" ["hpl_mem_o_apply_call"] ["hpl_rt_apply_call"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_o_alloc_closure(size_t fn, size_t arity, size_t fixed) { return (size_t)lean_alloc_closure((void*)fn, (unsigned)arity, (unsigned)fixed); }\n" ["hpl_mem_o_alloc_closure"] ["lean_alloc_closure"],
  blk "static inline HPL_RT_ALWAYS uint32_t hpl_mem_a32_load(size_t a) { return __atomic_load_n((uint32_t*)a, __ATOMIC_ACQUIRE); }\n" ["hpl_mem_a32_load"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_a32_store(size_t a, uint32_t v) { __atomic_store_n((uint32_t*)a, v, __ATOMIC_RELEASE); return 0; }\n" ["hpl_mem_a32_store"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_a32_cas(size_t a, uint32_t e, uint32_t n) {
  return __atomic_compare_exchange_n((uint32_t*)a, &e, n, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED);
}\n" ["hpl_mem_a32_cas"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_once_init(size_t k, size_t loc, size_t f) {
  switch (k) {
  case 0: *(lean_object**)loc = ((lean_object* (*)(void))f)(); break;
  case 1: *(uint8_t*)loc = ((uint8_t (*)(void))f)(); break;
  case 2: *(uint16_t*)loc = ((uint16_t (*)(void))f)(); break;
  case 3: *(uint32_t*)loc = ((uint32_t (*)(void))f)(); break;
  case 4: *(uint64_t*)loc = ((uint64_t (*)(void))f)(); break;
  case 5: *(size_t*)loc = ((size_t (*)(void))f)(); break;
  case 6: *(float*)loc = ((float (*)(void))f)(); break;
  default: *(double*)loc = ((double (*)(void))f)(); break;
  }
  return 0;
}\n" ["hpl_mem_once_init"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_mark_persistent(size_t o) { lean_mark_persistent((lean_object*)o); return 0; }\n" ["hpl_mem_o_mark_persistent"] ["lean_mark_persistent"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_o_apply1(size_t f, size_t a) { return (size_t)lean_apply_1((lean_object*)f, (lean_object*)a); }\n" ["hpl_mem_o_apply1"] ["lean_apply_1"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_o_mark_mt(size_t o) { lean_mark_mt((lean_object*)o); return 0; }\n" ["hpl_mem_o_mark_mt"] ["lean_mark_mt"],
  blk "static __attribute__((noinline, cold, noreturn)) size_t hpl_mem_o_null_ref(void) { lean_internal_panic(\"null reference read\"); }\n" ["hpl_mem_o_null_ref"] ["lean_internal_panic"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_con(void) { return (size_t)hpl_rt_con; }\n" ["hpl_mem_con"] ["hpl_rt_con"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_plat_write(uint32_t fd, size_t p, size_t n) { hpl_plat_write((int)fd, (const void*)p, n); return 0; }\n" ["hpl_mem_plat_write"] ["hpl_plat_write"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_plat_buffer_size(uint32_t fd) { return hpl_plat_buffer_size((int)fd); }\n" ["hpl_mem_plat_buffer_size"] ["hpl_plat_buffer_size"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_plat_is_terminal(uint32_t fd) { return hpl_plat_is_terminal((int)fd) != 0; }\n" ["hpl_mem_plat_is_terminal"] ["hpl_plat_is_terminal"],
  if k.abort then blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_abort_on_panic(void) { return 1; }\n" ["hpl_mem_abort_on_panic"]
  else blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_abort_on_panic(void) { return 0; }\n" ["hpl_mem_abort_on_panic"],
  blk "static __attribute__((noinline, cold, noreturn)) uint8_t hpl_mem_plat_abort(void) { hpl_rt_exit_flush(); hpl_plat_abort(); }\n" ["hpl_mem_plat_abort"] ["hpl_rt_exit_flush", "hpl_plat_abort"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_sleep_ns(uint64_t ns) { hpl_rt_sleep_ns(ns); return 0; }\n" ["hpl_mem_sleep_ns"] ["hpl_rt_sleep_ns"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_str_data(b_lean_obj_arg s) { return (size_t)lean_string_cstr(s); }\n" ["hpl_mem_str_data"] ["lean_string_cstr"],
  blk "static inline HPL_RT_ALWAYS size_t hpl_mem_ba_data(b_lean_obj_arg b) { return (size_t)lean_sarray_cptr(b); }\n" ["hpl_mem_ba_data"] ["lean_sarray_cptr"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_keep(b_lean_obj_arg o) { (void)o; return 0; }\n" ["hpl_mem_keep"],
  blk "static inline HPL_RT_ALWAYS uint8_t hpl_mem_h_flush_all(void) { void (*f)(void) = __atomic_load_n(&hpl_rt_h_flush_hook, __ATOMIC_RELAXED); if (f) f(); return 0; }\n" ["hpl_mem_h_flush_all"] ["hpl_rt_h_flush_hook"],
  blk "#if defined(__clang__) && defined(__has_attribute)
#if __has_attribute(musttail)
#define HPL_MUSTTAIL __attribute__((musttail))
#endif
#endif
#ifndef HPL_MUSTTAIL
#define HPL_MUSTTAIL
#endif\n"]

private def heap (k : Cfg) : List Blk :=
  (if k.main && !own k then [blk "static mi_heap_t* hpl_rt_heap;\n" ["hpl_rt_heap"]] else []) ++
  [blk ("static void hpl_rt_main_heap(void) {\n" ++
    (if k.main && !own k then "  hpl_rt_heap = mi_heap_new();
  mi_theap_set_default(mi_heap_theap(hpl_rt_heap));
  lean_mi_theap_cache_init();\n" else "") ++
    "}\n") ["hpl_rt_main_heap"] (if k.main && !own k then ["hpl_rt_heap", "mi_heap_new", "mi_theap_set_default", "mi_heap_theap", "lean_mi_theap_cache_init"] else [])] ++
  if !k.main then [] else match k.alloc with
    | .hpl => [globalDef "size_t hpl_rt_live_blocks(void) { return HPL_LA_LIVE(); }\n" ["hpl_rt_live_blocks"] [la k "live"]]
    | .platform => [globalDef "size_t hpl_rt_live_blocks(void) { return __atomic_load_n(&hpl_rt_live, __ATOMIC_RELAXED); }\n" ["hpl_rt_live_blocks"] ["hpl_rt_live"]]
    | .mimalloc => [blk "static bool hpl_rt_count_block(const mi_heap_t* h, const mi_heap_area_t* a, void* b, size_t sz, void* arg) {
  (void)h; (void)a; (void)sz;
  if (b) ++*(size_t*)arg;
  return true;
}\n" ["hpl_rt_count_block"], globalDef "size_t hpl_rt_live_blocks(void) {
  size_t n = 0;
  mi_heap_visit_blocks(mi_heap_main(), true, hpl_rt_count_block, &n);
  if (hpl_rt_heap) mi_heap_visit_blocks(hpl_rt_heap, true, hpl_rt_count_block, &n);
  return n;
}\n" ["hpl_rt_live_blocks"] ["mi_heap_visit_blocks", "mi_heap_main", "hpl_rt_count_block", "hpl_rt_heap"]]

private def blocks (k : Cfg) : List Blk :=
  head ++ io k ++ handles ++ panics k ++ tls k ++
  (if k.alloc == .hpl || (!k.groups.contains "pages" && k.groups.contains "arena") then memWords k else []) ++
  alloc k ++ shims k ++ objs k ++ apply k ++ heap k

def tops (k : Cfg) : List C.Top :=
  (blocks k).map fun b => b.top.getD (if b.decls.isEmpty then .legacy b.text b.syms b.refs b.ext else .decl b.text b.decls)

def renames : List (String × String) := [("lean_alloc_ctor", "hpl_rt_alloc_ctor")]

def missing (groups : List String) : List (String × String) :=
  stubs.filterMap fun (g, n, _) => if groups.contains g then none else some (n, g)

def mainGlobals (k : Cfg) : List String :=
  let globals (main : Bool) := (blocks { k with main }).flatMap (·.ext)
  let localDefs := globals false
  (globals true).filter (!localDefs.contains ·)

end Hpl.RtC
