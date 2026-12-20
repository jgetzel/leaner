module

import Hpl.Back.EmitC.Names
import Hpl.Base.RuntimeNames
import Hpl.Front.PrimSym
public import Hpl.Back.C
import Hpl.Back.RtGlue

public section

open Lean

namespace Hpl.EmitC

private def abufCap : Nat := 1024

private def scanCap : Nat := 4096

private def poolMax : Nat := 256

private def poolBytes : Nat := 16 <<< 20

open C.Top (staticFn)

private def sizeParams (names : List String) : List (C.Ty × String) := names.map (.size, ·)

private def eachIndex (ty : C.Ty) (name : String) (bound : C.Expr) (body : C.Stmt) : C.Stmt :=
  let i := C.Expr.var name
  .forLoop [.decl ty name (decE 0)] (.bin .lt i bound) [.assign name (.bin .add i (decE 1))] body

def certPrelude : List C.Top :=
  let o := C.Expr.var "o"
  let tag := C.Expr.rd .ptrTag [o]
  let n := C.Expr.var "n"
  let scalar := C.Expr.rd .isScalar [o]
  let msg := (C.Ty.ptr (.const .char), "m")
  let fail := cst "hpl_cert_fail" [.var "m"]
  let cert (t : C.Ty) (name : String) (ps : List (C.Ty × String)) (cond : C.Expr) (ss : List C.Stmt := []) :=
    staticFn t ("hpl_cert_" ++ name) ([(.obj, "o")] ++ ps ++ [msg]) (.when cond fail :: ss)
  let full := C.Expr.cond (.bin .eq tag (.var "LeanArray"))
    (.bin .ge (pcall .arraySize [o]) (pcall .arrayCapacity [o]))
    (.bin .ge (pcall .sarraySize [o]) (pcall .sarrayCapacity [o]))
  let shape := C.Expr.cond (.bin .le tag (.var "LeanMaxCtorTag"))
    (.bin .eq (.call (.var "lean_ctor_num_objs") [o]) n)
    (.paren (.bin .land (.bin .eq n (decE 0)) (.bin .eq tag (.var "LeanString"))))
  let one := C.Expr.var "one"
  let s := C.Expr.var "s"
  let t := C.Expr.var "t"
  let mismatch := C.Expr.cond scalar (.paren (.bin .land one (.bin .ne (.rd .unbox [o]) s))) (.bin .ne tag t)
  [.include "stdio.h",
   staticFn .void "hpl_cert_fail" [msg] [
     cst "fprintf" [.var "stderr", .str "%s\n", .var "m"], cst "fflush" [.var "stderr"], cst "abort" []] .plain [.noreturn, .cold, .noinline],
   cert .void "excl" [] (.bin .land (.not scalar) (.not (pcall .isExclusive [o]))),
   cert .void "cap" [] full,
   cert .void "shape" [(.uint, "n")] (.bin .lor scalar (.not (.paren shape))),
   cert .uint "ptr_tag" [] scalar [.ret tag],
   cert .void "scalar" [] (.not scalar),
   staticFn .void "hpl_cert_selems" [(.obj, "a"), msg] [
     .decl (.ptr .obj) "p" (.call (.var "lean_array_cptr") [.var "a"]),
     .decl .size "n" (pcall .arraySize [.var "a"]),
     eachIndex .size "k" n (.when (.not (.rd .isScalar [.index (.var "p") (.var "k")])) fail)],
   cert .uint "tag1" [(.int, "one"), (.uint, "s"), (.uint, "t")] mismatch [.ret (pcall .tag1 [o, one, s, t])]]

private def keyGlobals (name : String) : List C.Top :=
  let weak : C.Link := {scope := .plain, attrs := [.weak]}
  [.item (.global weak (.named "pthread_key_t") (name ++ "_key") none),
   .item (.global weak (.named "pthread_once_t") (name ++ "_once") (some (.var "PTHREAD_ONCE_INIT")))]

private def keyInit (name : String) : C.Top :=
  staticFn .void (name ++ "_key_init") [] [
    cst "pthread_key_create" [.addr (.var (name ++ "_key")), .var (name ++ "_exit")]] .plain

private def registerKey (name : String) : List C.Stmt :=
  [cst "pthread_once" [.addr (.var (name ++ "_once")), .var (name ++ "_key_init")],
   cst "pthread_setspecific" [.var (name ++ "_key"), .cast (.ptr .void) (decE 1)]]

private def dq (field : String) : C.Expr := .member (.var "hpl_dq") field

private def queuePush : C.Top :=
  let cap := dq "cap"
  let n := dq "n"
  let bytes := C.Expr.bin .mul (.var "c") (.sizeof "lean_object*")
  staticFn .void "hpl_dq_push" [(.obj, "o")] [
    .when (.bin .eq cap (decE 0)) (.block (registerKey "hpl_dq")),
    .when (.bin .eq n cap) (.block [
      .decl .size "c" (.cond cap (.bin .mul (decE 2) cap) (decE 1024)),
      .decl (.ptr .obj) "a" (.cast (.ptr .obj) (.call (.var "realloc") [dq "a", bytes])),
      .when (.not (.var "a")) (cst "lean_internal_panic_out_of_memory" []),
      .set (dq "a") (.var "a"), .set cap (.var "c")]),
    .set (.index (dq "a") n) (.var "o"), .set n (.bin .add n (decE 1))] .plain

private def deferRef (o : C.Expr) (accrue : Bool) : C.Stmt :=
  let charge := C.Expr.bin .add (decE 1) (.call (.var "hpl_dq_fields") [o])
  let push := cst "hpl_dq_push" [o]
  let defer := if accrue then C.Stmt.block [push, .set (dq "in") (.bin .add (dq "in") (.paren charge))] else push
  .ite (.bin .land (pcall .isExclusive [o]) (.call (.var "hpl_dq_inner") [o])) defer (cst "hpl_dec_ref" [o])

private def queueDrain : C.Top :=
  let o := C.Expr.var "o"
  let n := dq "n"
  let a := dq "a"
  let budget := C.Expr.var "budget"
  let w := C.Expr.var "w"
  let c := C.Expr.var "c"
  let children := eachIndex .size "i" (.var "k") (.block [
    .decl .obj "c" (.index (.var "f") (.var "i")), .when (.rd .isScalar [c]) .cont,
    .assign "w" (.bin .add w (decE 1)), deferRef c false])
  let more := C.Expr.bin .land (.bin .gt budget (decE 0)) (.bin .gt n (decE 0))
  staticFn .void "hpl_drain" (sizeParams ["budget"]) [
    .assign "budget" (.bin .add budget (dq "in")), .set (dq "in") (decE 0),
    .forLoop [] more [] (.block [
      .set n (.bin .sub n (decE 1)), .decl .obj "o" (.index a n),
      .decl .int "arr" (.bin .eq (.rd .ptrTag [o]) (.var "LeanArray")),
      .decl (.ptr .obj) "f" (.cond (.var "arr") (.call (.var "lean_array_cptr") [o]) (pcall .ctorObjCptr [o])),
      .decl .size "k" (.call (.var "hpl_dq_fields") [o]), .decl .size "w" (decE 1), children,
      cst "lean_free_object" [o], .assign "budget" (.cond (.bin .gt budget w) (.bin .sub budget w) (decE 0))]),
    .when (.bin .land (.bin .eq n (decE 0)) a) (.block [
      cst "free" [a], .set a (decE 0), .set (dq "cap") (decE 0)])] .plain

def deferPrelude : List C.Top :=
  let o := C.Expr.var "o"
  let t := C.Expr.var "t"
  let tag := C.Expr.rd .ptrTag [o]
  let num := C.Expr.call (.var "lean_ctor_num_objs") [o]
  let size := pcall .arraySize [o]
  let hasChildren (c count : C.Expr) := C.Expr.paren (.bin .land c (.bin .gt count (decE 0)))
  let ctor := hasChildren (.bin .le t (.var "LeanMaxCtorTag")) num
  let arr := hasChildren (.bin .eq t (.var "LeanArray")) size
  [.include "pthread.h", .typedef (.agg [.ptr .obj, .size, .size, .size] ["a", "n", "cap", "in"]) "hpl_dq_t",
   .item (.global {scope := .plain, attrs := [.weak, .tls]} (.named "hpl_dq_t") "hpl_dq" none)] ++
  keyGlobals "hpl_dq" ++ [
    .item (.proto {scope := .static} .void "hpl_drain" (sizeParams ["budget"])),
    staticFn .void "hpl_dq_exit" [(.ptr .void, "p")] [
      .expr (.cast .void (.var "p")),
      .forLoop [] (.bin .gt (dq "n") (decE 0)) [] (cst "hpl_drain" [.bin .div (.var "SIZE_MAX") (decE 2)])] .plain,
    keyInit "hpl_dq",
    staticFn .int "hpl_dq_inner" [(.obj, "o")] [.decl .uint "t" tag, .ret (.bin .lor ctor arr)],
    staticFn .size "hpl_dq_fields" [(.obj, "o")] [.ret (.cond (.bin .eq tag (.var "LeanArray")) size num)],
    queuePush, staticFn .void "hpl_dec_defer" [(.obj, "o")] [.when (.rd .isScalar [o]) .retVoid, deferRef o true], queueDrain]

private def storeAtEnd (ptr : String) (obj : Bool) (value : C.Expr) : List C.Stmt :=
  let a := C.Expr.var "a"
  let n := C.Expr.var "n"
  let view := if obj then "lean_to_array" else "lean_to_sarray"
  [.set (.index (.call (.var ptr) [a]) n) value,
   .set (.arrow (.call (.var view) [a]) "m_size") (.bin .add n (decE 1)), .ret a]

private def rtStore (sym : String) (t : C.Ty) (x ptr : String) (es : C.Expr) : C.Top :=
  let a := C.Expr.var "a"
  staticFn .obj sym [(.obj, "a"), (t, x)] ([
    .expr (C.FnMacro.flatCheck.call [a, .var "HPL_RT_SARR", es, decE 1]),
    .decl .size "n" (pcall .sarraySize [a])] ++ storeAtEnd ptr false (.var x))

private def rtCopy : C.Top :=
  let d := C.Expr.var "d"
  let sz := C.Expr.var "sz"
  let e := C.Expr.var "e"
  let grow := C.Expr.bin .gt e sz
  let pos (x i : String) := C.Expr.bin .add (.call (.var "lean_sarray_cptr") [.var x]) (.var i)
  staticFn .obj "hpl_rt_ba_copy" ([(.obj, "d"), (.named "b_lean_obj_arg", "s")] ++ sizeParams ["so", "o", "l"]) [
    .decl .size "sz" (pcall .sarraySize [d]), .decl .size "e" (.bin .add (.var "o") (.var "l")),
    .expr (C.FnMacro.flatCheck.call [d, .var "HPL_RT_SARR", decE 1, .cond grow (.bin .sub e sz) (decE 0)]),
    cst "memcpy" [pos "d" "o", pos "s" "so", .var "l"],
    .when grow (.set (.arrow (.call (.var "lean_to_sarray") [d]) "m_size") e), .ret d]

private def memFn (ret : C.Ty) (name : String) (params : List (C.Ty × String)) (body : List C.Stmt) : C.Top :=
  staticFn ret ("hpl_mem_" ++ name) params body .always

private def wordOps (raw : Bool) : List C.Top :=
  let order := C.Expr.var "__ATOMIC_SEQ_CST"
  let addr : C.Expr := if raw then .cast (.ptr .size) (.var "a")
    else .cast (.ptr .size) (.paren (.bin .add (.cast (.ptr .char) (.var "o")) (.var "off")))
  let params := if raw then ["a"] else ["o", "off"]
  let fn (t : C.Ty) (name : String) (ps : List String) (ss : List C.Stmt) :=
    if raw then staticFn t ("hpl_raw_" ++ name) (sizeParams (params ++ ps)) ss
    else memFn t ("a" ++ name ++ "w") (sizeParams (params ++ ps)) ss
  [fn .size "load" [] [.retCall false (cfn "__atomic_load_n") [addr, order]],
   fn .u8 "store" ["v"] [cst "__atomic_store_n" [addr, .var "v", order], .ret (decE 0)],
   fn .u8 "cas" ["e", "n"] [.retCall false (cfn "__atomic_compare_exchange_n") [addr, .addr (.var "e"), .var "n", decE 0, order, order]]]

private def rawOps : C.Top :=
  let fn := C.Expr.paren (.cast (.fnPtr .void [.size]) (.var "f"))
  .ifs [(.not (.defined .rawLoad), wordOps true ++
    [staticFn .u8 "hpl_raw_call" (sizeParams ["f", "x"]) [.call none (.c fn) [.var "x"], .ret (decE 0)]])] []

private def memAccess : List C.Top :=
  let widths : List (String × C.Ty) := [("8", .u8), ("16", .u16), ("32", .u32), ("w", .size), ("64", .u64)]
  let params := sizeParams ["o", "off"]
  let pos (t : C.Ty) := C.Expr.bin .add (.cast (.ptr t) (.var "o")) (.var "off")
  let write (t : C.Ty) := C.Expr.cast (.ptr t) (.paren (pos .char))
  let loads := widths.map fun (w, t) =>
    let ptr := C.Expr.cast (.ptr (.const t)) (.paren (pos (.const .char)))
    let load := memFn t ("load" ++ w)
    if t != .u32 then load params [.ret (.deref ptr)] else
    let mt := C.Expr.var "mt"
    let load32 := load ((.u8, "mt") :: params)
    let atom := C.Expr.call (.var "__atomic_load_n") [ptr, .var "__ATOMIC_RELAXED"]
    C.Top.ifs [(.defined .leanTsan, [load32 [.ret (.cond mt atom (.deref ptr))]])]
      [load32 [.expr (.cast .void mt), .ret (.deref ptr)]]
  let stores := widths.map fun (w, t) =>
    memFn .u8 ("store" ++ w) (params ++ [(t, "v")]) [.set (.deref (write t)) (.var "v"), .ret (decE 0)]
  let n := C.Expr.var "n"
  let cptr (x : String) := C.Expr.cast (.ptr (.const .void)) (.var x)
  let cmp := pcall .memcmp [cptr "a", cptr "b", n]
  let r := C.Expr.var "r"
  loads ++ stores ++ wordOps false ++ [
    memFn .size "xchgw" (params ++ [(.size, "v")]) [.retCall false (cfn "__atomic_exchange_n") [write .size, .var "v", .var "__ATOMIC_SEQ_CST"]],
    memFn .u8 "copy" (sizeParams ["d", "s", "n"]) [cst "memcpy" [.cast (.ptr .void) (.var "d"), cptr "s", n], .ret (decE 0)],
    memFn .u8 "zero" (params ++ [(.size, "n")]) [cst "memset" [pos .char, decE 0, n], .ret (decE 0)],
    memFn .u8 "eq" (sizeParams ["a", "b", "n"]) [.ret (.bin .eq cmp (decE 0))],
    memFn .u8 "cmp" (sizeParams ["a", "b", "n"]) [.decl .int "r" cmp, .ret (.cond (.bin .lt r (decE 0)) (decE 0) (.cond (.bin .gt r (decE 0)) (decE 2) (decE 1)))]]

private def memAlloc : List C.Top :=
  let alloc (name f : String) (ps : List String) (as : List C.Expr) :=
    memFn .size name (sizeParams ps) [.ret (.cast .size (.call (.var f) as))]
  let obj (x : String) := C.Expr.cast .obj (.var x)
  let release (name f : String) := memFn .u8 name (sizeParams ["o"]) [cst f [obj "o"], .ret (decE 0)]
  let usable (f : String) (arg : C.Expr) := memFn .size "usable" (sizeParams ["o"]) [.retCall false (cfn f) [arg]]
  let inc (hdr : String) : C.Stmt := .expr (C.FnMacro.inplace.call [.var hdr])
  let copy (name x : String) := alloc name ("lean_" ++ name) [x, "cap"] [obj x, .var "cap"]
  [alloc "obj_alloc" "lean_alloc_object" ["n"] [.var "n"], release "obj_free" "lean_free_object",
   alloc "small_alloc" "lean_alloc_small_object" ["n"] [.cast .uint (.var "n")], release "small_free" "lean_free_small_object",
   release "inc" "lean_inc", release "dec_ref" "hpl_dec_ref", release "inc_ref" "lean_inc_ref",
   staticFn .size "hpl_mem_overflow" [] [cst "lean_internal_panic_overflow" []] .plain [.noinline, .cold, .noreturn],
   staticFn .size "hpl_mem_oom" [] [cst "lean_internal_panic_out_of_memory" []] .plain [.noinline, .cold, .noreturn],
   .ifs [(.defined .leanMi, [usable "hpl_usable" (.cast (.ptr (.const .void)) (.var "o"))])]
     [usable "lean_object_byte_size" (obj "o")],
   memFn .u8 "inplace" [(.u8, "str")] [.ite (.var "str") (inc "HPL_RT_STR") (inc "HPL_RT_SARR"), .ret (decE 0)],
   alloc "alloc_string" "lean_alloc_string" ["sz", "cap", "len"] [.var "sz", .var "cap", .var "len"],
   alloc "alloc_sarray" "lean_alloc_sarray" ["es", "sz", "cap"] [.cast .uint (.var "es"), .var "sz", .var "cap"],
   copy "copy_string" "s", copy "copy_string_nonlinear" "s", copy "copy_sarray" "a", copy "copy_sarray_nonlinear" "a",
   memFn .u8 "str_check" (sizeParams ["s", "n"]) [.expr (C.FnMacro.strCheck.call [obj "s", .var "n"]), .ret (decE 0)],
   staticFn .size "hpl_mem_panic" [(.named "b_lean_obj_arg", "msg")]
     [cst "lean_internal_panic" [.call (.var "lean_string_cstr") [.var "msg"]]] .plain [.noinline, .cold, .noreturn]]

private def dropExcl (mutant : Bool) : C.Top :=
  let o := C.Expr.var "o"
  let boxed := C.Expr.not (.rd .isScalar [o])
  let rc := C.Expr.call (.var "lean_internal_get_rc") [o]
  let test := if mutant then C.Expr.bin .land boxed (.bin .gt rc (decE 0)) else
    .bin .land (.bin .land boxed (.not (pcall .likely [.bin .gt rc (decE 1)]))) (.bin .eq rc (decE 1))
  .fnMacro .dropExcl (.expr (.paren test))

private def resetCopy : C.Top :=
  let r := C.Expr.var "hpl_rc_"
  let alloc := C.Expr.call (.var "lean_alloc_ctor") [.var "tag", .var "objs", .var "ssz"]
  let bytes := C.Expr.bin .add (.bin .mul (.paren (.var "objs")) (.sizeof "void*")) (.paren (.var "ssz"))
  .fnMacro .resetCopy (.value [.stmt (.decl .obj "hpl_rc_" alloc),
    .stmt (cst "memcpy" [pcall .ctorObjCptr [r], pcall .ctorObjCptr [.var "x"], bytes])] r)

private def simdCast (m : C.FnMacro) (src : C.MacroStep) (x : String) (t : C.Ty) (y : String) : C.Top :=
  .fnMacro m (.value [src, .uninit t y, .stmt (.staticAssert (.bin .eq (.sizeof y) (.sizeof x)) "simd layout"),
    .stmt (cst "memcpy" [.addr (.var y), .addr (.var x), .sizeof y])] (.var y))

private def simdTypes : C.Top :=
  let cond := C.Pp.and (.and (.defined .gnu) (.defined .byteOrder)) (.eq .byteOrder .littleEndian)
  C.Top.guarded .simd [.ifs [(cond, [
    .vector .f64 "hpl_f64x2" (decE 16), .vector .f64 "hpl_f64x4" (decE 32), .vector .u32 "hpl_u32x4" (decE 16), .vector .u32 "hpl_u32x8" (decE 32),
    simdCast .s2v (.like (.var "s") "hpl_s2" (.paren (.var "s"))) "hpl_s2" (.named "VT") "hpl_w2",
    simdCast .v2s (.stmt (.decl (.named "VT") "hpl_w" (.paren (.var "w")))) "hpl_w" (.named "R") "hpl_s"])] []]

private def noOp (m : C.FnMacro) : C.Top := .fnMacro m (.expr (.paren (.cast .void (decE 0))))

private def inplace : C.Top :=
  let inc (s : String) : C.Stmt := .assign s (.bin .add (.var s) (decE 1))
  .fnMacro .inplace (.once [.ite (.bin .eq (.paren (.var "hdr")) (.var "HPL_RT_STR")) (inc "hpl_rt_str_inplace") (inc "hpl_rt_sarr_inplace")])

private def stringAccess : List C.Top :=
  let s := C.Expr.var "s"
  let p := C.Expr.var "p"
  let n := C.Expr.var "n"
  let arg := C.Ty.named "b_lean_obj_arg"
  let i := C.Expr.rd .unbox [p]
  let index (name : String) (op : C.BinOp) (over : C.Expr) :=
    staticFn .size name [(arg, "s"), (arg, "p")] [
      .decl .size "n" (.call (.var "hpl_rt_str_size") [s]),
      .ret (.cond (.bin .land (.rd .isScalar [p]) (.bin op i n)) i over)]
  [.item (.proto { scope := .plain } .obj "lean_string_utf8_extract_fast" (List.replicate 3 (.obj, ""))),
   staticFn .size "hpl_rt_str_size" [(arg, "s")] [
     .decl .size "n" (.bin .sub (.call (.var "lean_string_size") [s]) (decE 1)),
     .unreachableIf (.not (.paren (.bin .lt n (.var "LEAN_MAX_SMALL_NAT")))), .ret n],
   staticFn .size "hpl_rt_str_length" [(arg, "s")] [.retCall false (cfn "lean_string_len") [s]],
   index "hpl_rt_str_index" .lt n,
   index "hpl_rt_str_bound" .le (.bin .add n (decE 1)),
   staticFn .u8 "hpl_rt_str_byte" [(arg, "s"), (.size, "i")] [.ret (.cast .u8 (.index (.call (.var "lean_string_cstr") [s]) (.var "i")))]]

private def flatChecks : C.Top :=
  let s := C.Expr.var "s"
  let hdr := C.Expr.var "hdr"
  let es := C.Expr.var "es"
  let params := [(C.Ty.obj, "s")] ++ sizeParams ["hdr", "es"]
  let cap := C.Expr.arrow (C.FnMacro.rtFlat.call [s]) "m_capacity"
  let size := C.Expr.arrow (C.FnMacro.rtFlat.call [s]) "m_size"
  let guard (cond : C.Expr) (str arr : String) : C.Stmt :=
    .when cond (cst "lean_internal_panic" [.cond (.bin .eq hdr (.var "HPL_RT_STR")) (.str str) (.str arr)])
  let check := staticFn .void "hpl_rt_flat_ck" (params ++ [(.size, "k")]) [
    guard (.not (pcall .isExclusive [s])) "HplRt.String: a write into a string that is not exclusive" "HplRt: a write into a scalar array that is not exclusive",
    guard (.bin .gt (.bin .add size (.var "k")) cap) "HplRt.String: a write past m_capacity" "HplRt: a write past a scalar array's m_capacity",
    guard (.bin .gt cap (.call (.var "hpl_rt_flat_block") [s, hdr, es])) "HplRt.String: m_capacity past the allocator's block" "HplRt: a scalar array's m_capacity past the allocator's block"]
  let block (e : C.Expr) := staticFn .size "hpl_rt_flat_block" params [.ret e]
  let allocated := C.Expr.bin .div (.paren (.bin .sub (.call (.var "hpl_usable") [s]) hdr)) es
  let counter (x : String) := C.Top.item (.global { scope := .static } .size x none)
  let report := staticFn .void "hpl_rt_str_report" [] [
    cst "fprintf" [.var "stderr", .str "rt-str-inplace %zu\nrt-sarr-inplace %zu\n", .var "hpl_rt_str_inplace", .var "hpl_rt_sarr_inplace"]] .plain [.destructor]
  .ifs [(.defined (.knob .checkString), [.include "stdio.h", counter "hpl_rt_str_inplace", counter "hpl_rt_sarr_inplace",
    .ifs [(.defined .leanMi, [block allocated])] [block cap], report, check, inplace])] [noOp .flatCheck, noOp .inplace]

private def ptrMacro (m : C.FnMacro) (t : C.Ty) (e : C.Expr := .var "o") : C.Top :=
  .fnMacro m (.expr (.paren (.cast (.ptr t) (.paren e))))

private def intBoth : C.Top :=
  let v (s : String) := C.Expr.cast .size (.paren (.var s))
  .fnMacro .intBoth (.expr (.paren (pcall .likely [.bin .band (.bin .band (v "a") (v "b")) (decE 1)])))

private def intSlow : C.Top :=
  let call := C.Expr.call (.var "F") [.var "la", .var "lb"]
  let box (s : String) : C.MacroStep := .stmt (.decl .obj ("l" ++ s) (.call (.var "hpl_i_tl") [.var s]))
  let release (s : String) : C.MacroStep := .stmt (cst "hpl_i_tf" [.var s, .var ("l" ++ s)])
  .fnMacro .intSlow (.seq [box "a", box "b", .like call "rr" call, release "a", release "b"])

private def walkCopy : C.Top :=
  let diff := C.Expr.bin .ne (.paren (.var "a")) (.paren (.var "b"))
  .fnMacro .walkCopy (.once [.when diff (cst "__atomic_fetch_add" [.addr (.var "hpl_walk_copies"), decE 1, .var "__ATOMIC_RELAXED"])])

def gmpBinary : C.Top :=
  let input (v t x : String) : C.MacroStep :=
    let as : List C.Expr := [.var x, .addr (.var t)]
    .stmt (.decl (.named "hpl_bng") v (.cond (.var "isInt") (.call (.var "hpl_bng_int") as) (.call (.var "hpl_bng_nat") as)))
  let mpz := C.Ty.named "hpl_mpz"
  let limb (v z : String) : C.MacroStep := .stmt (.decl mpz z (.call (.var "hpl_bng_z") [.var v, .member (.var v) "neg"]))
  let r := C.Expr.addr (.var "r")
  .fnMacro .gmpBinary (.seq [.uninit .u64 "t1", .uninit .u64 "t2", input "va" "t1" "a1", input "vb" "t2" "a2",
    limb "va" "za", limb "vb" "zb", .uninit mpz "r", .stmt (cst "__gmpz_init" [r]),
    .stmt (cst "F" [r, .addr (.var "za"), .addr (.var "zb")]), .stmt (.ret (.call (.var "hpl_bng_of_z") [r, .var "isInt"]))])

private def poolMember (field : String) : C.Expr := .member (.var "hpl_pool") field

private def poolNext (o : C.Expr) : C.Expr :=
  .deref (.cast (.ptr .obj) (.paren (.bin .add (.cast (.ptr .char) o) (.sizeof "lean_object"))))

private def poolHead : C.Stmt :=
  let i := C.Expr.bin .sub (.bin .div (.var "sz") (decE 8)) (decE 1)
  .decl (.ptr .obj) "h" (.addr (.index (poolMember "head") i))

private def poolLifetime : List C.Top :=
  let heads := poolMax / 8
  let head := C.Expr.index (poolMember "head") (.var "i")
  let o := C.Expr.var "o"
  let clear := eachIndex .uint "i" (decE heads) (.block [
    .decl .obj "o" head, .set head (.var "NULL"),
    .forLoop [] o [] (.block [.decl .obj "n" (poolNext o), cst "hpl_free_small" [o], .assign "o" (.var "n")])])
  let hook (ss : List C.Stmt) := staticFn .void "hpl_pool_hook" [] ss .plain
  let ptr := C.Ty.ptr .void
  let ext : C.Link := {scope := .extern}
  [.knob .poolBytes poolBytes, .typedef (.agg [.arrN .obj heads, .size, .int] ["head", "room", "key"]) "hpl_pool_t",
   .item (.global {scope := .plain, attrs := [.weak, .tlsLe, .tls]} (.named "hpl_pool_t") "hpl_pool" none)] ++
  keyGlobals "hpl_pool" ++ [
    staticFn .void "hpl_pool_exit" [(ptr, "p")] [
      .expr (.cast .void (.var "p")), .set (poolMember "room") (decE 0), clear] .plain,
    .ifs [(.defined .glibc, [
      .item (.proto ext .int "__cxa_thread_atexit_impl" [(.fnPtr .void [ptr], ""), (ptr, ""), (ptr, "")]),
      .item (.global ext ptr "__dso_handle" none),
      hook [cst "__cxa_thread_atexit_impl" [.var "hpl_pool_exit", .var "NULL", .addr (.var "__dso_handle")]]])]
      [keyInit "hpl_pool", hook (registerKey "hpl_pool")]]

private def poolRelease : List C.Top :=
  let o := C.Expr.var "o"
  let sz := C.Expr.var "sz"
  let h := C.Expr.deref (.var "h")
  let room := poolMember "room"
  let key := poolMember "key"
  let params := [(C.Ty.obj, "o"), (.size, "sz")]
  let link := cst "hpl_pool_link" [o, sz]
  let free := cst "hpl_free_small" [o]
  let full := C.Expr.call (.var "LEAN_UNLIKELY") [.bin .gt sz room]
  [staticFn .void "hpl_pool_link" params [
     .set room (.bin .sub room sz), poolHead, .set (poolNext o) h, .set h o],
   staticFn .void "hpl_pool_full" params [
     .when (.not key) (.block [
       cst "hpl_pool_hook" [], .set key (decE 1), .set room (.var "HPL_POOL_BYTES"),
       .when (.bin .le sz room) (.block [link, .retVoid])]), free] .plain [.noinline],
   staticFn .void "hpl_pool_add" params [
     .when (.bin .gt sz (decE poolMax)) (.block [free, .retVoid]),
     .when full (.block [cst "hpl_pool_full" [o, sz], .retVoid]), link],
   staticFn .void "hpl_pool_put" params [
     cst "hpl_pool_add" [o, .call (.var "lean_align") [sz, .var "LEAN_OBJECT_SIZE_DELTA"]]],
   staticFn .void "hpl_pool_give" [(.obj, "o")] [
     cst "hpl_pool_add" [o, .call (.var "lean_small_object_size") [o]]]]

private def poolAlloc : C.Top :=
  let o := C.Expr.var "o"
  let sz := C.Expr.var "sz"
  let raw := C.Expr.var "raw"
  let h := C.Expr.deref (.var "h")
  let tag := C.Expr.var "tag"
  let n := C.Expr.var "num_objs"
  let s := C.Expr.var "scalar_sz"
  let bytes := C.Expr.bin .add (.bin .add (.sizeof "lean_ctor_object") (.bin .mul (.sizeof "void*") n)) s
  let tail := C.Expr.paren (.cast (.ptr .size) (.paren (.bin .add (.cast (.ptr .char) o) sz)))
  let room := poolMember "room"
  staticFn .obj "hpl_alloc_ctor" [(.uint, "tag"), (.uint, "num_objs"), (.uint, "scalar_sz")] [
    .decl .size "raw" bytes, .decl .size "sz" (.call (.var "lean_align") [raw, .var "LEAN_OBJECT_SIZE_DELTA"]),
    .when (.bin .le sz (decE poolMax)) (.block [poolHead,
      .when h (.block [
        cst "lean_inc_heartbeat" [], .decl .obj "o" h, .set h (poolNext o), .set room (.bin .add room sz),
        .when (.bin .gt sz raw) (.set (.index tail (.neg (decE 1))) (decE 0)),
        cst "lean_set_st_header" [o, tag, n], .ret o])]),
    .retCall false (cfn "lean_alloc_ctor") [tag, n, s]] .always

def dropPrelude (pool : Bool) : List C.Top :=
  let test := C.Top.ifs [(.defined (.knob .mutantDrop), [dropExcl true])] [dropExcl false]
  [C.Top.guarded .drop (test :: (if pool then poolLifetime ++ poolRelease ++ [poolAlloc] else []))]

private def arrayBuffer : List C.Top :=
  let noKey := C.Expr.paren (.cast .obj (decE 1))
  let slot := C.Expr.var "hpl_abuf_slot"
  let b := C.Expr.var "b"
  let live := C.Expr.bin .land (.bin .ne b (.var "NULL")) (.bin .ne b noKey)
  [.item (.global {scope := .plain, attrs := [.weak, .tlsIe, .tls]} .obj "hpl_abuf_slot" (some noKey))] ++
  keyGlobals "hpl_abuf" ++ [
    staticFn .void "hpl_abuf_exit" [(.ptr .void, "p")] [
      .expr (.cast .void (.var "p")), .decl .obj "b" slot, .set slot (.var "NULL"),
      .when live (cst "lean_free_object" [b])] .plain,
    keyInit "hpl_abuf",
    staticFn .void "hpl_abuf_first" [(.obj, "o")] (registerKey "hpl_abuf" ++ [
      .set (.arrow (.call (.var "lean_to_array") [.var "o"]) "m_size") (decE 0),
      .set slot (.var "o")]) .plain [.noinline]]

private def allocLean : C.Top :=
  let ptr := C.Ty.ptr .void
  let alloc (name f x : String) := staticFn ptr name (sizeParams [x]) [.retCall false (cfn f) [.var x]]
  let free (name : String) := staticFn .void name [(ptr, "p")] [cst "mi_free" [.var "p"]]
  .ifs [(.not (.link .rtStart), [
    alloc "hpl_alloc_small" "mi_malloc_small" "sz", alloc "hpl_alloc" "mi_malloc" "n",
    free "hpl_free", free "hpl_free_small",
    staticFn .size "hpl_usable" [(.ptr (.const .void), "p")] [.retCall false (cfn "mi_usable_size") [.var "p"]],
    staticFn .void "hpl_thread_attach" [] [], staticFn .void "hpl_thread_detach" [] []])] []

private def arrData (e : C.Expr) : C.Expr := .call (.var "lean_array_cptr") [e]

private def arrSizeField (e : C.Expr) : C.Expr := .arrow (.call (.var "lean_to_array") [e]) "m_size"

private def scanWords : C.Top :=
  let p := C.Expr.var "p"
  let q := C.Expr.var "q"
  let n := C.Expr.var "n"
  let i := C.Expr.var "i"
  let v := C.Expr.var "v"
  let w := C.Expr.var "w"
  let s := C.Expr.var "s"
  let t := C.Expr.var "t"
  let vec := C.Ty.named "hpl_w2"
  let pair (a b : C.Expr → C.Expr) :=
    let load (f : C.Expr → C.Expr) := C.Expr.deref (.cast (.ptr (.const vec)) (f q))
    let store (f : C.Expr → C.Expr) (e : C.Expr) := C.Stmt.set (.deref (.cast (.ptr vec) (f p))) e
    [C.Stmt.decl vec "v" (load a), .decl vec "w" (load b), .when p (.block [store a v, store b w])]
  let last (k : Nat) (ptr : C.Expr) := C.Expr.paren (.bin .sub (.bin .add ptr n) (decE k))
  let atI (ptr : C.Expr) := C.Expr.bin .add ptr i
  let both (z : C.Expr) := C.Expr.bin .band (.index z (decE 0)) (.index z (decE 1))
  let one := C.Expr.index q (decE 0)
  let short := C.Stmt.when (.bin .lt n (decE 2)) (.block [
    .when (.bin .eq n (decE 0)) (.ret (decE 1)), .when p (.set (.index p (decE 0)) one),
    .ret (.bin .band (.cast .size one) (decE 1))])
  let combine := [C.Stmt.assign "s" (.bin .band s v), .assign "t" (.bin .band t w)]
  let init := C.Expr.braces [decE 1, decE 1]
  let next := C.Expr.bin .add i (decE 4)
  let load := pair (fun x => .paren (atI x)) (fun x => .paren (.bin .add (atI x) (decE 2)))
  let src := C.Ty.ptr (.const (.ptr (.named "lean_object")))
  staticFn .size "hpl_scan_words" [(.ptr .obj, "p"), (src, "q"), (.size, "n")] [
    .when (.bin .lt n (decE 4)) (.block ([short] ++ pair id (last 2) ++ [
      .assign "v" (.bin .band v w), .ret (.bin .band (both v) (decE 1))])),
    .decl vec "s" init, .decl vec "t" init, .decl .size "i" (decE 0),
    .forLoop [] (.bin .le next n) [.assign "i" next] (.block (load ++ combine)),
    .when (.bin .lt i n) (.block (pair (last 4) (last 2) ++ combine)),
    .assign "s" (.bin .band s t), .ret (both s)]

private def scanArray (o : C.Expr) : C.Expr :=
  .call (.var "hpl_scan_words") [.var "NULL", arrData o, pcall .arraySize [o]]

private def arrayDecrement (scalar : Bool) : List C.Top :=
  let o := C.Expr.var "o"
  let rc := C.Expr.call (.var "lean_internal_get_rc") [o]
  let slot := C.Expr.var "hpl_abuf_slot"
  let b := if scalar then slot else C.Expr.var "b"
  let single := C.Expr.bin .land (.bin .eq (.rd .ptrTag [o]) (.var "LeanArray")) (.bin .eq rc (decE 1))
  let fits := C.Expr.bin .land single (.bin .le (pcall .arrayCapacity [o]) (decE abufCap))
  let empty := C.Expr.bin .le (.cast .size b) (decE 1)
  let first := C.Expr.call (.var "LEAN_UNLIKELY") [.bin .ne b (.var "NULL")]
  let save := C.Stmt.block [
    .when first (.block [cst "hpl_abuf_first" [o], .retVoid]),
    .set (arrSizeField o) (decE 0), .set slot o, .retVoid]
  let cache := if scalar then C.Stmt.when (.bin .land fits empty) save else
    .when fits (.block [.decl .obj "b" slot, .when (.bin .land empty (scanArray o)) save])
  let cold := if scalar then "hpl_dec_ref_cold_s" else "hpl_dec_ref_cold"
  let dec := if scalar then "hpl_dec_s" else "hpl_dec_ref"
  let fn (name : String) (ss : List C.Stmt) := staticFn .void name [(.obj, "o")] ss .hint [.leanAlways]
  [staticFn .void cold [(.obj, "o")] [cache, cst "lean_dec_ref_cold" [o]] .plain [.noinline],
   fn dec [.ite (pcall .likely [.bin .gt rc (decE 1)]) (cst "lean_internal_sub_rc" [o, decE 1])
     (.when (.bin .ne rc (decE 0)) (cst cold [o]))],
   if scalar then staticFn .void "hpl_release_s" [(.obj, "o")] [cst cold [o]]
   else fn "hpl_dec" [.when (.not (.rd .isScalar [o])) (cst dec [o])]]

private def arrayScan : List C.Top :=
  let bytes := C.Expr.sizeof "size_t"
  let a := C.Expr.var "a"
  let n := C.Expr.var "n"
  [.vector .size "hpl_w2" (.bin .mul (decE 2) bytes) (some bytes) true, scanWords,
   staticFn .u8 "hpl_small_elems" [(.named "b_lean_obj_arg", "a")] [
     .decl .size "n" (pcall .arraySize [a]),
     .ret (.bin .land (.bin .le n (decE scanCap)) (.call (.var "hpl_scan_words") [.var "NULL", arrData a, n]))]] ++
  arrayDecrement true ++ arrayDecrement false

private def arrCopy (scalar : Bool) : C.Top :=
  let a := C.Expr.var "a"
  let b := C.Expr.var "b"
  let n := C.Expr.var "n"
  let q := C.Expr.var "q"
  let bad := C.Expr.bin .lor (.bin .le (.cast .size b) (decE 1))
    (.bin .lt (pcall .arrayCapacity [b]) (pcall .arrayCapacity [a]))
  let fallback := C.Expr.bin .lor bad (.call (.var "lean_array_is_marked_linear") [a])
  let size := C.Stmt.decl .size "n" (pcall .arraySize [a])
  let copy : List C.Stmt := if scalar then
    [size, cst "memcpy" [arrData b, arrData a, .bin .mul n (.sizeof "lean_object*")]]
  else
    [.decl (.ptr .obj) "q" (arrData a), size,
     .when (.not (.call (.var "hpl_scan_words") [arrData b, q, n]))
       (eachIndex .size "i" n (cst "lean_inc" [.index q (.var "i")]))]
  staticFn .obj (if scalar then "hpl_copy_array_s" else "hpl_copy_array") [(.obj, "a")] ([
    .decl .obj "b" (.var "hpl_abuf_slot"),
    .when fallback (.retCall false (cfn "lean_copy_expand_array_nonlinear") [a, .var "false"]),
    .assign "hpl_abuf_slot" (.var "NULL")] ++ copy ++ [
    cst "lean_set_st_header" [b, .var "LeanArray", decE 0], .set (arrSizeField b) n,
    cst (if scalar then "hpl_dec_s" else "hpl_dec_ref") [a], .ret b]) .plain [.noinline]

private def arrSet (op : String → String) (elem : C.Ty) (write : List C.Stmt) (unique : Bool) : List C.Top :=
  let obj := elem == .obj
  let a := C.Expr.var "a"
  let i := C.Expr.var "i"
  let v := C.Expr.var "v"
  let arg := C.Ty.named "b_lean_obj_arg"
  let ix := C.Expr.rd .unbox [i]
  let scalar := C.Expr.rd .isScalar [i]
  let size := pcall (if obj then .arraySize else .sarraySize) [a]
  let use := C.Stmt.retCall false (cfn (op "uset")) [a, ix, v]
  let valid := C.Expr.bin .land scalar (.bin .lt ix size)
  let checked : List C.Stmt := if obj then
    [.when (if unique then pcall .likely [valid] else valid) use, .retCall false (cfn "lean_array_set_panic") [a, v]]
  else
    [.when (.bin .lor (.not scalar) (.bin .ge ix size)) (.ret a), use]
  let fn (s : String) (ty : C.Ty) (ss : List C.Stmt) :=
    staticFn .obj (op s) [(.obj, "a"), (ty, "i"), (elem, "v")] ss (compact := unique)
  [fn "uset" .size write, fn "fset" arg [use], fn "set" arg checked]

private def arrOps (scalar unique : Bool) : List C.Top × List C.Top :=
  let a := C.Expr.var "a"
  let i := C.Expr.var "i"
  let j := C.Expr.var "j"
  let r := if unique then a else C.Expr.var "r"
  let n := C.Expr.var "n"
  let v := C.Expr.var "v"
  let p := C.Expr.var "p"
  let arg := C.Ty.named "b_lean_obj_arg"
  let ix := C.Expr.rd .unbox [i]
  let jx := C.Expr.rd .unbox [j]
  let size := pcall .arraySize [a]
  let name (s : String) := if scalar then s ++ "_s" else s
  let op (s : String) := if unique then Rt.uncheckedName ("lean_array_" ++ s) scalar else name ("hpl_array_" ++ s)
  let fn (s : String) (ps : List (C.Ty × String)) (ss : List C.Stmt) :=
    staticFn .obj (op s) ((.obj, "a") :: ps) ss (compact := unique)
  let ensure := name "hpl_ensure_exclusive_array"
  let prep : List C.Top := if unique then [] else [staticFn .obj ensure [(.obj, "a")] [
    .ret (.cond (pcall .likely [pcall .isExclusive [a]]) a (.call (.var (name "hpl_copy_array")) [a]))]]
  let excl : List C.Stmt := if unique then [] else [.decl .obj "r" (.call (.var ensure) [a])]
  let write : List C.Stmt := if scalar then [.set (.index (arrData r) i) v]
    else [.decl (.ptr .obj) "p" (.bin .add (arrData r) i), cst "hpl_dec" [.deref p], .set (.deref p) v]
  let pop : List C.Stmt := if scalar then [.when (.bin .ne n (decE 0)) (.set (arrSizeField r) (.bin .sub n (decE 1)))]
    else [.when (.bin .eq n (decE 0)) (.ret r), .assign "n" (.bin .sub n (decE 1)),
      .set (arrSizeField r) n, cst "hpl_dec" [.index (arrData r) n]]
  let swap := C.Stmt.retCall false (cfn (op "uswap")) [a, ix, jx]
  let nonScalar := C.Expr.bin .lor (.not (.rd .isScalar [i])) (.not (.rd .isScalar [j]))
  let invalid := C.Expr.bin .lor (.bin .lor nonScalar (.bin .ge ix size)) (.bin .ge jx size)
  let swaps := if unique && scalar then [] else [
    fn "uswap" [(.size, "i"), (.size, "j")] (excl ++ [
      .decl (.ptr .obj) "p" (arrData r), .decl .obj "t" (.index p i),
      .set (.index p i) (.index p j), .set (.index p j) (.var "t"), .ret r]),
    fn "fswap" [(arg, "i"), (arg, "j")] [swap],
    fn "swap" [(arg, "i"), (arg, "j")] [.when invalid (.ret a), swap]]
  (prep ++ arrSet op .obj (excl ++ write ++ [.ret r]) unique ++
    [fn "pop" [] (excl ++ [.decl .size "n" (pcall .arraySize [r])] ++ pop ++ [.ret r])], swaps)

private def arrPush (stem : String) (elem : C.Ty) (ptr : String) (grow : C.Stmt) : C.Top × C.Top :=
  let a := C.Expr.var "a"
  let obj := elem == .obj
  let n := C.Expr.var "n"
  let size := C.Stmt.decl .size "n" (pcall (if obj then .arraySize else .sarraySize) [a])
  let room := C.Expr.bin .lt n (pcall (if obj then .arrayCapacity else .sarrayCapacity) [a])
  let store := storeAtEnd ptr obj (.var "v")
  let base := "lean_" ++ stem ++ "push"
  let push (name : String) (body : List C.Stmt) :=
    staticFn .obj name [(.obj, "a"), (elem, "v")] (size :: body) (compact := true)
  (push (Rt.uncheckedName base) [.when (pcall .likely [room]) (.block store), grow], push (Rt.noCapacityCheckName base) store)

private def uniqueArrays : List C.Top :=
  let a := C.Expr.var "a"
  let v := C.Expr.var "v"
  let push := arrPush "array_" .obj "lean_array_cptr" (.retCall false (cfn "lean_array_push") [a, v])
  let flat (stem : String) (elem : C.Ty) (ptr store : String) (room : Rt.Row) :=
    let write := C.Stmt.set (.index (.call (.var ptr) [a]) (.var "i")) v
    let sets := arrSet (fun s => Rt.uncheckedName ("lean_" ++ stem ++ s)) elem [write, .ret a] true
    let grow := C.Stmt.retCall false (cfn store) [.call (.var room.name) [a, decE 1, decE 0], v]
    let pair := arrPush stem elem ptr grow
    (sets ++ [pair.1], pair.2)
  let bytes := flat "byte_array_" .u8 "lean_sarray_cptr" "hpl_rt_ba_store" .baRoom
  let floats := flat "float_array_" .f64 "lean_float_array_cptr" "hpl_rt_fa_store" .faRoom
  let (mixed, swaps) := arrOps false true
  let (scalar, _) := arrOps true true
  mixed ++ scalar ++ swaps ++ [push.1] ++ bytes.1 ++ floats.1 ++ [push.2, bytes.2, floats.2]

private def arrayOps : List C.Top :=
  let o := C.Expr.var "o"
  let n := C.Expr.var "n"
  let ops (scalar : Bool) :=
    let (mutations, swaps) := arrOps scalar false
    mutations ++ swaps
  [arrCopy false, arrCopy true] ++ ops true ++ ops false ++ [
    staticFn .obj "hpl_ffi_pair" [(.obj, "a"), (.obj, "b")] [
      .decl .obj "o" (.call (.var "lean_alloc_ctor") [decE 0, decE 2, decE 0]),
      cst "lean_ctor_set" [o, decE 0, .var "a"], cst "lean_ctor_set" [o, decE 1, .var "b"], .ret o],
    staticFn .void "hpl_reset_dec" [(.obj, "o")] [cst "hpl_dec_ref" [o]] .plain [.noinline, .cold] (compact := true),
    resetCopy,
    staticFn .obj "hpl_array_get_size" [(.named "b_lean_obj_arg", "a")] [
      .decl .size "n" (pcall .arraySize [.var "a"]),
      .unreachableIf (.bin .gt n (.var "LEAN_MAX_SMALL_NAT")), .ret (.rd .box [n])]]

private def conversionCache : List C.Top :=
  let key := C.Ty.ptr (.const .void)
  let entry := C.Ty.named "hpl_cv_e"
  let inline := 64
  let args := [(key, "k"), (C.Ty.u64, "t")]
  let field := C.Expr.member (.var "hpl_cv")
  let tab := field "tab"
  let depth := field "depth"
  let cap := field "cap"
  let n := field "n"
  let gen := field "gen"
  let first := field "first"
  let k := C.Expr.var "k"
  let t := C.Expr.var "t"
  let i := C.Expr.var "i"
  let nt := C.Expr.var "nt"
  let ot := C.Expr.var "ot"
  let oc := C.Expr.var "oc"
  let nc := C.Expr.var "nc"
  let cell := C.Expr.index tab i
  let prev := C.Expr.index ot (.var "j")
  let live (c : C.Expr) := C.Expr.bin .eq (.member c "g") gen
  let mask (size : C.Expr) := C.Expr.paren (.bin .sub size (decE 1))
  let hash := C.Expr.bin .mul (.paren (.bin .shr (.cast .size k) (decE 4))) (.lit (.u64 0x9E3779B97F4A7C15))
  let start (a b size : C.Expr) := C.Stmt.decl .size "i" (.call (.var "hpl_cv_h") [a, b, size])
  let step (size : C.Expr) := C.Stmt.assign "i" (.bin .band (.paren (.bin .add i (decE 1))) (mask size))
  let seek (table size a b : C.Expr) : List C.Stmt :=
    [start a b size, .forLoop [] (live (.index table i)) [] (step size)]
  let place := seek nt nc (.member prev "k") (.member prev "t") ++ [C.Stmt.set (.index nt i) prev]
  let open_ := C.Stmt.block [.set tab first, .set cap (decE inline), .set gen (.bin .add gen (decE 1))]
  let grow := C.Stmt.block [
    .decl .size "oc" cap, .decl .size "nc" (.bin .mul (decE 2) oc), .decl (.ptr entry) "ot" tab,
    .decl (.ptr entry) "nt" (.cast (.ptr entry) (.call (.var "calloc") [nc, .sizeof entry.spell])),
    .when (.not nt) (cst "lean_internal_panic_out_of_memory" []), .set tab nt, .set cap nc,
    eachIndex .size "j" oc (.when (live prev) (.block place)), .when (.bin .ne ot first) (cst "free" [ot])]
  let count := C.Expr.bin .add n (decE 1)
  let full := C.Expr.bin .gt (.bin .mul (decE 2) (.paren count)) cap
  let found := C.Expr.bin .land (.bin .eq (.member cell "k") k) (.bin .eq (.member cell "t") t)
  [.typedef (.agg [key, .u64, .obj, .u64] ["k", "t", "v", "g"]) entry.spell,
   .item (.global { scope := .static, attrs := [.tls] }
     (.agg [.ptr entry, .size, .size, .int, .u64, .arrN entry (.num inline)] ["tab", "cap", "n", "depth", "gen", "first"]) "hpl_cv" none),
   staticFn .void "hpl_cv_enter" [] [.set depth (.bin .add depth (decE 1))] (compact := true),
   staticFn .void "hpl_cv_leave" [] [
     .set depth (.bin .sub depth (decE 1)), .when (.bin .land (.bin .eq depth (decE 0)) n) (.block [
       .set n (decE 0), .set gen (.bin .add gen (decE 1)),
       .when (.bin .ne tab first) (.block [cst "free" [tab], .set tab first, .set cap (decE inline)])])] (compact := true),
   staticFn .size "hpl_cv_h" (args ++ [(.size, "cap")]) [
     .ret (.bin .band (.paren (.bin .add hash t)) (mask (.var "cap")))] (compact := true),
   staticFn .obj "hpl_cv_get" args [
     .when (.not n) (.ret (decE 0)),
     .forLoop [start k t cap] (live cell) [step cap] (.when found (.ret (.member cell "v"))),
     .ret (decE 0)],
   staticFn .void "hpl_cv_put" (args ++ [(.obj, "v")]) ([.when (.not depth) .retVoid, .when full (.ite (.not cap) open_ grow)] ++ seek tab cap k t ++ [
     .set (.member cell "k") k, .set (.member cell "t") t, .set (.member cell "v") (.var "v"), .set (.member cell "g") gen, .set n count]) .plain]

private def imageCache : List C.Top :=
  let entry := C.Ty.named "hpl_cv_pair"
  let param := (C.Ty.ptr (.named "hpl_cv_map"), "m")
  let field := C.Expr.arrow (.var "m")
  let tab := field "tab"
  let cap := field "cap"
  let n := field "n"
  let k := C.Expr.var "k"
  let i := C.Expr.var "i"
  let old := C.Expr.var "old"
  let cell := C.Expr.index tab i
  let key := C.Expr.member cell "k"
  let prev := C.Expr.index old (.var "j")
  let start (e : C.Expr) := C.Stmt.decl .size "i" (.call (.var "hpl_cv_h") [e, decE 0, cap])
  let step := C.Stmt.assign "i" (.bin .band (.paren (.bin .add i (decE 1))) (.paren (.bin .sub cap (decE 1))))
  let rehash := C.Stmt.block [start (.member prev "k"), .forLoop [] key [] step, .set cell prev]
  let size := C.Expr.var "size"
  let grow := C.Stmt.block [
    .decl .size "size" cap, .decl (.ptr entry) "old" tab,
    .set cap (.cond size (.bin .mul size (decE 2)) (decE 16)),
    .set tab (.cast (.ptr entry) (.call (.var "calloc") [cap, .sizeof entry.spell])),
    .when (.not tab) (cst "lean_internal_panic_out_of_memory" []),
    eachIndex .size "j" size (.when (.member prev "k") rehash), cst "free" [old]]
  [.typedef (.agg [.obj, .obj] ["k", "v"]) entry.spell,
   .typedef (.agg [.ptr entry, .size, .size] ["tab", "cap", "n"]) "hpl_cv_map",
   staticFn (.ptr .obj) "hpl_cv_find" [param, (.obj, "k")] [
     .when (.bin .ge (.bin .mul n (decE 2)) cap) grow,
     start k, .forLoop [] key [step] (.when (.bin .eq key k) (.ret (.addr (.member cell "v")))),
     .call none (.fx .inc) [k], .set key k, .set n (.bin .add n (decE 1)), .ret (.addr (.member cell "v"))],
   staticFn .void "hpl_cv_drop" [param] [
     eachIndex .size "i" cap (.when key (.block [.call none (.fx .dec) [key], .call none (.fx .dec) [.member cell "v"]])),
     cst "free" [tab]]]

private def stackLimits : List C.Top :=
  let ptr := C.Ty.named "uintptr_t"
  let attr := C.Ty.named "pthread_attr_t"
  let lo := C.Expr.var "lo"
  let hi := C.Expr.var "hi"
  let l := C.Expr.var "l"
  let arg := C.Expr.addr (.var "a")
  let base := C.Expr.cast ptr (.var "p")
  let n := C.Expr.var "n"
  let t := C.Expr.var "t"
  let self := C.Expr.call (.var "pthread_self") []
  let failed := C.Stmt.ret (.neg (decE 1))
  let query (ss : List C.Stmt) (locals : List (C.Ty × String) := []) :=
    staticFn .int "hpl_stack_query" [(.ptr ptr, "lo"), (.ptr ptr, "hi")] ss (compact := true) (locals := locals)
  let bounds (a b : C.Expr) : List C.Stmt := [.set (.deref lo) a, .set (.deref hi) b, .ret (decE 0)]
  let linux := query ([
    .when (.bin .ne (.call (.var "pthread_getattr_np") [self, arg]) (decE 0)) failed,
    .decl .int "r" (.call (.var "pthread_attr_getstack") [arg, .addr (.var "p"), .addr n]),
    cst "pthread_attr_destroy" [arg], .when (.bin .ne (.var "r") (decE 0)) failed] ++ bounds base (.bin .add base n))
    [(attr, "a"), (.ptr .void, "p"), (.size, "n")]
  let apple := query ([
    .decl ptr "t" (.cast ptr (.call (.var "pthread_get_stackaddr_np") [self])),
    .decl .size "n" (.call (.var "pthread_get_stacksize_np") [self])] ++ bounds (.bin .sub t n) t)
  let valid := C.Expr.bin .eq (.call (.var "hpl_stack_query") [.addr lo, .addr hi]) (decE 0)
  let mid := C.Expr.bin .add lo (.bin .div (.paren (.bin .sub hi lo)) (decE 2))
  [.ifs [(.and (.link .rtStart) (.link .platThreads), [query [.retCall false (cfn "hpl_plat_stack_bounds") [lo, hi]]]),
         (.and (.not (.link .rtStart)) (.defined .linux), [.include "pthread.h",
           .item (.proto { scope := .extern } .int "pthread_getattr_np" [(.named "pthread_t", ""), (.ptr attr, "")]), linux]),
         (.and (.not (.link .rtStart)) (.defined .apple), [.include "pthread.h", apple])]
        [query [.expr (.cast .void lo), .expr (.cast .void hi), failed]],
   .item (.global { scope := .static, attrs := [.tls] } ptr "hpl_stack_lim" none),
   staticFn ptr "hpl_stack_lim_init" [] [
     .decl ptr "l" (.var "UINTPTR_MAX"), .when (.bin .land valid (.bin .gt hi lo)) (.assign "l" mid),
     .assign "hpl_stack_lim" l, .ret l] .hint [.noinline, .cold] (compact := true) (locals := [(ptr, "lo"), (ptr, "hi")]),
   staticFn .u8 "hpl_stack_low" [] [
     .decl ptr "l" (.var "hpl_stack_lim"),
     .when (pcall .expect [.bin .eq l (decE 0), decE 0]) (.call (some "l") (cfn "hpl_stack_lim_init") []),
     .ret (.bin .lt (.cast ptr (.call (.var "__builtin_frame_address") [decE 0])) l)] (compact := true)]

private def builderTy := cTyC lbTy

private def builderField := C.Expr.member (.var "b")

private def builderOps : List C.Top :=
  let nil := C.Expr.rd .box [decE 0]
  let c := C.Expr.var "c"
  let hd := builderField "f0"
  let tail := builderField "f1"
  [.typedef (.agg [.obj, .size] ["f0", "f1"]) builderTy.spell,
   staticFn builderTy LbOp.new.sym?.get! [] [
     .decl builderTy "b" (.braces [nil, decE 0]), .ret (.var "b")] (compact := true),
   staticFn builderTy LbOp.snoc.sym?.get! [(builderTy, "b"), (.obj, "e")] [
     .decl .obj "c" (.call (.var "lean_alloc_ctor") [decE 1, decE 2, decE 0]),
     cst "lean_ctor_set" [c, decE 0, .var "e"], cst "lean_ctor_set" [c, decE 1, nil],
     .ite tail (cst "lean_ctor_set" [.cast .obj tail, decE 1, c]) (.set hd c),
     .set tail (.cast .size c), .ret (.var "b")] (compact := true),
   staticFn .obj LbOp.done.sym?.get! [(builderTy, "b")] [.ret hd] (compact := true)]

private def ctorSlot : C.Expr := .bin .add (pcall .ctorObjCptr [.var "c"]) (.var "i")

private def builderLinks : List C.Top :=
  let hd := builderField "f0"
  let tail := builderField "f1"
  let c := C.Expr.var "c"
  let v := C.Expr.var "v"
  let slot (p : C.Expr) := C.Expr.deref (.cast (.ptr .obj) p)
  let links (frame : Bool) :=
    let store := C.Stmt.set (slot tail) c
    let empty := if frame then [] else [C.Stmt.when (.not tail) (.ret v)]
    [staticFn builderTy (if frame then "hpl_lbf_link" else LbOp.link.sym?.get!) [(builderTy, "b"), (.obj, "c"), (.size, "i")] [
       if frame then store else .ite tail store (.set hd c),
       .set tail (.cast .size (.paren ctorSlot)), .ret (.var "b")] (compact := true),
     staticFn .obj (if frame then "hpl_lbf_fin" else LbOp.fin.sym?.get!) [(builderTy, "b"), (.obj, "v")]
       (empty ++ [.set (slot tail) v, .ret (if frame then slot hd else hd)]) (compact := true)]
  let atHead := C.Expr.bin .eq tail (.cast .size (.var "hd"))
  links false ++ links true ++ [
    staticFn builderTy PureFn.lbfOut.spell [(builderTy, "b"), (.ptr .obj, "hd")] [
      .decl builderTy "r" (.braces [slot hd, .cond atHead (decE 0) tail]), .ret (.var "r")] (compact := true)]

private def lateOps : List C.Top :=
  let cls := C.Expr.addr (.var "hpl_late_class")
  let spare := C.Expr.var "hpl_late_spare"
  let null := C.Expr.var "NULL"
  let u := C.Expr.var "u"
  let h := C.Expr.var "h"
  let v := C.Expr.var "v"
  let p := C.Expr.var "p"
  let ignore := C.Stmt.expr (.cast .void p)
  let ext := C.Expr.bin .land (.not (.rd .isScalar [u])) (.bin .eq (.rd .ptrTag [u]) (.var "LeanExternal"))
  let data (x : C.Expr) := C.Expr.arrow (.call (.var "lean_to_external") [x]) "m_data"
  let rc := C.Expr.call (.var "lean_internal_get_rc") [h]
  let linked := C.Expr.bin .land (.bin .eq rc (decE 2)) (pcall .likely [.bin .ne p null])
  let unused := pcall .likely [.bin .eq rc (decE 1)]
  let err := cst "lean_internal_panic" [.str "hpl: the late hole is held twice or was not noted (Hpl.Late)"]
  [staticFn .void "hpl_late_fin" [(.ptr .void, "p")] [ignore] .plain (compact := true),
   staticFn .void "hpl_late_each" [(.ptr .void, "p"), (.named "b_lean_obj_arg", "f")]
     [ignore, .expr (.cast .void (.var "f"))] .plain (compact := true),
   .item (.global { scope := .plain, attrs := [.weak] } (.named "lean_external_class") "hpl_late_class"
     (some (.braces [.var "hpl_late_fin", .var "hpl_late_each"]))),
   staticFn .int "hpl_is_late" [(.obj, "u")] [
     .ret (.bin .land ext (.bin .eq (.call (.var "lean_get_external_class") [u]) cls))] (compact := true),
   .item (.global { scope := .plain, attrs := [.weak, .tls] } .obj "hpl_late_spare" none),
   staticFn .obj LateOp.hole.sym [] [
     .decl .obj "h" spare, .when (pcall .likely [.bin .ne h null]) (.block [.set spare null, .ret h]),
     .retCall false (cfn "lean_alloc_external") [cls, null]],
   staticFn .obj LateOp.note.sym [(.obj, "c"), (.size, "i")] [
     .decl (.ptr .obj) "p" ctorSlot,
     .when (.call (.var "LEAN_UNLIKELY") [.call (.var "hpl_is_late") [.deref p]]) (.set (data (.deref p)) p),
     .ret (.var "c")],
   staticFn .obj LateOp.fill.sym [(.obj, "m"), (.obj, "h"), (.obj, "v")] [
     .decl (.ptr .obj) "p" (.cast (.ptr .obj) (.call (.var "lean_get_external_data") [h])),
     .ite linked (.block [.set (.deref p) v, cst "lean_internal_sub_rc" [h, decE 1]])
       (.ite unused (cst "hpl_dec" [v]) err),
     .set (data h) null, .ite (.bin .eq spare null) (.set spare h) (cst "hpl_dec_ref" [h]), .ret (.var "m")]]

private def floatOps : List C.Top :=
  let c := C.Expr.var "c"
  let bits (f : PureFn) (word fp : C.Ty) :=
    staticFn fp f.spell [(word, "b")] [
      .set (.member c "u") (.var "b"), .ret (.member c "d")]
      (compact := true) (locals := [(.uni [word, fp] ["u", "d"], "c")])
  let n := C.Expr.var "n"
  let a := C.Expr.var "a"
  let d := C.Expr.var "d"
  let v := C.Expr.var "v"
  let b := C.Expr.var "b"
  let bytes := C.Expr.sizeof C.Ty.f64.spell
  [bits .f64OfBits .u64 .f64, bits .f32OfBits .u32 .f32,
   staticFn .obj "hpl_fa_fill" [(.named "b_lean_obj_arg", "c"), (.f64, "v")] [
     .when (.not (.rd .isScalar [c])) (cst "lean_internal_panic_out_of_memory" []),
     .decl .size "n" (.rd .unbox [c]), .decl .obj "a" (.call (.var "lean_alloc_sarray") [bytes, n, n]),
     .decl (.ptr .f64) "d" (.cast (.ptr .f64) (.call (.var "lean_sarray_cptr") [a])),
     cst "memcpy" [.addr b, .addr v, decE 8],
     .ite (.bin .eq b (decE 0)) (cst "memset" [d, decE 0, .bin .mul n bytes])
       (eachIndex .size "k" n (.set (.index d (.var "k")) v)),
     .ret a] (compact := true) (locals := [(.u64, "b")])]

private def reuseBoxes : List C.Top :=
  let o := C.Expr.var "o"
  let v := C.Expr.var "v"
  [Ty.u64, .f64, .usize].map fun t =>
    let name := scalarSuffix t
    staticFn .obj ("hpl_box_reuse_" ++ name) [(.obj, "o"), (cTyC t, "v")] [
      .when (pcall .likely [pcall .isExclusive [o]]) (.block [cst ("lean_ctor_set_" ++ name) [o, decE 0, v], .ret o]),
      cst "hpl_dec_ref" [o], .retCall false (cfn (boxOp t)) [v]] (compact := true)

private def stringAlloc : List C.Top :=
  let arg := C.Ty.named "b_lean_obj_arg"
  let n := C.Expr.var "n"
  let r := C.Expr.var "r"
  let data := C.Expr.arrow (.call (.var "lean_to_string") [r]) "m_data"
  [staticFn .size "hpl_rt_nat_size_big" [(arg, "n")] [
     .decl .obj "m" (.call (.var "lean_uint64_to_nat") [.cast .u64 (.var "SIZE_MAX")]),
     .decl .int "ok" (.call (.var "lean_nat_big_le") [n, .var "m"]), cst "hpl_dec" [.var "m"],
     .when (.not (.var "ok")) (cst "lean_internal_panic_out_of_memory" []),
     .retCall false (cfn "lean_usize_of_big_nat") [n]] .plain [.noinline, .cold],
   staticFn .size "hpl_rt_nat_size" [(arg, "n")] [
     .ret (.cond (pcall .likely [.rd .isScalar [n]]) (.rd .unbox [n]) (.call (.var "hpl_rt_nat_size_big") [n]))] (compact := true),
   staticFn .obj "hpl_rt_str_alloc" [(.size, "n")] [
     .decl .obj "r" (.call (.var "lean_alloc_string") [decE 1, .bin .add n (decE 1), decE 0]),
     .set (.index data (decE 0)) (decE 0), .ret r] (compact := true)]

private def stringBytes := C.Expr.arrow (.var "o") "m_data"

private def stringWrite (name : String) (ps : List (C.Ty × String)) (required size len : C.Expr)
    (write : List C.Stmt) (locals : List (C.Ty × String) := []) : C.Top :=
  let s := C.Expr.var "s"
  let bytes := C.Expr.arrow (.var "o") "m_size"
  let chars := C.Expr.arrow (.var "o") "m_length"
  staticFn .obj ("hpl_rt_str_" ++ name) ((.obj, "s") :: ps) ([
    .expr (C.FnMacro.strCheck.call [s, required]),
    .decl (.ptr (.named "lean_string_object")) "o" (.call (.var "lean_to_string") [s]),
    .decl .size "sz" bytes] ++ write ++ [.set bytes size, .set chars (.bin .add chars len), .ret s]) (locals := locals)

private def stringPush : List C.Top :=
  let sz := C.Expr.var "sz"
  [stringWrite "push_byte" [(.u8, "b")] (decE 1) (.bin .add sz (decE 1)) (decE 1) [
     .set (.index stringBytes (.bin .sub sz (decE 1))) (.cast .char (.var "b")),
     .set (.index stringBytes sz) (decE 0)]]

private def stringCopy : C.Top :=
  let sz := C.Expr.var "sz"
  let b := C.Expr.var "b"
  let e := C.Expr.var "e"
  let bytes := C.Expr.bin .sub e b
  let inc (x : C.Expr) := C.Expr.bin .sub (.bin .add x e) b
  let dst := C.Expr.bin .sub (.bin .add stringBytes sz) (decE 1)
  let src := C.Expr.bin .add (.call (.var "lean_string_cstr") [.var "t"]) b
  stringWrite "copy" ((.named "b_lean_obj_arg", "t") :: sizeParams ["b", "e", "len"]) bytes (inc sz) (.var "len") [
    cst "memcpy" [dst, src, bytes], .set (.index stringBytes (inc (.bin .sub sz (decE 1)))) (decE 0)]

private def byteSource := C.Ty.ptr (.const (.named "unsigned char"))

private def utf8Start (e : C.Expr) := C.Expr.bin .ne (.paren (.bin .band e (decE 0xC0))) (decE 0x80)

private def appendRange : C.Top :=
  let arg := C.Ty.named "b_lean_obj_arg"
  let a := C.Expr.var "a"
  let s := C.Expr.var "s"
  let b0 := C.Expr.var "b0"
  let e0 := C.Expr.var "e0"
  let b := C.Expr.var "b"
  let e := C.Expr.var "e"
  let ss := C.Expr.var "ss"
  let sc := C.Expr.var "sc"
  let sa := C.Expr.var "sa"
  let n := C.Expr.var "n"
  let d := C.Expr.var "d"
  let r := C.Expr.var "r"
  let t := C.Expr.var "t"
  let cstr (x : C.Expr) := C.Expr.call (.var "lean_string_cstr") [x]
  let view (x : C.Expr) := C.Expr.call (.var "lean_to_string") [x]
  let bytes (x : C.Expr) := C.Expr.call (.var "lean_string_size") [x]
  let size := C.Expr.bin .add sa n
  let first := C.Expr.bin .add sc b
  let count := C.Expr.call (.var Rt.Row.utf8Count.name) [.cast .size (.paren first), n]
  let copy := [cst "memcpy" [.bin .sub (.bin .add d sa) (decE 1), first, n],
    C.Stmt.set (.index d (.bin .sub size (decE 1))) (decE 0)]
  let length := C.Expr.arrow (view a) "m_length"
  let fits := C.Expr.bin .land (pcall .isExclusive [a]) (.bin .le size (.call (.var "lean_string_capacity") [a]))
  let reuse := C.Stmt.block ([.decl (.ptr .char) "d" (.cast (.ptr .char) (cstr a))] ++ copy ++ [
    .set (.arrow (view a) "m_size") size, .decl .size "chars" count,
    .set length (.bin .add length (.var "chars")), .ret a])
  let alloc := C.Expr.call (.var "lean_alloc_string") [
    size, .bin .mul (decE 2) (.paren size), .bin .add (.call (.var "lean_string_len") [a]) count]
  let grow := C.Stmt.block ([
    .decl .obj "r" alloc, .decl (.ptr .char) "d" (.arrow (view r) "m_data"),
    .when (.bin .gt sa (decE 1)) (cst "memcpy" [d, cstr a, .bin .sub sa (decE 1)])] ++ copy ++ [cst "hpl_dec_ref" [a], .ret r])
  let start (i : C.Expr) := utf8Start (.index sc i)
  let valid := C.Expr.bin .land (.bin .land (.bin .le e ss) (start b)) (.paren (.bin .lor (.bin .eq e ss) (start e)))
  let scalar := C.Expr.bin .land (.rd .isScalar [b0]) (.rd .isScalar [e0])
  staticFn .obj "hpl_str_append_range" [(.obj, "a"), (arg, "s"), (arg, "b0"), (arg, "e0")] [
    .when (pcall .likely [scalar]) (.block [
      .decl .size "b" (.rd .unbox [b0]), .decl .size "e" (.rd .unbox [e0]),
      .decl .size "ss" (.bin .sub (bytes s) (decE 1)), .decl byteSource "sc" (.cast byteSource (cstr s)),
      .when (.bin .ge b e) (.ret a), .when (pcall .likely [valid]) (.block [
        .decl .size "n" (.bin .sub e b), .decl .size "sa" (bytes a),
        .when (pcall .likely [fits]) reuse, .when (.not (.call (.var "lean_string_is_marked_linear") [a])) grow])]),
    .decl .obj "t" (.call (.var "lean_string_utf8_extract") [s, b0, e0]),
    .decl .obj "r" (.call (.var "lean_string_append") [a, t]), cst "hpl_dec" [t], .ret r]

private def intTag (x : C.Expr) := C.Expr.bin .band (.cast .size x) (decE 1)

private def intValue (x : C.Expr) := C.Expr.bin .shr (.cast .i64 x) (decE 1)

private def intPack (x : C.Expr) : C.Expr :=
  .cast .obj (.paren (.bin .bor (.paren (.bin .shl (.cast .size x) (decE 1))) (decE 1)))

private def intBoxOps : List C.Top :=
  let w := C.Expr.var "w"
  let o := C.Expr.var "o"
  let r := C.Expr.var "r"
  let box := C.Expr.call (.var "lean_int64_to_int") [intValue w]
  let unbox (x : C.Expr) := intPack (.cast .i64 (.call (.var "lean_scalar_to_int") [x]))
  let convert (name x : String) (cond result : C.Expr) (borrow : Bool) :=
    let ref := C.Expr.var x
    let keep := if borrow then [cst "lean_inc" [ref]] else []
    staticFn .obj name [(.obj, x)] ([.when cond (.ret result)] ++ keep ++ [.ret ref]) (compact := true)
  [convert "hpl_i_box" "w" (intTag w) box true, convert "hpl_i_boxm" "w" (intTag w) box false,
   convert "hpl_i_unboxm" "o" (.rd .isScalar [o]) (unbox o) false,
   convert "hpl_i_unbox" "o" (.rd .isScalar [o]) (unbox o) true,
   staticFn .obj "hpl_i_of_lean" [(.obj, "r")] [.ret (.cond (.rd .isScalar [r]) (unbox r) r)] (compact := true),
   staticFn .obj "hpl_i_tl" [(.obj, "w")] [.ret (.cond (.paren (intTag w)) box w)] (compact := true),
   staticFn .void "hpl_i_tf" [(.obj, "w"), (.obj, "l")] [.when (intTag w) (cst "hpl_dec" [.var "l"])] (compact := true)]

private def intArgs : List (C.Ty × String) := [(.obj, "a"), (.obj, "b")]

private def intPair := C.FnMacro.intBoth.call [.var "a", .var "b"]

private def intFallback (op : IntOp) : List C.Stmt :=
  let rr := C.Expr.var "rr"
  [.expr (C.FnMacro.intSlow.call [.var op.sym?.get!, .var "a", .var "b"]),
   .ret (if op.word.2.2 then .call (.var "hpl_i_of_lean") [rr] else rr)]

private def intFastSlow (op : IntOp) (test value : C.Expr) (slow : List C.Stmt := [])
    (locals : List (C.Ty × String) := []) : List C.Top :=
  let ret := if op.word.2.2 then C.Ty.obj else .u8
  let name := op.word.1
  let cold := name ++ "_slow"
  [staticFn ret cold intArgs (slow ++ intFallback op) .hint [.noinline, .cold] (compact := true),
   staticFn ret name intArgs [.when test (.ret value), .retCall false (cfn cold) [.var "a", .var "b"]]
     (compact := true) (locals := locals)]

private def intArithmetic : List C.Top :=
  let a := C.Expr.var "a"
  let b := C.Expr.var "b"
  let r := C.Expr.var "r"
  let ok (op : String) (x y : C.Expr) := pcall .likely [.not (.call (.var ("__builtin_" ++ op ++ "_overflow")) [x, y, .addr r])]
  let fast (name : String) (x : C.Expr) := C.Expr.bin .land intPair (ok name x (.bin .sub (.cast .i64 b) (decE 1)))
  let tmp := [(C.Ty.i64, "r")]
  let addSub (op : IntOp) (name : String) (bin : C.BinOp) :=
    let v := C.Expr.bin bin (.paren (intValue a)) (.paren (intValue b))
    intFastSlow op (fast name (.cast .i64 a)) (.cast .obj r)
      [.when intPair (.retCall false (cfn "lean_big_int64_to_int") [v])] tmp
  let mul := intFastSlow .mul (fast "mul" (intValue a)) (.cast .obj (.paren (.bin .add r (decE 1)))) [] tmp
  let neg := staticFn .obj IntOp.neg.word.1 [(.obj, "a")] [
    .when (pcall .likely [intTag a]) (.block [
      .when (ok "sub" (.cast .i64 (decE 2)) (.cast .i64 a)) (.ret (.cast .obj r)),
      .retCall false (cfn "lean_big_int64_to_int") [.bin .shl (.cast .i64 (decE 1)) (decE 62)]]),
    .retCall false (cfn "hpl_i_of_lean") [.call (.var IntOp.neg.sym?.get!) [a]]] (compact := true) (locals := tmp)
  addSub .add "add" .add ++ addSub .sub "sub" .sub ++ mul ++ [neg]

private def intCompare : List C.Top :=
  let a := C.Expr.var "a"
  let b := C.Expr.var "b"
  let cmp (op : IntOp) (bin : C.BinOp) := intFastSlow op intPair (.bin bin (.cast .i64 a) (.cast .i64 b))
  intFastSlow .decEq intPair (.bin .eq a b) ++ cmp .decLt .lt ++ cmp .decLe .le ++ [
    staticFn .u8 IntOp.decNonneg.word.1 [(.obj, "a")] [
      .ret (.cond (.paren (intTag a)) (.bin .ge (.cast .i64 a) (decE 0)) (.call (.var IntOp.decNonneg.sym?.get!) [a]))]
      (compact := true)]

private def intFromNat : List C.Top :=
  let n := C.Expr.var "n"
  let u := C.Expr.var "u"
  let small := pcall .likely [.bin .lt u (.paren (.bin .shl (.cast .size (decE 1)) (decE 62)))]
  let convert (op : IntOp) (result : C.Expr) (big : String) (arg other : C.Expr) :=
    staticFn .obj op.word.1 [(.obj, "n")] [
      .when (.rd .isScalar [n]) (.block [
        .decl .size "u" (.rd .unbox [n]), .when small (.ret result), .retCall false (cfn big) [arg]]),
      .ret other] (compact := true)
  [convert .ofNat n "lean_big_size_t_to_int" u n,
   convert .negSucc (.cast .obj (.paren (.neg (.cast .size n)))) "lean_big_int64_to_int"
     (.bin .sub (.neg (.cast .i64 u)) (decE 1)) (.call (.var "hpl_i_of_lean") [.call (.var IntOp.negSucc.sym?.get!) [n]])]

private def fastNats : List C.Top :=
  let a := C.Expr.var "a"
  let b := C.Expr.var "b"
  let x := C.Expr.var "x"
  let y := C.Expr.var "y"
  let e := C.Expr.var "e"
  let r := C.Expr.var "r"
  let mul (v : C.Expr) := C.Expr.call (.var "__builtin_mul_overflow") [v, x, .addr v]
  let power := C.Stmt.loop false [
    .when (.bin .land (.paren (.bin .band e (decE 1))) (mul r)) (.goto "slow"),
    .assign "e" (.bin .shr e (decE 1)), .when (.not e) .brk, .when (mul x) (.goto "slow")]
  let gcd := C.Stmt.forLoop [] y [] (.block [
    .decl .size "t" (.bin .mod x y), .assign "x" y, .assign "y" (.var "t")])
  let log := C.Expr.cond (.bin .eq x (decE 0)) (decE 0)
    (.bin .sub (decE 63) (.cast .size (.call (.var "__builtin_clzll") [x])))
  let val := C.Stmt.decl .size "x" (.rd .unbox [a])
  let binary (name : String) (body : List C.Stmt) (tail : List C.Stmt) :=
    let both := pcall .likely [.bin .land (.rd .isScalar [a]) (.rd .isScalar [b])]
    staticFn .obj (callName name) intArgs ([.when both (.block (val :: body))] ++ tail ++ [.retCall false (cfn name) [a, b]])
      .plain [.noinline] (compact := true)
  [staticFn .obj (callName "lean_nat_log2") [(.obj, "a")] [
     .when (pcall .likely [.rd .isScalar [a]]) (.block [val, .ret (.rd .box [log])]),
     .retCall false (cfn "lean_nat_log2") [a]] (compact := true),
   binary "lean_nat_pow" [.decl .size "e" (.rd .unbox [b]), .decl .size "r" (decE 1), power,
     .when (.bin .le r (.var "LEAN_MAX_SMALL_NAT")) (.ret (.rd .box [r]))] [.label "slow"],
   binary "lean_nat_gcd" [.decl .size "y" (.rd .unbox [b]), gcd, .ret (.rd .box [x])] []]

private def intConversions : List C.Top :=
  let a := C.Expr.var "a"
  let v := C.Expr.var "v"
  let q := C.Expr.var "q"
  let bound (n : Nat) := C.Expr.paren (.bin .shl (.cast .u64 (decE 1)) (decE n))
  let fits := C.Expr.bin .lt (.bin .add (.cast .u64 q) (bound 62)) (bound 63)
  [staticFn .obj IntOp.natAbs.word.1 [(.obj, "a")] [
     .when (intTag a) (.block [.decl .i64 "v" (intValue a),
       .ret (.rd .box [.cast .size (.paren (.cond (.bin .lt v (decE 0)) (.neg v) v))])]),
     .retCall false (cfn IntOp.natAbs.sym?.get!) [a]] (compact := true),
   staticFn .obj "hpl_i_of_i64" [(.i64, "q")] [
     .when (pcall .likely [fits]) (.ret (intPack q)), .retCall false (cfn "lean_big_int64_to_int") [q]] (compact := true)]

private def intDivisions : List C.Top :=
  let a := C.Expr.var "a"
  let b := C.Expr.var "b"
  let d := C.Expr.var "d"
  let n := C.Expr.var "n"
  let q := C.Expr.var "q"
  let r := C.Expr.var "r"
  let div (op : IntOp) :=
    let rem := op == .tmod || op == .emod
    let euclid := op == .ediv || op == .emod
    let num := if euclid then [C.Stmt.decl .i64 "n" (intValue a)] else []
    let check := C.Stmt.when (.bin .eq d (decE 0)) (.ret (if rem then a else .cast .obj (decE 1)))
    let quot := if rem then [] else [C.Stmt.decl .i64 "q" (.bin .div n d)]
    let result := if rem then r else q
    let adjust := if rem then C.Expr.cond (.bin .gt d (decE 0)) (.bin .add r d) (.bin .sub r d)
      else .cond (.bin .gt d (decE 0)) (.bin .sub q (decE 1)) (.bin .add q (decE 1))
    let fix := if euclid then quot ++ [
      .decl .i64 "r" (.bin .mod n d), .when (.bin .lt r (decE 0)) (.set result adjust)] else []
    let answer := if euclid then result else .bin (if rem then .mod else .div) (.paren (intValue a)) d
    let fast := C.Stmt.block (num ++ [.decl .i64 "d" (intValue b), check] ++ fix ++ [.retCall false (cfn "hpl_i_of_i64") [answer]])
    staticFn .obj op.word.1 intArgs (.when intPair fast :: intFallback op) (compact := true)
  [IntOp.tdiv, .divExact, .tmod, .ediv, .emod].map div

private def intWidths : List C.Top :=
  let a := C.Expr.var "a"
  let widths := [(Hpl.Num.i8, C.Ty.u8), (.i16, .u16), (.i32, .u32), (.i64, .u64)]
  let fromInt (t : Hpl.Num) (ty : C.Ty) :=
    let op := IntOp.ofInt t
    staticFn ty op.word.1 [(.obj, "a")] [
      .when (pcall .likely [intTag a]) (.ret (.cast ty (.paren (intValue a)))),
      .retCall false (cfn op.sym?.get!) [a]] (compact := true)
  let toInt (t : Hpl.Num) (ty : C.Ty) :=
    let f := if t == .i64 then "hpl_i_of_i64" else "hpl_i_of_small"
    staticFn .obj (IntOp.toInt t).word.1 [(ty, "a")] [
      .retCall false (cfn f) [.cast (.named (t.sym ++ "_t")) a]] (compact := true)
  (widths.map fun (t, ty) => fromInt t ty) ++ [fromInt .isize .size,
    staticFn .obj "hpl_i_of_small" [(.i64, "v")] [.ret (intPack (.var "v"))] (compact := true)] ++
    widths.map fun (t, ty) => toInt t ty

private def taggedInts : List C.Top :=
  intBoxOps ++ [intBoth, intSlow] ++ intArithmetic ++ intCompare ++ intFromNat ++ fastNats ++
    intConversions ++ intDivisions ++ intWidths

private def natFastFallback : List C.Top := natFastFns.map fun (l, h) => .valueMacro h (.var l)

def preludeHead : List C.Top := [.legacy "\n/* ---- code generated by hpl ---- */\n", .include "lean/lean.h"]

def u128Wide : String := "typedef unsigned __int128 hpl_u128;\n"

def u128Pair : String := "typedef struct { uint64_t lo, hi; } hpl_u128;\n"

def u128Cond : C.Pp := .and (.defined .int128) (.not (.defined (.knob .noInt128)))

def u128Types : C.Top := .ifs [(u128Cond, [.legacy u128Wide])] [.legacy u128Pair]

def preludeTops : List C.Top := [.include "string.h", .include "stdlib.h", .include "unistd.h",
  C.Top.guarded .prelude ([.typedef (.agg [.named "lean_object", .ptr .void, .ptr .void] ["h", "flat", "lean"]) "hpl_cdesc",
  .include "pthread.h", allocLean, .ifs [(.and (.link .mainModule) (.defined .elf), [.attrMacro .tlsIe [.tlsInitialExec], .attrMacro .tlsLe [.tlsLocalExec]])] [.attrMacro .tlsIe [], .attrMacro .tlsLe []]] ++
  arrayBuffer ++ arrayScan ++ arrayOps ++ [
  .ifs [(.and (.defined .clang) (.defined .hasAttribute), [.ifs [(.hasAttr .musttail, [.attrMacro .tailCall [.musttail]])] []])] [], .ifs [(.not (.defined (.attr .tailCall)), [.attrMacro .tailCall []])] [],
  .ifs [(.and (.defined .clang) (.defined .hasBuiltin), [.ifs [(.hasBuiltin "__builtin_unpredictable",
    [.fnMacro .unpred (.expr (.call (.var "__builtin_unpredictable") [.var "c"]))])] []])] [],
  .ifs [(.not (.defined (.fnMacro .unpred)), [.fnMacro .unpred (.expr (.paren (.var "c")))])] [],
  simdTypes] ++ floatOps ++ builderOps ++ stackLimits ++ builderLinks ++ lateOps ++ stringAccess ++ [
  .typedef (.agg [.named "lean_object", .size, .size] ["m_header", "m_size", "m_capacity"]) "hpl_rt_flat",
  ptrMacro .rtFlat (.named "hpl_rt_flat"),
  .valueMacro "HPL_RT_STR" (.sizeof "lean_string_object"), .valueMacro "HPL_RT_SARR" (.sizeof "lean_sarray_object"), flatChecks,
  .fnMacro .strCheck (.expr (C.FnMacro.flatCheck.call [.var "s", .var "HPL_RT_STR", decE 1, .var "k"]))] ++
  RtGlue.protos .room ++ [rtStore "hpl_rt_ba_store" .u8 "b" "lean_sarray_cptr" (decE 1),
    rtStore "hpl_rt_fa_store" .f64 "x" "lean_float_array_cptr" (.sizeof "double"), rtCopy] ++
  memAccess ++ memAlloc ++ [.typedef (.agg [.named "lean_object", .int, .int, .ptr .u64] ["h", "alloc", "size", "d"]) "hpl_bn_obj",
  ptrMacro .bn (.named "hpl_bn_obj"),
  .valueMacro "HPL_BN_MAX" (.paren (.bin .shl (.cast .size (decE 1)) (decE 28))),
  .valueMacro "HPL_BN_OFF" (.paren (.bin .band (.paren (.bin .add (.sizeof "hpl_bn_obj") (decE 7))) (.compl (.cast .size (decE 7))))),
  .legacy ("static inline size_t hpl_bn_len(b_lean_obj_arg o) { int s = HPL_BN(o)->size; return (size_t)(s < 0 ? -(int64_t)s : (int64_t)s); }
") ["hpl_bn_len"] ["HPL_BN"], ptrMacro .bnRaw .u64 (.bin .add (.cast (.ptr .char) (.paren (.var "o"))) (.var "HPL_BN_OFF"))] ++
  RtGlue.protos .bn ++ [.ifs [(u128Cond, [.legacy u128Wide, .legacy "static inline hpl_u128 hpl_u128_of(uint64_t hi, uint64_t lo) { return ((hpl_u128)hi << 64) | lo; }
" ["hpl_u128_of"], .legacy "static inline hpl_u128 hpl_u128_w(uint64_t x) { return x; }
" ["hpl_u128_w"], .legacy "static inline uint64_t hpl_u128_lo(hpl_u128 x) { return (uint64_t)x; }
" ["hpl_u128_lo"], .legacy "static inline uint64_t hpl_u128_hi(hpl_u128 x) { return (uint64_t)(x >> 64); }
" ["hpl_u128_hi"], .legacy "static inline hpl_u128 hpl_u128_add(hpl_u128 a, hpl_u128 b) { return a + b; }
" ["hpl_u128_add"], .legacy "static inline hpl_u128 hpl_u128_mul(hpl_u128 a, hpl_u128 b) { return a * b; }
" ["hpl_u128_mul"], .legacy "static inline hpl_u128 hpl_u128_sub(hpl_u128 a, hpl_u128 b) { return a >= b ? a - b : 0; }
" ["hpl_u128_sub"], .legacy "static inline hpl_u128 hpl_u128_shr(hpl_u128 a, hpl_u128 b) { return b < 128 ? a >> (unsigned)b : 0; }
" ["hpl_u128_shr"], .legacy "static inline hpl_u128 hpl_u128_shl(hpl_u128 a, hpl_u128 b) { return b < 128 ? a << (unsigned)b : 0; }
" ["hpl_u128_shl"], .legacy "static inline uint8_t hpl_u128_lt(hpl_u128 a, hpl_u128 b) { return a < b; }
" ["hpl_u128_lt"], .legacy "static inline uint8_t hpl_u128_le(hpl_u128 a, hpl_u128 b) { return a <= b; }
" ["hpl_u128_le"], .legacy "static inline uint8_t hpl_u128_eq(hpl_u128 a, hpl_u128 b) { return a == b; }
" ["hpl_u128_eq"]])] [.legacy u128Pair, .legacy "static inline hpl_u128 hpl_u128_of(uint64_t hi, uint64_t lo) { hpl_u128 r; r.lo = lo; r.hi = hi; return r; }
" ["hpl_u128_of"], .legacy "static inline hpl_u128 hpl_u128_w(uint64_t x) { return hpl_u128_of(0, x); }
" ["hpl_u128_w"] ["hpl_u128_of"], .legacy "static inline uint64_t hpl_u128_lo(hpl_u128 x) { return x.lo; }
" ["hpl_u128_lo"], .legacy "static inline uint64_t hpl_u128_hi(hpl_u128 x) { return x.hi; }
" ["hpl_u128_hi"], .legacy "static inline hpl_u128 hpl_u128_add(hpl_u128 a, hpl_u128 b) { uint64_t lo = a.lo + b.lo; return hpl_u128_of(a.hi + b.hi + (lo < a.lo), lo); }
" ["hpl_u128_add"] ["hpl_u128_of"], .legacy "static inline hpl_u128 hpl_u128_mul64(uint64_t x, uint64_t y) {
  uint64_t xl = (uint32_t)x, xh = x >> 32, yl = (uint32_t)y, yh = y >> 32, ll = xl * yl, lh = xl * yh, hl = xh * yl;
  uint64_t mid = (ll >> 32) + (uint32_t)lh + (uint32_t)hl;
  return hpl_u128_of(xh * yh + (lh >> 32) + (hl >> 32) + (mid >> 32), (mid << 32) | (uint32_t)ll);
}
" ["hpl_u128_mul64"] ["hpl_u128_of"], .legacy "static inline hpl_u128 hpl_u128_mul(hpl_u128 a, hpl_u128 b) { hpl_u128 p = hpl_u128_mul64(a.lo, b.lo); p.hi += a.lo * b.hi + a.hi * b.lo; return p; }
" ["hpl_u128_mul"] ["hpl_u128_mul64"], .legacy "static inline uint8_t hpl_u128_lt(hpl_u128 a, hpl_u128 b) { return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo); }
" ["hpl_u128_lt"], .legacy "static inline uint8_t hpl_u128_le(hpl_u128 a, hpl_u128 b) { return !hpl_u128_lt(b, a); }
" ["hpl_u128_le"] ["hpl_u128_lt"], .legacy "static inline uint8_t hpl_u128_eq(hpl_u128 a, hpl_u128 b) { return a.hi == b.hi && a.lo == b.lo; }
" ["hpl_u128_eq"], .legacy "static inline hpl_u128 hpl_u128_sub(hpl_u128 a, hpl_u128 b) {
  if (hpl_u128_lt(a, b)) return hpl_u128_w(0);
  return hpl_u128_of(a.hi - b.hi - (a.lo < b.lo), a.lo - b.lo);
}
" ["hpl_u128_sub"] ["hpl_u128_lt", "hpl_u128_of", "hpl_u128_w"], .legacy "static inline hpl_u128 hpl_u128_shr(hpl_u128 a, hpl_u128 b) {
  if (b.hi != 0 || b.lo >= 128) return hpl_u128_w(0);
  unsigned s = (unsigned)b.lo;
  if (s == 0) return a;
  if (s >= 64) return hpl_u128_w(a.hi >> (s - 64));
  return hpl_u128_of(a.hi >> s, (a.lo >> s) | (a.hi << (64 - s)));
}
" ["hpl_u128_shr"] ["hpl_u128_of", "hpl_u128_w"], .legacy "static inline hpl_u128 hpl_u128_shl(hpl_u128 a, hpl_u128 b) {
  if (b.hi != 0 || b.lo >= 128) return hpl_u128_w(0);
  unsigned s = (unsigned)b.lo;
  if (s == 0) return a;
  if (s >= 64) return hpl_u128_of(a.lo << (s - 64), 0);
  return hpl_u128_of((a.hi << s) | (a.lo >> (64 - s)), a.lo << s);
}
" ["hpl_u128_shl"] ["hpl_u128_of", "hpl_u128_w"]], .ifs [(.defined .x86_64, [.legacy ("static inline uint64_t hpl_u128_divq(uint64_t hi, uint64_t lo, uint64_t d, uint64_t* r) {
  uint64_t q; __asm__(\"divq %4\" : \"=a\"(q), \"=d\"(*r) : \"a\"(lo), \"d\"(hi), \"r\"(d)); return q;
}
") ["hpl_u128_divq"]]), (.defined .int128, [.legacy ("static inline uint64_t hpl_u128_divq(uint64_t hi, uint64_t lo, uint64_t d, uint64_t* r) {
  unsigned __int128 n = ((unsigned __int128)hi << 64) | lo; uint64_t q = (uint64_t)(n / d); *r = (uint64_t)(n - (unsigned __int128)q * d); return q;
}
") ["hpl_u128_divq"]])] [.legacy ("static inline uint64_t hpl_u128_divq(uint64_t hi, uint64_t lo, uint64_t d, uint64_t* r) {
  uint64_t q = 0;
  for (int i = 63; i >= 0; i--) { uint64_t c = hi >> 63; hi = (hi << 1) | ((lo >> i) & 1); if (c || hi >= d) { hi -= d; q |= (uint64_t)1 << i; } }
  *r = hi; return q;
}
") ["hpl_u128_divq"]], .legacy "static inline hpl_u128 hpl_u128_div(hpl_u128 n, hpl_u128 dv) {
  uint64_t d = hpl_u128_lo(dv), hi = hpl_u128_hi(n), lo = hpl_u128_lo(n), r;
  if (LEAN_LIKELY(hi < d)) return hpl_u128_w(hpl_u128_divq(hi, lo, d, &r));
  if (d == 0) return hpl_u128_w(0);
  return hpl_u128_of(hi / d, hpl_u128_divq(hi % d, lo, d, &r));
}
" ["hpl_u128_div"] ["hpl_u128_divq", "hpl_u128_hi", "hpl_u128_lo", "hpl_u128_of", "hpl_u128_w"], .legacy "static inline hpl_u128 hpl_u128_mod(hpl_u128 n, hpl_u128 dv) {
  uint64_t d = hpl_u128_lo(dv), hi = hpl_u128_hi(n), lo = hpl_u128_lo(n), r;
  if (LEAN_LIKELY(hi < d)) { hpl_u128_divq(hi, lo, d, &r); return hpl_u128_w(r); }
  if (d == 0) return n;
  hpl_u128_divq(hi % d, lo, d, &r); return hpl_u128_w(r);
}
" ["hpl_u128_mod"] ["hpl_u128_divq", "hpl_u128_hi", "hpl_u128_lo", "hpl_u128_w"]] ++ stringAlloc ++ stringPush ++ [appendRange, stringCopy] ++ reuseBoxes ++ [.ifs [(.eq .ptrMax .u64Max, taggedInts)] natFastFallback, .legacy "static inline void hpl_release(lean_object* o) { if (!lean_is_scalar(o)) hpl_dec_ref_cold(o); }
" ["hpl_release"] ["hpl_dec_ref_cold", "lean_is_scalar"], .legacy "static inline void hpl_dec_known(lean_object* o, unsigned n) {
  assert(!lean_is_scalar(o) && (lean_ptr_tag(o) <= LeanMaxCtorTag ? lean_ctor_num_objs(o) == n : (n == 0 && lean_ptr_tag(o) == LeanString) || (hpl_is_late(o) && lean_internal_get_rc(o) > 1)));
  lean_dec_ref_known(o, n); }
" ["hpl_dec_known"] ["assert", "hpl_is_late", "lean_ctor_num_objs", "lean_dec_ref_known", "lean_internal_get_rc", "lean_is_scalar", "lean_ptr_tag"], .legacy "static inline unsigned hpl_tag1(b_lean_obj_arg o, int one, unsigned s, unsigned t) {
  assert(lean_is_scalar(o) ? !one || lean_unbox(o) == s : lean_ptr_tag(o) == t);
  return lean_is_scalar(o) ? (one ? s : (unsigned)lean_unbox(o)) : t; }
" ["hpl_tag1"] ["assert", "lean_is_scalar", "lean_ptr_tag", "lean_unbox"], .legacy "static lean_object* hpl_ensure_exclusive(lean_object* o) {
  if (lean_is_scalar(o) || LEAN_LIKELY(lean_is_exclusive(o))) return o;
  uint8_t t = lean_ptr_tag(o);
  if (t == LeanArray) return lean_copy_expand_array(o, false);
  if (t == LeanScalarArray) return lean_copy_sarray(o, lean_sarray_capacity(o));
  if (t == LeanString) return lean_copy_string(o, lean_string_capacity(o));
  if (t <= LeanMaxCtorTag) {
    unsigned n = lean_ctor_num_objs(o); size_t sz = lean_object_data_byte_size(o) - sizeof(lean_ctor_object) - n * sizeof(void*);
    lean_object* r = lean_alloc_ctor(t, n, sz); memcpy(lean_ctor_obj_cptr(r), lean_ctor_obj_cptr(o), n * sizeof(void*) + sz);
    for (unsigned i = 0; i < n; i++) lean_inc(lean_ctor_get(o, i));
    hpl_dec_ref(o); return r;
  }
  if (t == LeanMPZ) { lean_object* r = lean_int_big_add(o, lean_box(0)); hpl_dec_ref(o); return r; }
  lean_internal_panic(\"hpl: a shared value passed as `unique` or to `copy` is a closure, thunk, task or reference, which hpl cannot copy\");
}
" ["hpl_ensure_exclusive"] ["hpl_dec_ref", "lean_alloc_ctor", "lean_box", "lean_copy_expand_array", "lean_copy_sarray", "lean_copy_string", "lean_ctor_get", "lean_ctor_num_objs", "lean_ctor_obj_cptr", "lean_inc", "lean_int_big_add", "lean_internal_panic", "lean_is_exclusive", "lean_is_scalar", "lean_object_data_byte_size", "lean_ptr_tag", "lean_sarray_capacity", "lean_string_capacity", "memcpy"], .ifs [(.defined (.knob .walkCount), [.include "stdio.h", .legacy "static size_t hpl_walk_copies;\n" ["hpl_walk_copies"], .legacy ("__attribute__((destructor)) static void hpl_walk_report(void) { fprintf(stderr, \"hpl-walk copies=%zu\\n\", hpl_walk_copies); }
") [] ["fprintf", "stderr", "hpl_walk_copies"], walkCopy])] [noOp .walkCopy], .legacy "typedef struct { lean_object** p; size_t n; } hpl_ef_range;
", .legacy "static inline void hpl_ef_slots(lean_object* o, lean_object*** p, size_t* n) {
  uint8_t t = lean_ptr_tag(o);
  if (t <= LeanMaxCtorTag) { *p = lean_ctor_obj_cptr(o); *n = lean_ctor_num_objs(o); }
  else if (t == LeanArray) { *p = lean_array_cptr(o); *n = lean_array_size(o); }
  else *n = 0;
}
" ["hpl_ef_slots"] ["lean_array_cptr", "lean_array_size", "lean_ctor_num_objs", "lean_ctor_obj_cptr", "lean_ptr_tag"], .legacy "static lean_object* hpl_ensure_flat(lean_object* o) {
  if (lean_is_scalar(o)) return o;
  lean_object* o0 = o;
  o = hpl_ensure_exclusive(o); HPL_WALK_COPY(o, o0);
  hpl_ef_range buf[64]; hpl_ef_range* st = buf; size_t top = 0, cap = 64;
  lean_object** p; size_t n;
  hpl_ef_slots(o, &p, &n);
  if (n) st[top++] = (hpl_ef_range){p, n};
  while (top) {
    hpl_ef_range* r = &st[top - 1];
    lean_object** s = r->p;
    if (r->n == 1) top--; else { r->p++; r->n--; }
    lean_object* c = *s;
    if (lean_is_scalar(c)) continue;
    lean_object* c0 = c;
    c = hpl_ensure_exclusive(c); HPL_WALK_COPY(c, c0); *s = c;
    hpl_ef_slots(c, &p, &n);
    if (!n) continue;
    if (top == cap) {
      size_t nc = 2 * cap; hpl_ef_range* ns = (hpl_ef_range*)(st == buf ? malloc(nc * sizeof(hpl_ef_range)) : realloc(st, nc * sizeof(hpl_ef_range)));
      if (!ns) lean_internal_panic_out_of_memory();
      if (st == buf) memcpy(ns, buf, sizeof(buf));
      st = ns; cap = nc;
    }
    st[top++] = (hpl_ef_range){p, n};
  }
  if (st != buf) free(st);
  return o;
}
" ["hpl_ensure_flat"] ["HPL_WALK_COPY", "free", "hpl_ef_slots", "hpl_ensure_exclusive", "lean_internal_panic_out_of_memory", "lean_is_scalar", "malloc", "memcpy", "realloc"], .legacy "static lean_object* hpl_ensure_spine(lean_object* o, const uint64_t* m, unsigned nc) {
  lean_object* r = o = hpl_ensure_exclusive(o);
  for (;;) {
    if (lean_is_scalar(o)) return r;
    unsigned t = lean_ptr_tag(o); uint64_t k = t < nc ? m[t] : 0;
    lean_object** last = NULL;
    for (unsigned i = 0; k; i++, k >>= 1) if (k & 1) {
      if (last) *last = hpl_ensure_spine(*last, m, nc);
      last = lean_ctor_obj_cptr(o) + i;
    }
    if (!last) return r;
    o = *last = hpl_ensure_exclusive(*last);
  }
}
" ["hpl_ensure_spine"] ["hpl_ensure_exclusive", "lean_ctor_obj_cptr", "lean_is_scalar", "lean_ptr_tag"], .legacy "static inline void hpl_arr_rev(lean_object** p, size_t n) { for (size_t i = 0, j = n; i < j--; i++) { lean_object* t = p[i]; p[i] = p[j]; p[j] = t; } }
" ["hpl_arr_rev"], .legacy "typedef struct { lean_object** p; size_t n; int rev; } hpl_seg;
", .legacy "static inline hpl_seg hpl_seg_slice(b_lean_obj_arg a, b_lean_obj_arg s, b_lean_obj_arg e, int rev) {
  size_t y = lean_array_size(a), x = lean_is_scalar(s) ? lean_unbox(s) : y;
  if (lean_is_scalar(e) && lean_unbox(e) < y) y = lean_unbox(e);
  return (hpl_seg){ lean_array_cptr(a) + (x < y ? x : 0), x < y ? y - x : 0, rev };
}
" ["hpl_seg_slice"] ["lean_array_cptr", "lean_array_size", "lean_is_scalar", "lean_unbox"], .legacy "static inline hpl_seg hpl_seg_get(b_lean_obj_arg a, b_lean_obj_arg i, lean_object** d) {
  return (hpl_seg){ lean_is_scalar(i) && lean_unbox(i) < lean_array_size(a) ? lean_array_cptr(a) + lean_unbox(i) : d, 1, 0 };
}
" ["hpl_seg_get"] ["lean_array_cptr", "lean_array_size", "lean_is_scalar", "lean_unbox"], .legacy "static inline __attribute__((always_inline)) void hpl_seg_fill(lean_object** d, const hpl_seg* s, size_t m, int inc) {
  for (size_t k = 0; k < m; k++) for (size_t i = 0, n = s[k].n; i < n; i++) {
    lean_object* x = s[k].p[s[k].rev ? n - 1 - i : i]; if (inc) lean_inc(x); *d++ = x; }
}
" ["hpl_seg_fill"] ["lean_inc"], .legacy "static __attribute__((noinline)) lean_object* hpl_arr_cat_new(lean_obj_arg own, size_t m, const hpl_seg* s, size_t n, int move) {
  lean_object* r = lean_alloc_array(n, n); hpl_seg_fill(lean_array_cptr(r), s, m, !move);
  if (move) lean_free_object(own); else if (own) hpl_dec(own);
  return r;
}
" ["hpl_arr_cat_new"] ["hpl_dec", "hpl_seg_fill", "lean_alloc_array", "lean_array_cptr", "lean_free_object"], .legacy "static inline __attribute__((always_inline)) lean_object* hpl_arr_cat(lean_obj_arg own, size_t m, hpl_seg* s) {
  size_t n = 0; int move = 0;
  for (size_t k = 0; k < m; k++) n += s[k].n;
  if (own && LEAN_LIKELY(lean_is_exclusive(own)) && n == lean_array_size(own)) {
    lean_object** b = lean_array_cptr(own); int cover = 1;
    for (size_t k = 0; k < m; k++) {
      uintptr_t x = (uintptr_t)s[k].p, y = (uintptr_t)(s[k].p + s[k].n);
      if (s[k].n == 0) continue;
      if (x < (uintptr_t)b || y > (uintptr_t)(b + n)) cover = 0;
      for (size_t l = 0; l < k; l++) if (s[l].n && x < (uintptr_t)(s[l].p + s[l].n) && (uintptr_t)s[l].p < y) cover = 0;
    }
    if (cover) {
      size_t lo = 0, hi = m, o = 0, e = n;
      while (lo < hi && (s[lo].n == 0 || (s[lo].p == b + o && (!s[lo].rev || s[lo].n == 1)))) o += s[lo++].n;
      while (lo < hi && (s[hi - 1].n == 0 || (s[hi - 1].p + s[hi - 1].n == b + e && (!s[hi - 1].rev || s[hi - 1].n == 1)))) e -= s[--hi].n;
      if (hi - lo == 1) { hpl_arr_rev(b + o, e - o); return own; }
      if (e - o <= 64) {
        lean_object* t[64];
        for (size_t i = 0; i < e - o; i++) t[i] = b[o + i];
        for (size_t k = lo; k < hi; k++) s[k].p = t + (s[k].p - (b + o));
        hpl_seg_fill(b + o, s + lo, hi - lo, 0); return own;
      }
      move = 1;
    }
  }
  return hpl_arr_cat_new(own, m, s, n, move);
}
" ["hpl_arr_cat"] ["hpl_arr_cat_new", "hpl_arr_rev", "hpl_seg_fill", "lean_array_cptr", "lean_array_size", "lean_is_exclusive"], .legacy "static inline lean_object* hpl_arr_rotl(lean_obj_arg p, b_lean_obj_arg k) {
  size_t n = lean_array_size(p), m = lean_is_scalar(k) && lean_unbox(k) < n ? lean_unbox(k) : n;
  if (!LEAN_LIKELY(lean_is_exclusive(p) && m)) return NULL;
  lean_object** b = lean_array_cptr(p); lean_object* t = b[0];
  for (size_t i = 1; i < m; i++) b[i - 1] = b[i];
  b[m - 1] = t; return p;
}
" ["hpl_arr_rotl"] ["lean_array_cptr", "lean_array_size", "lean_is_exclusive", "lean_is_scalar", "lean_unbox"], .legacy "static inline int hpl_has_comp(lean_object* o, unsigned i) { return !lean_is_scalar(o) && lean_ptr_tag(o) <= LeanMaxCtorTag && i < lean_ctor_num_objs(o); }
" ["hpl_has_comp"] ["lean_ctor_num_objs", "lean_is_scalar", "lean_ptr_tag"], .legacy "static inline lean_object* hpl_ensure_comp(lean_object* o, unsigned i) { if (hpl_has_comp(o, i)) lean_ctor_set(o, i, hpl_ensure_exclusive(lean_ctor_get(o, i))); return o; }
" ["hpl_ensure_comp"] ["hpl_ensure_exclusive", "hpl_has_comp", "lean_ctor_get", "lean_ctor_set"], .legacy "static inline lean_object* hpl_par_get_row(b_lean_obj_arg a, b_lean_obj_arg off, b_lean_obj_arg w) {
  if (!lean_is_scalar(w)) lean_internal_panic_out_of_memory();
  size_t n = lean_unbox(w), sz = lean_sarray_size(a), o = lean_is_scalar(off) ? lean_unbox(off) : SIZE_MAX;
  lean_object* r = lean_alloc_sarray(sizeof(double), n, n); double* d = (double*)lean_sarray_cptr(r); const double* s = (const double*)lean_sarray_cptr(a);
  for (size_t k = 0; k < n; k++) d[k] = o < sz && k < sz - o ? s[o + k] : 0.0;
  return r;
}
" ["hpl_par_get_row"] ["lean_alloc_sarray", "lean_internal_panic_out_of_memory", "lean_is_scalar", "lean_sarray_cptr", "lean_sarray_size", "lean_unbox"], .legacy "static inline lean_object* hpl_par_set_row(lean_object* a, b_lean_obj_arg off, b_lean_obj_arg w, b_lean_obj_arg row) {
  size_t sz = lean_sarray_size(a), m = lean_sarray_size(row);
  if (lean_is_scalar(w) && lean_unbox(w) < m) m = lean_unbox(w);
  if (!lean_is_scalar(off) || lean_unbox(off) >= sz) return a;
  size_t o = lean_unbox(off); if (m > sz - o) m = sz - o;
  if (m == 0) return a;
  a = hpl_ensure_exclusive(a);
  memcpy((double*)lean_sarray_cptr(a) + o, lean_sarray_cptr(row), m * sizeof(double));
  return a;
}
" ["hpl_par_set_row"] ["hpl_ensure_exclusive", "lean_is_scalar", "lean_sarray_cptr", "lean_sarray_size", "lean_unbox", "memcpy"], .ifs [(.link .rtStart, [.ifs [(.not (.link .platThreads), [.legacy ("static inline size_t hpl_par_threads(void) {
  return 1;
}
") ["hpl_par_threads"]]), (.link .threadWorkers, [.legacy ("static inline size_t hpl_par_threads(void) {
  return (size_t)HPL_THREAD_WORKERS + 1;
}
") ["hpl_par_threads"] ["HPL_THREAD_WORKERS"]])] [.legacy ("static inline size_t hpl_par_threads(void) {
  static size_t c;
  size_t n = __atomic_load_n(&c, __ATOMIC_RELAXED);
  if (n == 0) { unsigned k = hpl_plat_thread_count(); n = k < 1 ? 1 : k; __atomic_store_n(&c, n, __ATOMIC_RELAXED); }
  return n;
}
") ["hpl_par_threads"] ["hpl_plat_thread_count"]]])] [.legacy ("static inline size_t hpl_par_threads(void) {
  static size_t n;
  if (n == 0) { const char* e = getenv(\"HPL_THREADS\"); long k = e ? atol(e) : sysconf(_SC_NPROCESSORS_ONLN); n = k < 1 ? 1 : (size_t)k; }
  return n;
}
") ["hpl_par_threads"] ["atol", "getenv", "sysconf"]], .ifs [(.defined (.knob .testInclude), [.includeMacro .testInclude])] [],
  rawOps] ++ uniqueArrays ++ conversionCache ++ imageCache)]

private def profFn (op : ProfileOp) (ret : C.Ty) (params : List (C.Ty × String)) (body : List C.Stmt) : C.Top :=
  staticFn ret op.spell params body .always

private def profAdd (dst delta : C.Expr) : C.Stmt :=
  cst "__atomic_fetch_add" [.addr dst, delta, .var "__ATOMIC_RELAXED"]

private def profHit (i e count bytes : C.Expr) : List C.Stmt :=
  [profAdd (.index (.index (.var "hpl_pc") i) e) count, profAdd (.index (.index (.var "hpl_pb") i) e) bytes]

private def profAttr (count bytes : C.Expr) : List C.Stmt :=
  [profAdd (.var "hpl_attr_n") count, profAdd (.var "hpl_attr_b") bytes,
   profAdd (.index (.var "hpl_an") (.var "hpl_last")) count, profAdd (.index (.var "hpl_ab") (.var "hpl_last")) bytes]

private def traceFns : List C.Top :=
  let id := C.Expr.var "id"
  let b := C.Expr.var "b"
  let flag := C.Expr.index (.var "hpl_tfl") id
  let test := C.Expr.bin .lor (.bin .eq flag (decE 1)) (.paren (.bin .land (.bin .eq flag (decE 2)) (.bin .ge b (.var "hpl_tmin"))))
  let idx := C.Expr.bin .add (.bin .add (.bin .mul (.var "HPL_NS") (decE 3)) (.bin .mul (decE 2) (.var "f"))) (.var "k")
  [profFn .trace .void [(.uint, "id"), (.u64, "b")] [.when test (cst "hpl_trec" [id, b])],
   profFn .fn .void [(.uint, "f"), (.uint, "k")] [ProfileOp.trace.stmt [idx, decE 0]]]

private def profFns (trace : Bool) : List C.Top :=
  let i := C.Expr.var "i"
  let e := C.Expr.var "e"
  let b := C.Expr.var "b"
  let n := C.Expr.var "n"
  let seen := C.Expr.var "hpl_insite"
  let idx := C.Expr.bin .add (.bin .mul i (decE 3)) e
  let mark := C.Ty.named "hpl_prof_mark"
  let stamp (x : String) : C.Expr := .member (.var "mark") x
  let start (wrap : Bool) : C.Top :=
    let ns : List C.Expr := if wrap then [.var "hpl_out_n", .var "hpl_out_b"] else [decE 0, decE 0]
    profFn .start mark [] [.decl mark "mark" (.braces ns), .ret (.var "mark")]
  let stop (wrap : Bool) : C.Top :=
    profFn .stop .void [(.uint, "i"), (mark, "mark")] (if wrap then
      [.decl .u64 "n" (.bin .sub (.var "hpl_out_n") (stamp "n")), .decl .u64 "b" (.bin .sub (.var "hpl_out_b") (stamp "b"))] ++
        profHit i (decE 0) n b ++ profAttr n b
      else [ProfileOp.hit.stmt [i, decE 0, decE 0]])
  [profFn .setIn .void [] (if trace then [.assign "hpl_insite" (decE 1)] else []),
   profFn .wrapped .void [(.size, "sz")] (if trace then [.ite seen (.assign "hpl_insite" (decE 0)) (ProfileOp.trace.stmt [.var "HPL_OUTSIDE", .var "sz"])] else []),
   profFn .hit .void [(.uint, "i"), (.uint, "e"), (.u64, "b")] (profHit i e (decE 1) b ++ (if trace then [ProfileOp.trace.stmt [idx, b]] else [])),
   profFn .call .void [(.uint, "i")] [.assign "hpl_last" i, ProfileOp.hit.stmt [i, decE 0, decE 0]],
   profFn .alloc .void [(.uint, "i"), (.size, "b")] ([ProfileOp.setIn.stmt [], ProfileOp.hit.stmt [i, decE 0, b]] ++ profAttr (decE 1) b),
   profFn .copy .void [(.uint, "i"), (.size, "b")] ([ProfileOp.hit.stmt [i, decE 1, b]] ++ profAttr (decE 1) b),
   .typedef (.agg [.u64, .u64] ["n", "b"]) "hpl_prof_mark",
   .ifs [(.defined (.knob .profileWrap), [start true, stop true])] [start false, stop false]]

private def wrapAlloc (f : String) (t : C.Ty) : List C.Top :=
  let sz := C.Expr.var "sz"
  let real := "__real_" ++ f
  let body := [profAdd (.index (.var "hpl_wn") (.var "hpl_last")) (decE 1), profAdd (.index (.var "hpl_wb") (.var "hpl_last")) sz,
         profAdd (.var "hpl_out_n") (decE 1), profAdd (.var "hpl_out_b") sz, ProfileOp.wrapped.stmt [sz], .retCall false (cfn real) [sz]]
  [.item (.proto { scope := .extern } .obj real [(t, "sz")]),
   .item (.fn { link := { scope := .plain, attrs := [.weak] }, ret := .obj, sym := "__wrap_" ++ f, params := [(t, "sz")], locals := [], body })]

private def tracePrelude (nf : Nat) (cells : List C.Expr) (flags : List Nat) : List C.Top :=
  [.include "time.h", .valueMacro "HPL_NF" (.lit (.dec nf)), .legacy ("typedef struct { uint64_t ts, bytes; uint32_t tid, id; } hpl_te;
"),
   .item (.global { scope := .static } (.arrN (.const (.ptr (.const .char))) (.num (cells.length + 1))) "hpl_tr" (some (.braces (cells ++ [.lit (.dec 0)])))),
   .item (.global { scope := .static } (.arrN (.const .u8) (.num (flags.length + 1))) "hpl_tfl" (some (.braces ((flags ++ [0]).map fun k => .lit (.dec k))))),
   .legacy ("static hpl_te *hpl_ring;
static uint64_t hpl_cap, hpl_tn, hpl_tmin, hpl_t0;
static uint32_t hpl_tids;
static __thread uint32_t hpl_tid;
__thread int hpl_insite;
static uint64_t hpl_now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec; }
static void hpl_trec(unsigned id, uint64_t b) {
  if (!hpl_ring) return;
  if (!hpl_tid) hpl_tid = __atomic_add_fetch(&hpl_tids, 1, __ATOMIC_RELAXED);
  uint64_t k = __atomic_fetch_add(&hpl_tn, 1, __ATOMIC_RELAXED);
  hpl_te *e = &hpl_ring[k % hpl_cap];
  e->ts = hpl_now() - hpl_t0; e->bytes = b; e->tid = hpl_tid; e->id = id;
}
")
    ["hpl_ring", "hpl_cap", "hpl_tn", "hpl_tmin", "hpl_t0", "hpl_tids", "hpl_tid", "hpl_insite", "hpl_now", "hpl_trec"] ["clock_gettime"], .valueMacro "HPL_OUTSIDE" (.paren (.bin .add (.bin .mul (.var "HPL_NS") (decE 3)) (.bin .mul (decE 2) (.var "HPL_NF"))))] ++ traceFns

def profPrelude (n : Nat) (trace : Option (Nat × List C.Expr × List Nat) := none) : List C.Top × List C.Top :=
  ([.include "stdio.h", .include "stdlib.h", .include "signal.h", .valueMacro "HPL_NS" (.lit (.dec n)), .legacy ("static uint64_t hpl_pc[HPL_NS + 1][3], hpl_pb[HPL_NS + 1][3];
") ["hpl_pc", "hpl_pb"] ["HPL_NS"]] ++ (match trace with
  | none => []
  | some (nf, cells, flags) => tracePrelude nf cells flags) ++
    [.legacy ("
static __thread unsigned hpl_last = HPL_NS;
static uint64_t hpl_wn[HPL_NS + 1], hpl_wb[HPL_NS + 1], hpl_an[HPL_NS + 1], hpl_ab[HPL_NS + 1];
__attribute__((weak)) uint64_t hpl_attr_n;
__attribute__((weak)) uint64_t hpl_attr_b;
__attribute__((weak)) uint64_t hpl_out_n;
__attribute__((weak)) uint64_t hpl_out_b;
__attribute__((weak)) int hpl_prof_started;
__attribute__((weak)) int hpl_out_done;
")
    ["hpl_last", "hpl_wn", "hpl_wb", "hpl_an", "hpl_ab", "hpl_attr_n", "hpl_attr_b", "hpl_out_n", "hpl_out_b", "hpl_prof_started", "hpl_out_done"] ["HPL_NS"]] ++ profFns trace.isSome ++ [.legacy ("__attribute__((weak)) lean_object *initialize_leaner_Leaner_Annot(uint8_t b) { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
__attribute__((weak)) lean_object *initialize_leaner_Leaner_Annot_NoAlloc(uint8_t b) { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
__attribute__((weak)) lean_object *initialize_leaner_Leaner_Annot_Expect(uint8_t b) { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
__attribute__((weak)) lean_object *initialize_leaner_Leaner_Annot_CLayout(uint8_t b) { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
")
    ["initialize_leaner_Leaner_Annot", "initialize_leaner_Leaner_Annot_NoAlloc", "initialize_leaner_Leaner_Annot_Expect", "initialize_leaner_Leaner_Annot_CLayout"] ["lean_box", "lean_io_result_mk_ok"], .ifs [(.defined (.knob .profileWrap), wrapAlloc "lean_alloc_small_object_core" .uint ++ wrapAlloc "lean_alloc_object" .size)] []],
   [.ifs [(.defined (.knob .profileWrap), [.legacy ("static void hpl_prof_dump(void) {
  static int done;
  if (done) return;
  done = 1;
  const char *path = getenv(\"HPL_PROFILE\");
  FILE *f = path ? fopen(path, hpl_prof_started ? \"a\" : \"w\") : stderr;
  if (!f) f = stderr;
  hpl_prof_started = 1;
  for (size_t i = 0; i < HPL_NS; i++)
    for (int e = 0; e < 3; e++)
      if (hpl_pt[i][e] && hpl_pc[i][e])
        fprintf(f, \"%s%llu,\\\"bytes\\\":%llu}\\n\", hpl_pt[i][e], (unsigned long long)hpl_pc[i][e], (unsigned long long)hpl_pb[i][e]);
  if (!hpl_out_done) {
    hpl_out_done = 1;
    uint64_t n = hpl_out_n > hpl_attr_n ? hpl_out_n - hpl_attr_n : 0, b = hpl_out_b > hpl_attr_b ? hpl_out_b - hpl_attr_b : 0;
    if (n) fprintf(f, \"{\\\"event\\\":\\\"alloc\\\",\\\"fn\\\":\\\"-\\\",\\\"kind\\\":\\\"outside-hpl\\\",\\\"pos\\\":\\\"-\\\",\\\"record\\\":\\\"profile\\\",\\\"site\\\":\\\"outside-hpl\\\",\\\"count\\\":%llu,\\\"bytes\\\":%llu}\\n\", (unsigned long long)n, (unsigned long long)b);
  }
  for (size_t i = 0; i <= HPL_NS; i++)
    if (hpl_wn[i] > hpl_an[i])
      fprintf(f, \"{\\\"event\\\":\\\"alloc\\\",%s,\\\"kind\\\":\\\"outside-hpl-after\\\",\\\"record\\\":\\\"profile\\\",\\\"count\\\":%llu,\\\"bytes\\\":%llu}\\n\", hpl_pnm[i], (unsigned long long)(hpl_wn[i] - hpl_an[i]), (unsigned long long)(hpl_wb[i] > hpl_ab[i] ? hpl_wb[i] - hpl_ab[i] : 0));
  if (f != stderr) fclose(f); else fflush(f);
}
")
    ["hpl_prof_dump"]
    ["HPL_NS", "fclose", "fflush", "fopen", "fprintf", "getenv", "hpl_ab", "hpl_an", "hpl_attr_b", "hpl_attr_n", "hpl_out_b", "hpl_out_done",
     "hpl_out_n", "hpl_pb", "hpl_pc", "hpl_pnm", "hpl_prof_started", "hpl_pt", "hpl_wb", "hpl_wn", "stderr"]])] [.legacy ("static void hpl_prof_dump(void) {
  static int done;
  if (done) return;
  done = 1;
  const char *path = getenv(\"HPL_PROFILE\");
  FILE *f = path ? fopen(path, hpl_prof_started ? \"a\" : \"w\") : stderr;
  if (!f) f = stderr;
  hpl_prof_started = 1;
  for (size_t i = 0; i < HPL_NS; i++)
    for (int e = 0; e < 3; e++)
      if (hpl_pt[i][e] && hpl_pc[i][e])
        fprintf(f, \"%s%llu,\\\"bytes\\\":%llu}\\n\", hpl_pt[i][e], (unsigned long long)hpl_pc[i][e], (unsigned long long)hpl_pb[i][e]);
  if (f != stderr) fclose(f); else fflush(f);
}
")
    ["hpl_prof_dump"]
    ["HPL_NS", "fclose", "fflush", "fopen", "fprintf", "getenv", "hpl_pb", "hpl_pc", "hpl_prof_started", "hpl_pt", "stderr"]], .legacy (if trace.isNone then "
static void hpl_prof_sig(int s) { hpl_prof_dump(); signal(s, SIG_DFL); raise(s); }
__attribute__((constructor)) static void hpl_prof_init(void) {
  atexit(hpl_prof_dump); signal(SIGINT, hpl_prof_sig); signal(SIGTERM, hpl_prof_sig);
}
" else "
static void hpl_trace_dump(void) {
  static int done;
  if (done || !hpl_ring) return;
  done = 1;
  const char *path = getenv(\"HPL_TRACE\");
  FILE *f = path ? fopen(path, \"w\") : stderr;
  if (!f) f = stderr;
  uint64_t n = hpl_tn, from = n > hpl_cap ? n - hpl_cap : 0;
  fprintf(f, \"{\\\"capacity\\\":%llu,\\\"dropped\\\":%llu,\\\"events\\\":%llu,\\\"min_alloc_bytes\\\":%llu,\\\"record\\\":\\\"trace-meta\\\",\\\"threads\\\":%u}\\n\",
          (unsigned long long)hpl_cap, (unsigned long long)from, (unsigned long long)n, (unsigned long long)hpl_tmin, hpl_tids);
  for (uint64_t k = from; k < n; k++) {
    hpl_te *e = &hpl_ring[k % hpl_cap];
    fprintf(f, \"{\\\"bytes\\\":%llu,%s,\\\"thread\\\":%u,\\\"ts_ns\\\":%llu}\\n\", (unsigned long long)e->bytes, hpl_tr[e->id], e->tid, (unsigned long long)e->ts);
  }
  if (f != stderr) fclose(f); else fflush(f);
}
static void hpl_prof_all(void) { hpl_trace_dump(); hpl_prof_dump(); }
static void hpl_prof_sig(int s) { hpl_prof_all(); signal(s, SIG_DFL); raise(s); }
__attribute__((constructor)) static void hpl_prof_init(void) {
  const char *m = getenv(\"HPL_TRACE_MIN\");
  hpl_cap = 1ull << 20;
  hpl_tmin = m ? strtoull(m, 0, 10) : 256;
  hpl_t0 = hpl_now();
  hpl_ring = (hpl_te *)calloc(hpl_cap, sizeof(hpl_te));
  atexit(hpl_prof_all); signal(SIGINT, hpl_prof_sig); signal(SIGTERM, hpl_prof_sig);
}
")
    []
    (if trace.isNone then ["atexit", "hpl_prof_dump", "raise", "signal"]
      else ["atexit", "calloc", "fclose", "fflush", "fopen", "fprintf", "getenv", "hpl_cap", "hpl_now", "hpl_prof_dump", "hpl_ring", "hpl_t0", "hpl_tids",
       "hpl_tmin", "hpl_tn", "hpl_tr", "raise", "signal", "stderr", "strtoull"])])

end Hpl.EmitC
