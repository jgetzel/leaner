import Hpl.Back.EmitC.Program
import Hpl.Back.EmitC.Prelude
import Hpl.Back.C
import Hpl.Back.CCodec
import Hpl.Pass.DeclFacts
open Gear

open Hpl Lean

namespace CModelTest

def fBody : Code :=
  .let 2 (.usize) false (.lit (.int .usize 10)) <|
  .let 3 (.bool) false (.arith .lt 0 2) <|
  .cases 3 [(1, .ret 1)] (some <|
    .inc 1 1 <|
    .let 4 (.internal) false (.ctor 1 2 1 0 [(.obj 0, 1), (.obj 1, 1), (.usize 2, 0)]) <|
    .ret 4)

def f : Decl := { name := `T.f, formals := [{ x := 0, tl := .usize }, { x := 1, tl := .internal }], ret := .internal, body := fBody }

def hBody : Code :=
  .jp 1 [(1, .usize), (2, .usize)] {}
    (.let 3 (.usize) false (.lit (.int .usize 0)) <|
     .let 4 (.bool) false (.arith .eq 1 3) <|
     .cases 4 [(1, .ret 2)] (some <|
       .let 5 (.usize) false (.lit (.int .usize 1)) <|
       .let 6 (.usize) false (.arith .sub 1 5) <|
       .let 7 (.usize) false (.arith .add 2 1) <|
       .jmp 1 [6, 7]))
    (.let 8 (.usize) false (.lit (.int .usize 0)) <| .jmp 1 [0, 8])

def h : Decl := { name := `T.h, formals := [{ x := 0, tl := .usize }], ret := .usize, body := hBody }

def gBody : Code :=
  .let 2 (.usize) false (.call `T.h [0]) <|
  .let 3 (.internal) false (.call `T.f [2, 1]) <|
  .cases 3 [(1, .let 4 (.internal) false (.proj (.obj 0) 3) <| .inc 4 1 <| .dec 3 <| .ret 4)] (some (.ret 3))

def g : Decl := { name := `T.g, formals := [{ x := 0, tl := .usize }, { x := 1, tl := .internal }], ret := .internal, body := gBody }

def prog : Program := { decls := [f, h, g] }

def symOf (n : Name) : Except String String := .ok ("l_" ++ n.toString.replace "." "_")

def items : List C.Item := match EmitC.cItems symOf (DeclFacts.program .lp64 prog) {} with
  | .ok is => is
  | .error _ => []

def cx : Interp.Ctx := { decls := declMap prog.decls, counted := true }

def irObs (args : List Interp.OV) : Option Interp.OV × Nat × String × Nat :=
  let r := Interp.run cx `T.g args
  (r.result.toOption, r.panics.size, r.out, r.leaked)

def cRun (args : List Interp.OV) : C.Run := C.run (C.Item.fns items) (fun _ => none) {} {} "l_T_g" [false, false] args 100000 1000

#guard C.modelled? items
#guard (C.Item.fns items).length == 3
#guard (C.Item.fns items).all (·.parses)
#guard !(C.Expr.bin .sub (.var "a") (.bin .sub (.var "b") (.var "c"))).parses
#guard (C.Expr.bin .sub (.var "a") (.paren (.bin .sub (.var "b") (.var "c")))).parses
#guard (match EmitC.cItems symOf (DeclFacts.program .lp64 prog) {} with | .ok is => String.join (is.map C.Item.print) | .error _ => "").length > 0
#guard (cRun [.int 3, .ctor 0 [] [7]]).obs == irObs [.int 3, .ctor 0 [] [7]]
#guard (cRun [.int 5, .ctor 0 [] [7]]).obs == irObs [.int 5, .ctor 0 [] [7]]
#guard (cRun [.int 5, .ctor 0 [] [7]]).result.toOption == some (.ctor 0 [] [7])
#guard (cRun [.int 5, .ctor 0 [] [7]]).leaked == 0

def rBody : Code :=
  .let 1 (.internal) false (.reset 2 0 []) <|
  .let 2 (.internal) false (.reuse 1 0 2 0 0 false [(.obj 0, 3), (.obj 1, 4)]) <|
  .ret 2

def r : Decl := { name := `T.r, formals := [{ x := 0, tl := .internal }, { x := 3, tl := .internal }, { x := 4, tl := .internal }], ret := .internal, body := rBody, resets := [1] }

def mBody : Code :=
  .let 5 (.internal) false (.proj (.obj 1) 0) <|
  .let 1 (.internal) false (.reset 2 0 [(1, 5)]) <|
  .let 2 (.internal) false (.reuse 1 0 2 0 0 false [(.obj 0, 3), (.obj 1, 5)]) <|
  .ret 2

def m : Decl := { name := `T.m, formals := [{ x := 0, tl := .internal }, { x := 3, tl := .internal }], ret := .internal, body := mBody, resets := [1] }

def rrProg : Program := { decls := [r, m] }

def rrItems : List C.Item := match EmitC.cItems symOf (DeclFacts.program .lp64 rrProg) {} with
  | .ok is => is
  | .error _ => []

def rrObs (f : Name) (args : List Interp.OV) : Option Interp.OV × Nat × String × Nat :=
  let r := Interp.run { decls := declMap rrProg.decls, counted := true } f args
  (r.result.toOption, r.panics.size, r.out, r.leaked)

def rrRun (sym : String) (args : List Interp.OV) : C.Run :=
  C.run (C.Item.fns rrItems) (fun _ => none) {} {} sym (args.map fun _ => false) args 100000 1000

def rArgs : List Interp.OV := [.ctor 0 [.ctor 0 [] [1], .ctor 0 [] [2]] [], .ctor 0 [] [3], .ctor 0 [] [4]]
def mArgs : List Interp.OV := [.ctor 0 [.ctor 0 [] [1], .ctor 0 [] [2]] [], .ctor 0 [] [3]]

#guard C.modelled? rrItems
#guard (C.Item.fns rrItems).length == 2
#guard (rrRun "l_T_r" rArgs).obs == rrObs `T.r rArgs
#guard (rrRun "l_T_r" rArgs).result.toOption == some (.ctor 0 [.ctor 0 [] [3], .ctor 0 [] [4]] [])
#guard (rrRun "l_T_m" mArgs).obs == rrObs `T.m mArgs
#guard (rrRun "l_T_m" mArgs).result.toOption == some (.ctor 0 [.ctor 0 [] [3], .ctor 0 [] [2]] [])
#guard (rrRun "l_T_m" mArgs).leaked == 0

def ubFn (body : List C.Stmt) (locals : List (C.Ty × String) := []) : C.Fn :=
  { link := { scope := .static }, ret := .int, sym := "u", params := [(.int, "a")], locals, body }

def ubRun (body : List C.Stmt) (locals : List (C.Ty × String) := []) (a : Nat := 2147483647) : Except C.Err Interp.OV :=
  (C.run [ubFn body locals] (fun _ => none) {} {} "u" [false] [.int (UInt64.ofNat a)] 1000 100).result

def isUb : Except C.Err Interp.OV → Bool
  | .error (.ub _) => true
  | _ => false

#guard isUb (ubRun [.ret (.bin .add (.var "a") (.lit (.dec 1)))])
#guard !isUb (ubRun [.ret (.cast .int (.bin .add (.cast .uint (.var "a")) (.lit (.decU 1))))])
#guard isUb (ubRun [.ret (.var "b")] [(.int, "b")])
#guard isUb (ubRun [.ret (.bin .shl (.lit (.dec 1)) (.lit (.dec 32)))])
#guard isUb (ubRun [.ret (.bin .div (.var "a") (.lit (.dec 0)))])
#guard isUb (ubRun [])
#guard isUb (ubRun [.call (some "o") (.fx .allocCtor) [.lit (.dec 0), .lit (.dec 1), .lit (.dec 0)],
  .assign "p" (.rd .ctorGet [.var "o", .lit (.dec 0)]), .ret (.lit (.dec 0))] [(.obj, "o"), (.obj, "p")])
#guard isUb (ubRun [.call (some "o") (.fx .allocCtor) [.lit (.dec 0), .lit (.dec 0), .lit (.dec 8)],
  .call none (.fx (.ctorSetScalar .u64)) [.var "o", .lit (.dec 0), .lit (.dec 1)],
  .ret (.cast .int (.rd (.ctorGetScalar .u32) [.var "o", .lit (.dec 0)]))] [(.obj, "o")])
#guard isUb (ubRun [.call (some "o") (.fx .allocCtor) [.lit (.dec 0), .lit (.dec 0), .lit (.dec 8)],
  .call none (.fx (.ctorSetScalar .u64)) [.var "o", .lit (.dec 0), .lit (.dec 1)],
  .ret (.cast .int (.rd (.ctorGetScalar .u32) [.var "o", .lit (.dec 2)]))] [(.obj, "o")])
#guard isUb (ubRun [.call (some "o") (.fx .allocCtor) [.lit (.dec 0), .lit (.dec 0), .lit (.dec 8)],
  .call none (.fx (.ctorSetScalar .u64)) [.var "o", .lit (.dec 0), .lit (.dec 1)],
  .call none (.fx .dec) [.var "o"],
  .ret (.cast .int (.rd (.ctorGetScalar .u64) [.var "o", .lit (.dec 0)]))] [(.obj, "o")])
#guard isUb (ubRun [.call (some "o") (.fx .allocCtor) [.lit (.dec 0), .lit (.dec 0), .lit (.dec 8)],
  .ret (.cast .int (.rd (.ctorGetScalar .u64) [.var "o", .lit (.dec 8)]))] [(.obj, "o")])

#guard isUb (C.run [{ link := { scope := .static }, ret := .obj, sym := "r", params := [], locals := [(.obj, "o")], body := [
  .call (some "o") (.fx .allocCtor) [.lit (.dec 0), .lit (.dec 0), .lit (.dec 8)], .ret (.var "o")] }]
  (fun _ => none) {} {} "r" [] [] 1000 100).result
#guard isUb (C.run [{ link := { scope := .static }, ret := .obj, sym := "r", params := [], locals := [(.obj, "o"), (.obj, "p")], body := [
  .call (some "o") (.fx .allocCtor) [.lit (.dec 0), .lit (.dec 1), .lit (.dec 0)],
  .call (some "p") (.ext "lean_id" `id) [.var "o"], .ret (.var "p")] }]
  (fun _ => some fun _ vs => pure (vs.headD (.box 0))) {} {} "r" [] [] 1000 100).result

def leakFn (s : String) (body : List C.Stmt) : C.DeclOut :=
  { name := .str .anonymous s, items := [.fn { link := { scope := .static }, ret := .int, sym := s, params := [], locals := [], body }] }

#guard (({ decls := #[leakFn "a" [.call none (.fn "p") [], .ret (.lit (.dec 0))]], prims := #[leakFn "p" [.ret (.lit (.dec 0))]] } : C.CUnit).primLeak) == some "p"
#guard (({ decls := #[leakFn "p" [.ret (.lit (.dec 0))]], prims := #[leakFn "p" [.ret (.lit (.dec 0))]] } : C.CUnit).primLeak) == some "p"
#guard (({ decls := #[leakFn "a" [.call none (.fn "b") [], .ret (.lit (.dec 0))], leakFn "b" [.ret (.lit (.dec 0))]], prims := #[leakFn "p" [.ret (.lit (.dec 0))]] } : C.CUnit).primLeak).isNone
#guard (match EmitC.cItems symOf (DeclFacts.program .lp64 prog) {}, EmitC.declOuts symOf (DeclFacts.program .lp64 prog) {} with
  | .ok is, .ok (os, _) => is == os.toList.flatMap (·.all)
  | _, _ => false)

#guard (match EmitC.cItems symOf (DeclFacts.program .lp64 prog) {}, EmitC.cItems symOf (DeclFacts.program .lp64 rrProg) {} with
  | .ok is, .ok js => (is ++ js).all fun i => (Codec.decode (Codec.encode i) : Option C.Item) == some i
  | _, _ => false)

def forFn : C.Fn :=
  { link := { scope := .static }, ret := .int, sym := "g", params := [], locals := [],
    body := [.forLoop [.decl .size "i" (.lit (.dec 0))] (.bin .lt (.var "i") (.lit (.dec 3))) [.assign "i" (.bin .add (.var "i") (.lit (.dec 1)))] .cont, .ret (.lit (.dec 0))] }

#guard forFn.modelled
#guard forFn.parses
#guard !({ forFn with body := [.forLoop [.ret (.lit (.dec 0))] (.lit (.dec 1)) [] .cont] } : C.Fn).parses
#guard C.Stmt.printList forFn.body == "for (size_t i = 0; i < 3; i = i + 1) continue;\nreturn 0;\n"
#guard (Codec.decode (Codec.encode (C.Item.fn forFn)) : Option C.Item) == some (.fn forFn)

def compactFor : C.Top := .item (.fn forFn) true

#guard compactFor.print == "static int g(void) { for (size_t i = 0; i < 3; i = i + 1) continue; return 0; }\n"
#guard compactFor.items == [.fn forFn] && compactFor.syms == ["g"]
#guard compactFor.ids == (C.Top.item (.fn forFn)).ids && compactFor.refs == (C.Top.item (.fn forFn)).refs
#guard (compactFor.ren (.syms (.ofList [("g", "h")]))).print == compactFor.print.replace "g(" "h("
#guard (Codec.decode (Codec.encode compactFor) : Option C.Top) == some compactFor
#guard (C.Top.staticFn .void "h" [] [.ite (.var "x") (.block [.retVoid]) (.block [.retVoid])] (compact := true)).print ==
  "static inline void h(void) { if (x) { return; } else { return; } }\n"
#guard (C.Top.staticFn .void "h" [] [.loop true [.brk]] (compact := true)).print.contains "\n#endif\nwhile (1) { break; } }\n"
#guard let i := C.Item.fn { forFn with src := some ("file", 1) }
       (C.Top.item i true).print == i.print && i.print.contains "\n#line 1\n"

def sumFn (body : C.Stmt) : C.Fn :=
  { link := { scope := .static }, ret := .size, sym := "s", params := [(.size, "n")], locals := [],
    body := [.decl .size "acc" (.lit (.dec 0)), .forLoop [.decl .size "i" (.lit (.dec 0))] (.bin .lt (.var "i") (.var "n")) [.assign "i" (.bin .add (.var "i") (.lit (.dec 1)))] body, .ret (.var "acc")] }

def sumPlain : C.Fn := sumFn (.assign "acc" (.bin .add (.bin .add (.var "acc") (.var "i")) (.lit (.dec 1))))

def sumCont : C.Fn := sumFn (.block [.decl .size "t" (.bin .add (.var "acc") (.var "i")), .assign "acc" (.bin .add (.var "t") (.lit (.dec 1))), .cont, .assign "acc" (.lit (.dec 0))])

def sumRun (fn : C.Fn) (n : Nat) : Except C.Err Interp.OV :=
  (C.run [fn] (fun _ => none) {} {} "s" [false] [.int (UInt64.ofNat n)] 100000 1000).result

def hObs (n : Nat) : Option Interp.OV := (Interp.run cx `T.h [.int (UInt64.ofNat n)]).result.toOption

#guard sumPlain.modelled && sumCont.modelled
#guard C.modelled? [.fn sumPlain]
#guard !C.modelled? [.fn (sumFn (.call none (.fn "missing") []))]
#guard !C.modelled? [.fn { sumPlain with body := [.forLoop [] (.lit (.dec 0)) [.call none (.fn "missing") []] .cont, .ret (.lit (.dec 0))] }]
#guard !C.modelled? [.fn { sumPlain with body := [.forLoop [.call none (.fn "missing") []] (.lit (.dec 0)) [] .cont, .ret (.lit (.dec 0))] }]
#guard (sumPlain.parses && sumCont.parses)
#guard [0, 1, 5, 20].all fun n => (sumRun sumPlain n).toOption == hObs n
#guard [0, 1, 5, 20].all fun n => (sumRun sumCont n).toOption == hObs n
#guard (sumRun sumCont 4).toOption == some (.int 10)
#guard (match sumRun (sumFn .cont) 3 with | .ok (.int 0) => true | _ => false)
#guard (match sumRun (sumFn (.block [.cont, .assign "i" (.lit (.dec 0))])) 3 with | .ok (.int 0) => true | _ => false)

def atomicFn : C.Fn :=
  { link := { scope := .plain, attrs := [.weak] }, ret := .int, sym := "h", params := [(.ptr (.atomic .u32), "p")], locals := [], body := [.ret (.lit (.dec 0))] }

#guard !atomicFn.modelled
#guard (C.Ty.const (.ptr (.const .char))).spell == "const char* const"
#guard (C.Ty.const .char).spell == "const char"
#guard (C.Item.fn atomicFn).print == "__attribute__((weak)) int h(_Atomic uint32_t* p) {\nreturn 0;\n}\n"
#guard (Codec.decode (Codec.encode (C.Item.fn atomicFn)) : Option C.Item) == some (.fn atomicFn)
#guard (C.Top.structDef "s" [.atomic .u32, .arrN .u8 4] ["a", "b"]).print == "typedef struct s { _Atomic uint32_t a; uint8_t b[4]; } s;\n"
#guard (C.Top.asmProto { scope := .plain } .void "hpl_cf_f" [(.size, "n")] "f").print == "void hpl_cf_f(size_t n) __asm__(HPL_SYM(\"f\"));\n"
#guard (C.Top.ext (.const .char) "t").print == "extern const char t;\n"
#guard (C.Item.global { scope := .static, attrs := [.used] } (.const (.ptr (.const .char))) "r" (some (.addr (.var "t")))).print == "static __attribute__((used)) const char* const r = &t;\n"
#guard (C.Item.proto { scope := .static, attrs := [.noinline, .cold] } .void "c" []).print == "static __attribute__((noinline, cold)) void c(void);\n"
#guard (C.Item.proto { scope := .plain, attrs := [.weak, .noinline] } .void "w" []).print == "__attribute__((weak, noinline)) void w(void);\n"
#guard (C.Item.proto { scope := .plain, inl := .hint, attrs := [.rtAlways, .leanMalloc] } .obj "m" [(.uint, "sz")]).print == "inline HPL_RT_ALWAYS LEAN_ATTR_MALLOC lean_object* m(unsigned sz);\n"
#guard (C.Item.proto { scope := .plain, attrs := [.weak, .tkWeak, .used] } .void "t" []).print == "__attribute__((weak)) HPL_TK_W __attribute__((used)) void t(void);\n"
#guard (C.Item.proto { scope := .extern } .obj "e" [(.obj, ""), (.size, "")]).print == "extern lean_object* e(lean_object*, size_t);\n"
#guard (C.Item.proto { scope := .plain, attrs := [.rtHot] } .void "h" []).print == "HPL_RT_HOT void h(void);\n"
#guard (C.Ty.arrN (.arrN (.const (.ptr (.const .char))) 3) 2).declare "t" == "const char* const t[2][3]"
#guard (C.Ty.arrN (.fnPtr .void [.int]) 4).declare "f" == "void (*f[4])(int)"
#guard (C.Ty.arrN .u8 4).declare "b" == "uint8_t b[4]"
#guard (C.Ty.arrN .obj .closureMaxArgs).declare "b" == "lean_object* b[LEAN_CLOSURE_MAX_ARGS]"
#guard ([{ scope := .extern, attrs := [.noinline, .rtHot, .rtAlways, .leanMalloc, .tkWeak, .noreturn, .destructor, .aligned 64] }] : List C.Link).all fun l => (Codec.decode (Codec.encode l) : Option C.Link) == some l

def ifTop : C.Top := .ifs [(.and (.link .rtStart) (.link .platThreads), [.legacy "a\n"]), (.and (.not (.link .rtStart)) (.defined .linux), [.legacy "b\n"])] [.legacy "c\n"]
#guard ifTop.print == "#if defined(HPL_RT_START) && HPL_PLAT_HAS_THREADS\na\n#elif !defined(HPL_RT_START) && defined(__linux__)\nb\n#else\nc\n#endif\n"
#guard EmitC.tops (ifTop.resolve { rtStart := true, platThreads := true }) == "a\n"
#guard EmitC.tops (ifTop.resolve { rtStart := true }) == "c\n"
#guard EmitC.tops (ifTop.resolve {}) == "#ifdef __linux__\nb\n#else\nc\n#endif\n"
#guard (C.Top.guarded (.ffi "f") [.ifs [(.not (.defined (.knob .noProtos)), [.legacy "p\n"])] []]).print == "#ifndef HPL_F_f\n#define HPL_F_f\n#ifndef HPL_NO_PROTOS\np\n#endif\n#endif\n"
#guard (C.Top.ifs [(.not (.link .platThreads), [.legacy "x\n"]), (.link .threadWorkers, [.legacy "y\n"])] []).print == "#if !HPL_PLAT_HAS_THREADS\nx\n#elif defined(HPL_THREAD_WORKERS)\ny\n#endif\n"
#guard (C.Top.attrMacro .tkWeak [.weak]).print == "#define HPL_TK_W __attribute__((weak))\n"
#guard (C.Top.error "leaner: no layout for T").print == "#error \"leaner: no layout for T\"\n"
#guard (Codec.decode (Codec.encode ifTop) : Option C.Top) == some ifTop
#guard (C.Top.ifs [(.link .rtMain, [.item (.proto { scope := .plain } .void "g" [])])] []).syms == ["g"]

def macroDef : C.Top := .fnMacro .unpred (.expr (.call (.var "branch") [.var "c"]))

#guard (macroDef.ren (.syms (.ofList [("branch", "choose"), ("c", "local")]))).print == "#define HPL_UNPRED(c) choose(c)\n"
#guard macroDef.ids.contains "branch" && macroDef.syms.isEmpty
#guard (C.Top.fnMacro .stringify (.stringify "p")).print == "#define HPL_SYM3(p) #p\n"
#guard (C.Top.fnMacro .sym (.concat [C.FnMacro.expand.call [.var "__USER_LABEL_PREFIX__"], .var "s"])).print ==
  "#define HPL_SYM(s) HPL_SYM2(__USER_LABEL_PREFIX__) s\n"
#guard (C.Pp.not (.and (.defined .gnu) (.eq .byteOrder .littleEndian))).print ==
  "!(defined(__GNUC__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)"
#guard (C.Pp.not (.eq .ptrMax .u64Max)).opening == "#if UINTPTR_MAX != UINT64_MAX"

def macroTops : List C.Top :=
  EmitC.preludeTops ++ EmitC.certPrelude ++ EmitC.deferPrelude ++ EmitC.dropPrelude true ++ RtGlue.preludes (fun _ => true) ++
    (EmitC.profPrelude 3 (some (1, [], []))).1 ++ [EmitC.gmpBinary]

#guard (Codec.decode (Codec.encode macroTops) : Option (List C.Top)) == some macroTops
#guard (C.Top.leavesList macroTops).all fun
  | .legacy s _ => !(s.contains "#define" || s.contains "#if" || s.contains "#endif")
  | _ => true
#guard (C.Top.leavesList macroTops).any fun
  | .fnMacro .s2v (.value [.like .., .uninit .., .stmt (.staticAssert ..), .stmt (.call ..)] _) => true
  | _ => false

def headerItems : List C.Item :=
  let e : ExtFn := { name := `probe, kind := .cffi "probe" "hpl_probe_glue" [.val "n" .u64 false] (.val .u64 false),
                     params := [{ ty := .u64, borrow := false, erased := false }], ret := .u64 }
  let cb : Callback := { fn := `cbimpl, sym := "callback", state := none, args := [.val "n" .u64 false], ret := .val .u64 false,
                         rty := .u64, lps := e.params, lret := .u64 }
  ((EmitC.headerTops .lp64 "probe" "PROBE" [] [e] [cb]).toOption.getD []).flatMap C.Top.items

#guard ["hpl_ffi_probe", "hpl_probe_glue", "callback"].all fun x => (C.Item.fns headerItems).any (·.sym == x)
#guard (C.Item.fns headerItems).all (·.parses)
#guard ((C.Item.fns headerItems).filter (·.sym == "hpl_mem_load32")).map (fun f => f.refs.contains "__atomic_load_n") == [true, false]
#guard ["hpl_mem_acasw", "hpl_raw_cas"].all fun x =>
  (C.Item.fns headerItems).any fun f => f.sym == x && f.refs.contains "__atomic_compare_exchange_n"
#guard (C.Item.fns headerItems).any fun f => f.sym == "hpl_rt_str_report" && f.link.attrs == [.destructor]
#guard (RtGlue.protos .room ++ RtGlue.protos .bn).all fun | .item (.proto ..) _ => true | _ => false

def schedTops : List C.Top := RtGlue.preludes fun _ => true

#guard (C.Top.leavesList schedTops).all fun | .legacy .. => false | _ => true
#guard (C.Item.fns (schedTops.flatMap C.Top.items)).all (·.parses)
#guard (schedTops.flatMap C.Top.items).any fun
  | .global l .size "hpl_tk_cur_w" none => l.scope == .hidden && l.attrs == [.weak, .tls]
  | _ => false
#guard (schedTops.flatMap C.Top.items).any fun
  | .global l (.arrN .size (.num 16)) "hpl_par_pool_w" none => l.scope == .hidden && l.attrs == [.weak, .aligned 64]
  | _ => false
#guard [({}, "lean_task_spawn_core"), ({rtStart := true, platThreads := true}, "hpl_plat_thread_start"),
        ({rtStart := true}, "hpl_thr_run_work")].all fun ((cfg, sym) : C.LinkCfg × String) =>
  let fs := C.Item.fns ((C.Top.resolveList cfg schedTops).flatMap C.Top.items)
  (fs.filter (·.sym == "hpl_thr_more")).map (fun f => f.refs.contains sym) == [true]

def maintenanceTops : List C.Top := EmitC.certPrelude ++ EmitC.deferPrelude ++ EmitC.dropPrelude true

#guard (C.Item.fns (maintenanceTops.flatMap C.Top.items)).all (·.parses)
#guard (C.Top.leavesList maintenanceTops).all fun | .legacy .. => false | _ => true
#guard (C.Item.fns (maintenanceTops.flatMap C.Top.items)).any fun f =>
  f.sym == "hpl_cert_fail" && f.link.attrs == [.noreturn, .cold, .noinline]
#guard (C.Item.fns (maintenanceTops.flatMap C.Top.items)).any fun f =>
  f.sym == "hpl_drain" && ["lean_free_object", "hpl_dq_push", "hpl_dec_ref"].all f.refs.contains

#guard (C.Item.fns (maintenanceTops.flatMap C.Top.items)).any fun f =>
  f.sym == "hpl_alloc_ctor" && f.link.inl == .always && f.refs.contains "lean_inc_heartbeat"
#guard (C.Item.fns ((EmitC.dropPrelude false).flatMap C.Top.items)).isEmpty

def vectorTop : C.Top := .vector .size "words" (.var "B") (some (.var "A")) true
#guard vectorTop.ids.contains "B" && vectorTop.ids.contains "A"
#guard (vectorTop.ren (.syms (.ofList [("B", "bytes"), ("A", "align")]))).print ==
  "typedef size_t words __attribute__((vector_size(bytes), aligned(align), may_alias));\n"
#guard (C.Item.fns headerItems).any fun f => f.sym == "hpl_dec_ref" && f.link.attrs == [.leanAlways]
#guard [("hpl_copy_array", "hpl_scan_words"), ("hpl_copy_array_s", "memcpy"),
        ("hpl_array_pop", "hpl_dec"), ("hpl_array_uset_s", "hpl_ensure_exclusive_array_s")].all fun (x, y) =>
  (C.Item.fns headerItems).any fun f => f.sym == x && f.refs.contains y

def uniqueFns := (C.Item.fns headerItems).filter fun f =>
  f.sym.startsWith "hpl_u_lean_" || f.sym.startsWith "hpl_nc_lean_"

#guard uniqueFns.length == 23 && uniqueFns.all fun f =>
  !(f.refs.contains "hpl_ensure_exclusive_array" || f.refs.contains "hpl_ensure_exclusive_array_s")
#guard ["uset", "pop"].all fun op =>
  let name := "hpl_u_lean_array_" ++ op
  (uniqueFns.filter (·.sym == name)).map (·.refs.contains "hpl_dec") == [true] &&
  (uniqueFns.filter (·.sym == name ++ "_s")).map (·.refs.contains "hpl_dec") == [false]
#guard [("array", "lean_array_push"), ("byte_array", "hpl_rt_ba_room"), ("float_array", "hpl_rt_fa_room")].all fun (stem, grow) =>
  let name := "_lean_" ++ stem ++ "_push"
  (uniqueFns.filter (·.sym == "hpl_u" ++ name)).map (·.refs.contains grow) == [true] &&
  (uniqueFns.filter (·.sym == "hpl_nc" ++ name)).map (·.refs.contains grow) == [false]

#guard headerItems.any fun
  | .global l (.agg _ ["tab", "cap", "n", "depth", "gen", "first"]) "hpl_cv" none => l.scope == .static && l.attrs == [.tls]
  | _ => false
#guard [("hpl_cv_enter", ["hpl_cv"]), ("hpl_cv_leave", ["hpl_cv", "free"]),
        ("hpl_cv_get", ["hpl_cv_h", "hpl_cv"]), ("hpl_cv_put", ["hpl_cv_h", "calloc", "free"])].all fun (name, uses) =>
  (C.Item.fns headerItems).any fun f => f.sym == name && uses.all f.refs.contains

#guard ((C.Item.fns headerItems).filter (·.sym == "hpl_stack_query")).map (·.locals.length) == [0, 3, 0, 0]
#guard (C.Item.fns headerItems).any fun f =>
  f.sym == "hpl_stack_lim_init" && f.link.attrs == [.noinline, .cold] && f.refs.contains "hpl_stack_query"
#guard [({rtStart := true, platThreads := true}, true), ({rtStart := true}, false)].all fun ((cfg, threads) : C.LinkCfg × Bool) =>
  let fs := C.Item.fns ((C.Top.resolveList cfg EmitC.preludeTops).flatMap C.Top.items)
  (fs.filter (·.sym == "hpl_stack_query")).map (·.refs.contains "hpl_plat_stack_bounds") == [threads]

#guard ["hpl_lb_new", "hpl_lb_snoc", "hpl_lb_done", "hpl_lb_link", "hpl_lb_fin", "hpl_lbf_link", "hpl_lbf_fin",
        "hpl_lbf_out", "hpl_late_hole", "hpl_late_note", "hpl_late_fill"].all fun sym =>
  (C.Item.fns headerItems).any fun f => f.sym == sym && f.link.scope == .static && f.link.inl == .hint
#guard headerItems.any fun
  | .global l .obj "hpl_late_spare" none => l.attrs == [.weak, .tls]
  | _ => false
#guard (C.Item.fns headerItems).any fun f =>
  f.sym == "hpl_late_fill" && ["lean_internal_sub_rc", "hpl_dec", "hpl_dec_ref", "lean_internal_panic"].all f.refs.contains

#guard [("hpl_f64_of_bits", C.Ty.u64, C.Ty.f64), ("hpl_f32_of_bits", C.Ty.u32, C.Ty.f32)].all fun (name, word, fp) =>
  (C.Item.fns headerItems).any fun f =>
    f.sym == name && f.locals == [(.uni [word, fp] ["u", "d"], "c")] && f.ret == fp
#guard (C.Item.fns headerItems).any fun f =>
  f.sym == "hpl_fa_fill" && ["memcpy", "memset", "lean_alloc_sarray"].all f.refs.contains
#guard ["uint64", "float", "usize"].all fun suffix =>
  (C.Item.fns headerItems).any fun f =>
    f.sym == "hpl_box_reuse_" ++ suffix && ["lean_ctor_set_" ++ suffix, "hpl_dec_ref", "lean_box_" ++ suffix].all f.refs.contains

#guard ["hpl_rt_str_push_byte", "hpl_rt_str_copy"].all fun name =>
  (C.Item.fns headerItems).any fun f =>
    f.sym == name && f.refs.contains "hpl_rt_str_ck"
#guard (C.Item.fns headerItems).any fun f => f.sym == "hpl_mem_str_check" && f.refs.contains "hpl_rt_str_ck"
#guard [(Rt.Row.strPushChar, "hpl_rt_str_push_char", `HplRt.Room.strPushCharIO),
    (Rt.Row.strOfArray, "hpl_string_of_array", `HplRt.Room.strOfArrayIO),
    (Rt.Row.utf8Count, "hpl_utf8_count", `HplRt.Room.utf8CountIO)].all fun (r, sym, d) =>
  r.name == sym && r.decl? == some d && r.group? == some .room &&
    ((RtGlue.protos .room).flatMap (·.items)).any (fun | .proto _ _ s _ => s == sym | _ => false) &&
    !(C.Item.fns headerItems).any (·.sym == sym)
#guard (C.Item.fns headerItems).any fun f =>
  f.sym == "hpl_rt_nat_size_big" && f.link.attrs == [.noinline, .cold] && f.refs.contains "lean_nat_big_le"

#guard (C.Item.fns headerItems).any fun f =>
  f.sym == "hpl_str_append_range" &&
  ["lean_is_exclusive", "lean_string_capacity", "lean_string_is_marked_linear", "hpl_utf8_count", "lean_alloc_string",
   "lean_string_utf8_extract", "lean_string_append", "hpl_dec_ref", "hpl_dec"].all f.refs.contains

#guard ["add", "mul", "sub", "eq", "lt", "le"].all fun op =>
  let name := "hpl_i_" ++ op
  (C.Item.fns headerItems).any (fun f => f.sym == name && f.refs.contains (name ++ "_slow")) &&
  (C.Item.fns headerItems).any fun f => f.sym == name ++ "_slow" &&
    f.link.attrs == [.noinline, .cold] && f.refs.contains "HPL_I_SLOW"
#guard ["div", "div_exact", "mod", "ediv", "emod"].all fun op =>
  (C.Item.fns headerItems).any fun f => f.sym == "hpl_i_" ++ op &&
    ["HPL_I_BOTH", "HPL_I_SLOW", "lean_int_" ++ op, "hpl_i_of_i64"].all f.refs.contains
#guard EmitC.natFastFns.all fun (slow, fast) =>
  (C.Item.fns headerItems).any fun f => f.sym == fast && f.refs.contains slow

def drainForward (name target : Name) (made : List (Name × Made) := []) : Decl :=
  { h with name, made, body := .let 1 (.usize) false (.call target [0]) (.ret 1) }

def drainDecls : List Decl :=
  let twice : Code :=
     .let 1 (.usize) false (.call `F [0]) <|
     .let 2 (.usize) false (.call `U [1]) <| .ret 2
  [drainForward `D `W, drainForward `W `F [(`D, .hpl)],
   drainForward `F `U [(`D, .fast)],
   { h with name := `U, made := [(`F, .unpacked), (`D, .fast)], body := .ret 0 },
   drainForward `callAdapter `D, drainForward `callWorker `W,
   drainForward `callFast `F, drainForward `callUnpacked `U,
   { h with name := `callTwice, body := twice }]

def drainFns : List C.Fn :=
  let p := DeclFacts.program .lp64 {decls := drainDecls}
  C.Item.fns ((EmitC.cItems symOf p {defer := [("D", 17)]}).toOption.getD [])

#guard (drainFns.map fun f => (f.sym, (f.refs.filter (· == "hpl_drain")).size)) ==
  [("l_D", 0), ("l_W", 1), ("l_F", 0), ("l_U", 0), ("l_callAdapter", 0), ("l_callWorker", 0),
   ("l_callFast", 1), ("l_callUnpacked", 1), ("l_callTwice", 2)]

def drainSlots : List C.Fn :=
  let t := Ty.struct (.lean (.app `SlotRecord [] [])) (Layout.structRec 0 [(.obj 0, .usize), (.obj 1, .usize), (.obj 2, .usize), (.obj 3, .usize)])
  let slot : Decl.SlotPlan := {x := 0, ty := t, bind := [(1, 0)], comps := [(0, [some 1, none, none, none])], io := [(`S, 0, t)]}
  let passthrough : Decl :=
    { name := `S, internal := true, formals := [{ x := 0, tl := (.stated .anyTy t) }], ret := (.stated .anyTy t),
      body := .ret 0, facts := some {io := some 0}, made := [(`D, .fast)]}
  let body := Code.let 1 (.usize) false (.field 0 0) <|
    .let 2 ((.stated .anyTy t)) false (.call `S [0]) (.ret 2)
  let caller := {passthrough with name := `passSlot, made := [], body, facts := some {io := some 0, slot := some slot}}
  let p : Program := {decls := [passthrough, caller]}
  C.Item.fns ((EmitC.cItems symOf p {defer := [("D", 17)]}).toOption.getD [])

#guard drainSlots.any fun f =>
  f.sym == "hpl_l_passSlot___io" && f.refs.contains "hpl_drain" && f.refs.contains "hpl_l_S___io"

end CModelTest
