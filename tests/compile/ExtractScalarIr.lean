import Leaner.Annot.Expect
import Hpl.Back.ConstEval
import Hpl.Pass.Extract
import Hpl.Pass.Layout
import Hpl.Pass.Wf

open Hpl

@[expect elab]
def pre : Driver.Pre := { fexts := [], vexts := [], hexts := [], bexts := [], planar := [] }

def judge (p : Program) : Extract.Judge :=
  ConstEval.judge .empty (ConstEval.bakeCtx .empty [] pre {} p) [] pre p 64

def unary (t : Place.TL) (input : Code) : Program :=
  { entry? := some `caller, decls := [
    { name := `caller, formals := [{ x := 0, tl := t }], ret := t, body := input },
    { name := `echo, formals := [{ x := 0, tl := t }], ret := t, body := .ret 0 }] }

def unaryFacts : PassCache.Facts := { tab := [(`caller, {}), (`echo, {})] }

def check (t : Place.TL) (input want : Code) (facts : PassCache.Facts := unaryFacts) (enable := true) : Bool :=
  let p := unary t input
  let (q, _, _, _, _) := Extract.program 64 facts.index p (if enable then some (judge p) else none)
  Layout.wtProgram p && Layout.wtProgram q && (Wf.check false p).isOk && (Wf.check false q).isOk &&
    q.decls.length == 2 && reprStr q.decls.head!.body == reprStr want

def applied (t : Place.TL) (l : Lit) : Code :=
  .let 1 t false (.lit l) (.let 2 t false (.call `echo [1]) (.ret 2))

def keyOf : Ty → Ty.Lean
  | .bool => .boolTy | .u8 => .u8Ty | .u16 => .const ``UInt16 | .u32 => .u32Ty | .u64 => .u64Ty | .usize => .usizeTy
  | .f32 => .const ``Float32 | .f64 => .const ``Float
  | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => .anyTy

def literal (t : Ty) (l : Lit) : Bool :=
  let tl := Place.TL.stated (keyOf t) t
  check tl (applied tl l) (.let 2 tl false (.lit l) (.ret 2))

#guard literal .bool (.bool true)
#guard literal .u8 (.int .u8 255)
#guard literal .u16 (.int .u16 65535)
#guard literal .u32 (.int .u32 4294967295)
#guard literal .u64 (.int .u64 18446744073709551615)
#guard literal .usize (.int .usize 123)
#guard literal .f32 (.f32 0x80000000)
#guard literal .f64 (.f64 0x8000000000000000)

def refused (t : Ty) (l : Lit) : Bool :=
  let tl := Place.TL.stated (keyOf t) t
  check tl (applied tl l) (applied tl l)

def narrowWord (t : Ty) (l : Lit) : Bool :=
  let tl := Place.TL.stated (keyOf t) t
  let p := unary tl (applied tl l)
  let (q, _, _, _, _) := Extract.program 32 unaryFacts.index p (some (ConstEval.judge .empty (ConstEval.bakeCtx .empty [] pre {} p) [] pre p 32))
  Layout.wtProgram q && (Wf.check false q).isOk && q.decls.length == 2 && reprStr q.decls.head!.body == reprStr (applied tl l)

#guard narrowWord .usize (.int .usize 123)
#guard narrowWord .bool (.bool true)
#guard narrowWord .u8 (.int .u8 255)
#guard refused .f32 (.f32 0x7fc00001)
#guard refused .f64 (.f64 0x7ff8000000000001)

def echo (v : Operand) : Code := .let 5 .usize false (.call `echo [v]) (.ret 5)

def joined (k : Code) : Code := .jp 10 [(1, .usize)] {} (echo 1) k

def jump (x n : Nat) : Code := .let x .usize false (.lit (.int .usize n)) (.jmp 10 [.of x])

def branches : Code := joined (.cases 0 [(0, jump 2 3)] (some (jump 3 4)))

def loop : Code := .jp 10 [(1, .usize)] {} (.cases 0 [(0, echo 1)] (some (.jmp 10 [0]))) (jump 2 3)

def split : Code := .jp 10 [(1, .usize), (2, .usize)] {}
  (.let 5 .usize false (.call `echo [1]) (.let 6 .usize false (.arith .add 5 2) (.ret 6)))
  (.jp 11 [(3, .usize)] {} (.jmp 10 [3, 0])
    (.cases 0 [(0, .let 4 .usize false (.lit (.int .usize 37)) (.jmp 11 [4]))] (some (.ret 0))))

def reduced : Code := .jp 10 [(2, .usize)] {}
  (.let 5 .usize false (.lit (.int .usize 37)) (.let 6 .usize false (.arith .add 5 2) (.ret 6)))
  (.jp 11 [] {} (.jmp 10 [0]) (.cases 0 [(0, .jmp 11 [])] (some (.ret 0))))

#guard check .usize split reduced
#guard check .usize branches branches
#guard check .usize loop loop
#guard check .usize (echo 0) (echo 0)
#guard check .usize split split {}
#guard check .usize split split { tab := [(`caller, {}), (`echo, { present := true, noEffect := false })] }
#guard check .usize split split { unaryFacts with origins := [(`echo, `base)] }
#guard check .usize split split { tab := [(`base, { present := true })] ++ unaryFacts.tab, origins := [(`echo, `base)] }
#guard check .usize split reduced { tab := [(`base, { present := true, noEffect := true })] ++ unaryFacts.tab, origins := [(`echo, `base)] }
#guard check .usize split split (enable := false)

def initialised : Bool :=
  let p := unary .usize (.let 1 .usize false (.prim `readInit []) (echo 1))
  let p := p.withExts [{ name := `readInit, kind := .const "read_init" true, params := [], ret := .usize }]
  let facts : PassCache.Facts := { tab := (`readInit, { present := true, init := true }) :: unaryFacts.tab }
  let base := ConstEval.bakeCtx .empty [] pre facts p
  let (q, _, log, _, _) := Extract.program 64 facts.index p (some (ConstEval.judge .empty base [] pre p 64))
  Layout.wtProgram q && (Wf.check false q).isOk && q.decls.length == 2 && log.isEmpty &&
    reprStr p.decls.head!.body == reprStr q.decls.head!.body

def dynamicCapture : Bool :=
  let o := Place.TL.internal
  let body := Code.let 1 o false (.pap `worker "worker" 2 [0]) (.let 2 .usize false (.call `read [1]) (.ret 2))
  let p : Program := { decls := [
    { name := `caller, formals := [{ x := 0, tl := o }], ret := .usize, body },
    { name := `worker, formals := [{ x := 0, tl := o }, { x := 1, tl := o }], ret := o, body := .ret 0 },
    { name := `read, formals := [{ x := 0, tl := o }], ret := .usize, body := .let 1 .usize false (.lit (.int .usize 7)) (.ret 1) }] }
  let facts : PassCache.Facts := { tab := p.decls.map fun d => (d.name, {}) }
  let (q, _, log, _, _) := Extract.program 64 facts.index p (some (judge p))
  Layout.wtProgram q && (Wf.check false q).isOk && log.isEmpty && reprStr q.decls.head!.body == reprStr body

def beforeDef : Bool :=
  let p := unary .usize (.let 1 .usize false (.call `echo [2]) (.let 2 .usize false (.lit (.int .usize 7)) (.ret 1)))
  let (q, _, log, _, _) := Extract.program 64 unaryFacts.index p (some (judge p))
  !(Wf.check false p).isOk && !(Wf.check false q).isOk && log.isEmpty

def nullary : Bool :=
  let out := Code.let 1 .usize false (.lit (.int .usize 19)) (.ret 1)
  let p : Program := { entry? := some `caller, decls := [
    { name := `caller, formals := [{ x := 0, tl := .usize }], ret := .usize, body := .let 1 .usize false (.call `constant []) (.ret 1) },
    { name := `constant, formals := [], ret := .usize, body := out }] }
  let facts : PassCache.Facts := { tab := [(`caller, {}), (`constant, {})] }
  let (q, _, _, _, _) := Extract.program 64 facts.index p (some (judge p))
  Layout.wtProgram q && (Wf.check false q).isOk && reprStr q.decls.head!.body == reprStr out

#guard initialised
#guard dynamicCapture
#guard beforeDef
#guard nullary

