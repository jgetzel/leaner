import Leaner.Annot.Expect
import Hpl.Pass.Fuse.Program
import Hpl.Driver.Miss
import Hpl.Front.Rep
import Hpl.Driver.Driver.Facts
import Hpl.Sem.Interp
open Hpl Lean

@[expect elab]
def ext (n : Lean.Name) (k : ExtKind) : ExtFn := { name := n, kind := k, params := [], ret := .obj }

def exts : List ExtFn := [ext `Nat.bitwise (.lean "l_Nat_bitwise"), ext `Nat.add (.standard "lean_nat_add")]

def totalOf (n : Lean.Name) : Bool := n == `Nat.add

def tp : Std.HashSet Lean.Name := Fuse.totalPrims exts totalOf

#guard !tp.contains `Nat.bitwise && tp.contains `Nat.add
#guard !Fuse.totalExpr tp (.prim `Nat.bitwise [0, 1, 2]) && Fuse.totalExpr tp (.prim `Nat.add [1, 2])
#guard !Fuse.totalExpr {} (.prim `Nat.add [1, 2])

def unused : Code := .let 3 (.internal) false (.prim `Nat.bitwise [0, 1, 2]) <| .let 4 (.internal) false (.prim `Nat.add [1, 2]) <| .ret 1

#guard reprStr (Code.dce (fun _ e => Fuse.totalExpr tp e) unused).1 == reprStr (Code.let 3 (.internal) false (.prim `Nat.bitwise [0, 1, 2]) (.ret 1))

partial def spinP (n : Nat) : Nat := if n == 0 then 0 else spinP (n + 1)
partial def spinT {α : Type} (n : Nat) (a : α) : α := if n == 0 then a else spinT (n + 1) a

#eval show CoreM Unit from do
  let env ← getEnv
  for n in [`Nat.bitwise, `Nat.decidableBallLT, `Nat.fold, `Nat.all, `Nat.any, `Nat.repeat, `Bool.instDecidableForallOfDecidablePred] do
    if Driver.irTotal env n then throwError "irTotal {n}: true, but it applies a closure"
  for n in [`Nat.add, `Nat.decLt, `UInt64.ofNat, `Float.ofNat, `UInt64.pow, `Nat.reprFast] do
    unless Driver.irTotal env n do throwError "irTotal {n}: false, but it is first-order and total"
  unless (IR.findEnvDecl env `spinT._redArg).isSome do throwError "spinT._redArg: no such IR declaration, the check below reads nothing"
  for n in [`spinP, `spinT, `spinT._redArg] do
    if Driver.irTotal env n || (Driver.liveFact env n).total then throwError "irTotal {n}: true, but it is partial"
  if (Driver.liveFact env `Array.size).total then throwError "liveFact Array.size: total outside Fuse.totalNs"
  unless (Driver.liveFact env `Float.Model.ofScientific).total do throwError "liveFact Float.Model.ofScientific: Lean-compiled and total, but not total"

def callee : Decl := { name := `h, formals := [{ x := 0, tl := .internal, assumed := true }, { x := 5, tl := .internal }], ret := .internal, body := .ret 0 }

def caller (body : Code) : Decl := { name := `f, formals := [{ x := 0, tl := .internal }], ret := .internal, body }

def beforeRet (inc : Bool) : Code :=
  let k := Code.let 1 (.internal) false (.call `h [0, 0]) <| .let 2 (.internal) false (.lit (.nat 7)) <| .ret 1
  if inc then .inc 0 1 k else k

def tailForm (inc : Bool) : Code :=
  let k := Code.let 1 (.internal) false (.call `h [0, 0]) (.ret 1)
  if inc then .inc 0 1 k else k

#guard reprStr (Code.dce (fun _ e => Fuse.totalExpr tp e) (beforeRet false)).1 == reprStr (tailForm false)
#guard reprStr (Code.dce (fun _ e => Fuse.totalExpr tp e) (beforeRet true)).1 == reprStr (tailForm true)

def runOf (body : Code) (counted : Bool) : String :=
  let cx : Interp.Ctx := { decls := [callee, caller body].foldl (fun m d => m.insert d.name d) {}, facts := true, counted }
  let r := Interp.run cx `f [.ctor 0 [.box 1] []]
  match r.result with
  | .ok v => s!"ok {reprStr v} panics={r.panics.size} out={r.out}"
  | .error (.bug s) => s!"bug {s}"
  | .error (.refused s) => s!"refused {s}"
  | .error .fuel => "fuel"

#guard (runOf (beforeRet false) false).startsWith "ok " && runOf (beforeRet false) false == runOf (tailForm false) false
#guard (runOf (tailForm true) true).startsWith "bug facts: assumed" &&
  runOf (beforeRet true) true == runOf (tailForm true) true ++ " [x_1 in f]"

def boxWide : Code :=
  .let 1 (.u64) false (.lit (.int .u64 300)) <| .let 2 (.internal) false (.box .u8 1) <| .let 3 (.u8) false (.unbox .u8 2) <| .ret 3

def runBody (body : Code) : String :=
  let d : Decl := { name := `f, formals := [], ret := .u8, body }
  let r := Interp.run { decls := ({} : Std.HashMap Lean.Name Decl).insert `f d } `f []
  match r.result with
  | .ok v => s!"ok {reprStr v}"
  | .error (.bug s) => s!"bug {s}"
  | .error (.refused s) => s!"refused {s}"
  | .error .fuel => "fuel"

#guard runBody boxWide == "ok Hpl.Interp.OV.int 44"
#guard runBody (Fuse.unalias boxWide) == "ok Hpl.Interp.OV.int 300"
#guard runBody (Fuse.unaliasCode false boxWide) == "ok Hpl.Interp.OV.int 44"

def arrayBoxRecord (params : List Nat) : Ty :=
  .struct (.lean (.const `Container)) (Layout.structRec 0 [(.obj 0, .arr .u64)] (params := params))

def cancelledRecord (src dst : Ty) (put get : Bool) : Bool :=
  let b := Code.let 1 .internal false (.conv { src, dst := .obj, slot := put } 0) <|
    .let 2 (.stated .anyTy dst) false (.conv { src := .obj, dst, slot := get } 1) (.ret 2)
  match Fuse.unalias b with
  | .let _ _ _ _ (.ret x) => x.var == 0
  | _ => false

#guard cancelledRecord (arrayBoxRecord []) (arrayBoxRecord []) false false
#guard cancelledRecord (arrayBoxRecord [0]) (arrayBoxRecord [0]) true false
#guard !cancelledRecord (arrayBoxRecord []) (arrayBoxRecord []) true false
#guard !cancelledRecord (arrayBoxRecord []) (arrayBoxRecord [0]) false true
#guard !cancelledRecord (arrayBoxRecord [0]) (arrayBoxRecord []) false false

def aliasChain (n : Nat) : Code := (List.range n).foldr (fun i k => .let (i + 1) (.internal) false (.var (Operand.of i)) k) (.ret (Operand.of n))

#guard reprStr (Fuse.unalias (aliasChain 200)) == reprStr (Code.ret 0)

def finJmp : Decl :=
  { name := `C, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .usize }, { x := 2, tl := .usize }, { x := 3, tl := .internal }], ret := .internal,
    body := .jp 7 [(10, .internal)] {} (.ret 10) <|
      .let 4 (.u8) false (.prim `USize.decEq [1, 2]) <| .cases 4 [
        (0, .let 20 (.usize) false (.lit (.int .usize 1)) <| .let 21 (.usize) false (.prim `USize.add [1, 20]) <|
              .let 22 (.internal) false (.call `C [0, 21, 2, 3]) (.ret 22)),
        (1, .jmp 7 [3])] none }

#guard (match Fuse.consumer? {} {} true finJmp 0 with
  | .error e => e.render == "the consumer's result jumps to a join point before its test"
  | .ok _ => false)

def testPrefix (prepend : Var → Code → Code) : Bool :=
  let d (x : Var) : Decl :=
    { name := `C, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .usize }, { x := 2, tl := .usize }, { x := 3, tl := .usize }], ret := .usize,
      body := prepend x <| .let 4 (.u8) false (.prim `USize.decEq [1, 2]) <| .cases 4 [
        (0, .let 20 (.usize) false (.lit (.int .usize 1)) <| .let 21 (.usize) false (.prim `USize.add [1, 20]) <|
              .let 23 (.usize) false (.prim `USize.add [3, 20]) <| .let 24 (.usize) false (.prim `USize.add [23, 4]) <|
              .let 22 (.usize) false (.call `C [0, 21, 2, 24]) (.ret 22)),
        (1, .ret 3)] none }
  match Fuse.consumer? {} {} true (d 4) 0, Fuse.consumer? {} {} true (d 5) 0 with
  | .error e, .ok _ => e.render == "the consumer's entry test rebinds a variable"
  | _, _ => false

#guard testPrefix fun x k => .let x .u8 false (.lit .erased) k
#guard testPrefix fun x k => .let 6 .u8 false (.lit (.int .u8 7)) <| .let x .u8 false (.var 6) k

def finRet : Decl :=
  { finJmp with
    body := .jp 7 [(10, .internal)] {} (.ret 10) <|
      .let 4 (.u8) false (.prim `USize.decEq [1, 2]) <| .cases 4 [
        (0, .let 20 (.usize) false (.lit (.int .usize 1)) <| .let 21 (.usize) false (.prim `USize.add [1, 20]) <|
              .let 22 (.internal) false (.call `C [0, 21, 2, 3]) (.ret 22)),
        (1, .ret 3)] none }


def selfStep (third : Var) : Code :=
  .let 5 (.usize) false (.lit (.int .usize 1)) <| .let 6 (.usize) false (.prim `USize.add [1, 5]) <| .let 7 (.internal) false (.call `c [0, 6, 2, (Operand.of third)]) <| .ret 7

def consD (third : Var) : Decl :=
  { name := `c, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .usize }, { x := 2, tl := .usize }, { x := 3, tl := .internal }], ret := .internal, body := selfStep third }

def stepOkOf (third : Var) : Bool :=
  (Fuse.stepOk tp {} true (consD third) (Version.lets {} (selfStep third)) 0 1 2 0 1 2 (selfStep third)).toBool

#guard stepOkOf 3
#guard !stepOkOf 0

#guard
  let c : Fuse.Cons := { d := consD 0, asP := 0, iP := 1, stopP := 2, jps := [], step := selfStep 0, fin := .ret 3, reads := [] }
  match (Fuse.copy c (some (0, 9, 8)) {} {} (selfStep 0)).run { next := 100, nextJ := 100 } with
  | .ok (code, _) => code.jumps.any fun (_, xs) => xs.contains 0
  | .error _ => false

#guard
  let c : Fuse.Cons := { d := consD 3, asP := 0, iP := 1, stopP := 2, jps := [], step := .ret 3, fin := .ret 3, reads := [] }
  match (Fuse.copy c none {} {} (.jp 4 [(5, .internal)] {} (.jmp 4 [5]) (.jmp 4 [3]))).run { next := 100, nextJ := 100 } with
  | .ok (.jp j _ _ (.jmp jb _) (.jmp jk _), _) => j == 100 && jb == 100 && jk == 100
  | _ => false

def staleP : Decl :=
  { name := `P, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .jp 5 [] {} (.ret 0) <| .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .jmp 5 [] }

def freshP : Decl :=
  { staleP with
    body := .jp 5 [(6, .internal)] {} (.ret 6) <| .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .jmp 5 [2] }

def walkOf (p : Decl) : Except Fuse.Why Code := do
  let some (chain, jpAcc) := Fuse.pushChain false 0 p.body | throw (.text "chain")
  let c : Fuse.Cons := { d := finRet, asP := 0, iP := 1, stopP := 2, jps := [], step := .ret 3, fin := .ret 3, reads := [] }
  let (code, _) ← (Fuse.produce (Fuse.PCtx.ofCons p `F c chain jpAcc 0) {} 0 [100] p.body).run { next := 100, nextJ := 100 }
  return code

#guard (match walkOf staleP with | .error e => e.render == "a join point returns an older array" | .ok _ => false)
#guard (match walkOf freshP with | .ok _ => true | .error _ => false)

def rebindP : Decl :=
  { staleP with
    body := .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .let 2 (.internal) false (.prim `Array.mkEmpty [1, 1]) <|
      .let 3 (.internal) false (.prim `Array.push [1, 2, 1]) <| .ret 3 }

def shadowP : Decl :=
  { staleP with
    body := .jp 5 [(0, .internal)] {} (.ret 0) <| .let 9 (.internal) false (.prim `Array.mkEmpty [1, 1]) <|
      .let 10 (.internal) false (.prim `Array.push [1, 9, 1]) <| .jmp 5 [10] }

#guard (match walkOf rebindP with | .error e => e.render == "the producer's push result is not in its chain" | .ok _ => false)

def rebindAccP : Decl :=
  { staleP with
    body := .let 0 (.internal) false (.prim `Array.mkEmpty [1, 1]) <| .let 3 (.internal) false (.prim `Array.push [1, 0, 1]) <| .ret 3 }

#guard (match walkOf rebindAccP with | .error e => e.render == "the producer rebinds its array" | .ok _ => false)
#guard (match walkOf shadowP with | .error e => e.render == "a join point's parameter shadows the producer's array" | .ok _ => false)

def pushRebindP : Decl :=
  { staleP with
    body := .jp 10 [] {} (.ret 0) <| .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <|
      .let 0 (.internal) false (.prim `Array.push [1, 2, 1]) <| .jmp 10 [] }

def pushFreshP : Decl :=
  { staleP with
    body := .jp 10 [] {} (.ret 0) <| .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <|
      .let 3 (.internal) false (.prim `Array.push [1, 2, 1]) <| .ret 3 }

#guard (match walkOf pushRebindP with | .error e => e.render == "the producer's push rebinds an array a join point reads" | .ok _ => false)
#guard (match walkOf pushFreshP with | .ok _ => true | .error _ => false)

def walkJ (p : Decl) (jpAcc : Std.HashMap JoinId Nat) : Except Fuse.Why Code := do
  let c : Fuse.Cons := { d := finRet, asP := 0, iP := 1, stopP := 2, jps := [], step := .ret 3, fin := .ret 3, reads := [] }
  let (code, _) ← (Fuse.produce (Fuse.PCtx.ofCons p `F c (Std.HashSet.ofList [0, 2, 5]) jpAcc 0) {} 0 [100] p.body).run
    { next := 100, nextJ := 100 }
  return code

def jpOuterP : Decl :=
  { staleP with
    body := .jp 10 [] {} (.ret 0) <| .jp 11 [(0, .internal)] {} (.jmp 10 []) <| .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <|
      .jmp 11 [2] }

def jpFreshP : Decl :=
  { staleP with
    body := .jp 10 [] {} (.ret 0) <| .jp 11 [(5, .internal)] {} (.ret 5) <| .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <|
      .jmp 11 [2] }

#guard (match walkJ jpOuterP (Std.HashMap.ofList [(11, 0)]) with
  | .error e => e.render == "a join point's accumulator parameter takes the name of an array an outer join point reads"
  | .ok _ => false)
#guard (match walkJ jpFreshP (Std.HashMap.ofList [(11, 0)]) with | .ok _ => true | .error _ => false)

def pushChainP : Decl :=
  { name := `P, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }, { x := 4, tl := .usize }], ret := .internal,
    body := .cases 4 [
      (0, .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .let 3 (.usize) false (.prim `Array.usize [1, 2]) <|
        .let 8 (.internal) false (.prim `Array.push [1, 2, 3]) <| .ret 8),
      (1, .let 2 (.internal) false (.prim `Array.mkEmpty [1, 1]) <| .let 7 (.internal) false (.prim `Array.push [1, 0, 1]) <| .ret 7)] none }

def pushChainFreshP : Decl :=
  { pushChainP with
    body := .cases 4 [
      (0, .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .let 8 (.internal) false (.prim `Array.push [1, 2, 1]) <| .ret 8),
      (1, .let 9 (.internal) false (.prim `Array.mkEmpty [1, 1]) <| .let 7 (.internal) false (.prim `Array.push [1, 0, 1]) <| .ret 7)] none }

def jpChainP : Decl :=
  { pushChainP with
    body := .cases 4 [
      (0, .jp 10 [(5, .internal)] {} (.let 3 (.usize) false (.prim `Array.usize [1, 5]) <| .let 8 (.internal) false (.prim `Array.push [1, 5, 3]) <| .ret 8) <|
          .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .jmp 10 [2]),
      (1, .jp 10 [(6, .internal)] {} (.ret 6) <| .jmp 10 [0])] none }

def jpChainFreshP : Decl :=
  { pushChainP with
    body := .cases 4 [
      (0, .jp 10 [(5, .internal)] {} (.ret 5) <| .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .jmp 10 [2]),
      (1, .jp 11 [(6, .internal)] {} (.ret 6) <| .jmp 11 [0])] none }

#guard (match walkOf pushChainP with | .error e => e.render == "the producer's push result is not in its chain" | .ok _ => false)
#guard (match walkOf pushChainFreshP with | .ok _ => true | .error _ => false)
#guard (match walkOf jpChainP with | .error e => e.render == "a join point's accumulator parameter is not in the chain" | .ok _ => false)
#guard (match walkOf jpChainFreshP with | .ok _ => true | .error _ => false)

def pushSelfP : Decl :=
  { pushChainP with
    body := .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .let 8 (.internal) false (.prim `Array.push [1, 2, 2]) <| .ret 8 }

#guard (match walkOf pushSelfP with | .error e => e.render == "the producer pushes its array as an element" | .ok _ => false)

def dupP : Decl :=
  { name := `P, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }, { x := 0, tl := .internal }], ret := .internal,
    body := .let 2 (.internal) false (.prim `Array.push [1, 0, 1]) <| .ret 2 }

def dupC : Fuse.Cons :=
  { d := finRet, asP := 0, iP := 1, stopP := 2, jps := [], step := .ret 3, fin := .ret 3, reads := [] }

#guard (match Fuse.fuse dupP [10, 11, 12] {} {} dupC `F (accAt := some 0) with
  | .error e => e.render == "another parameter of the producer has the accumulator's name"
  | .ok _ => false)


def gP (nilRet : Var := 3) : Decl :=
  { name := `P, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .let 2 (.u8) false (.prim `Nat.decLt [0, 1]) <| .cases 2 [(0, .let 3 (.internal) false (.ctor 0 0 0 0 []) (.ret (Operand.of nilRet))),
      (1, .let 4 (.internal) false (.lit (.nat 1)) <| .let 5 (.internal) false (.prim `Nat.add [0, 4]) <| .let 6 (.internal) false (.call `P [5, 1]) <|
        .let 7 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 6)]) (.ret 7))] none }

def gS (pre : Code → Code := id) (k : Var → Code := fun r => .let 5 (.internal) false (.prim `Nat.add [2, (Operand.of r)]) (.ret 5)) : Decl :=
  { name := `S, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .cases 0 [(0, .let 1 (.internal) false (.lit (.nat 0)) (.ret 1)),
      (1, .let 2 (.internal) false (.proj (.obj 0) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <| pre (.let 4 (.internal) false (.call `S [3]) (k 4)))] none }

def gF (body : Code) : Decl := { name := `f, formals := [{ x := 0, tl := .internal }], ret := .internal, body }

def site : Code := .let 1 (.internal) false (.lit (.nat 0)) <| .let 2 (.internal) false (.call `P [1, 0]) <| .let 3 (.internal) false (.call `S [2]) (.ret 3)

def outcomes (es : Array Fuse.Event) : Array Fuse.Outcome :=
  es.filterMap fun
    | .site s => if s.caller == `f then some s.outcome else none
    | _ => none

def keptWhy (os : Array Fuse.Outcome) : Option String :=
  os.findSome? fun | .kept w => some w.render | _ => none

def recsOf (ds : List Decl) : Array Fuse.Outcome :=
  outcomes (Fuse.program true { decls := ds } exts (total := totalOf)).2.1
def fusedF (ds : List Decl) : Bool := (recsOf ds).any (fun o => o matches .fused ..)
def keptF (ds : List Decl) : Option String := keptWhy (recsOf ds)

#guard fusedF [gP, gS, gF site]
#guard keptF [gP, gS, gF (.let 1 (.internal) false (.lit (.nat 0)) <| .let 2 (.internal) false (.call `P [1, 0]) <| .let 3 (.internal) false (.call `S [2]) <|
    .let 4 (.internal) false (.call `S [2]) <| .let 5 (.internal) false (.prim `Nat.add [3, 4]) (.ret 5))] == some "the list is used otherwise than as the consumer's input"
#guard keptF [gP, gS (fun c => .let 9 (.internal) false (.prim `Nat.bitwise [2, 2, 2]) c), gF site] == some "the consumer's step may have an effect (Nat.bitwise), and so may the producer"
#guard fusedF [gP, gS (k := fun r => .let 9 (.internal) false (.prim `Nat.bitwise [2, (Operand.of r), 2]) (.ret 9)), gF site]
#guard keptF [gP, gS (fun c => .let 9 (.internal) false (.prim `Nat.add [2, 2]) (.cases 9 [(0, .ret 2), (1, c)] none)), gF site]
  == some "the consumer's step returns (early exit) and the producer may panic or not terminate"
#guard !fusedF [gP, gS, { gF .unreachable with name := `g, body := .ret 0 }, gF (.let 1 (.internal) false (.lit (.nat 0)) <| .let 2 (.internal) false (.call `P [1, 0]) <|
    .let 8 (.internal) false (.call `g [0]) <| .let 3 (.internal) false (.call `S [2]) (.ret 3))]
#guard keptF [gP, gS (k := fun r => .let 6 (.internal) false (.call `S [3]) <| .let 5 (.internal) false (.prim `Nat.add [(Operand.of r), 6]) (.ret 5)), gF site] == some "the consumer passes the tail twice"
#guard keptF [gP, gS (k := fun _ => .ret 3), gF site] == some "the consumer returns the list"
#guard keptF [gP (nilRet := 1), gS, gF site] == some (Fuse.Why.threeWays .noList .noArray .returnsOther).render
#guard keptF [gP, { gS with formals := [{ x := 0, tl := .internal }, { x := 9, tl := (.stated .lbFrameTy lbTy) }], body := .cases 0 [(0, .let 1 (.internal) false (.lit (.nat 0)) (.ret 1)),
      (1, .let 2 (.internal) false (.proj (.obj 0) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.call `S [3, 9]) (.ret 4))] none },
    gF (.let 9 ((.stated .lbFrameTy lbTy)) false (.op (.lb .new) []) <| .let 1 (.internal) false (.lit (.nat 0)) <| .let 2 (.internal) false (.call `P [1, 0]) <|
      .let 3 (.internal) false (.call `S [2, 9]) (.ret 3))] == some Fuse.Why.builder.render


def extsR : List ExtFn := exts ++ [ext `Nat.sub (.standard "lean_nat_sub"), ext `Nat.decEq (.standard "lean_nat_dec_eq")]
def totalR (n : Lean.Name) : Bool := [`Nat.add, `Nat.sub, `Nat.decEq].contains n

def rP (pre : Code → Code := id) (one : Nat := 1) (el : Code → Code := id) (hd : Var := 5) (t : Option Var := none) : Decl :=
  { name := `P, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }] ++ (if t.isSome then [{ x := 8, tl := .internal }] else []), ret := .internal,
    body := pre <| .let 2 (.internal) false (.lit (.nat 0)) <| .let 3 (.u8) false (.prim `Nat.decEq [0, 2]) <| .cases 3 [(1, .ret 1),
      (0, .let 4 (.internal) false (.lit (.nat one)) <| .let 5 (.internal) false (.prim `Nat.sub [0, 4]) <| el <| .let 6 (.internal) false (.ctor 1 2 0 0 [(.obj 0, (Operand.of hd)), (.obj 1, 1)]) <|
        .let 7 (.internal) false (.call `P ([5, 6] ++ t.toList.map Operand.of)) (.ret 7))] none }

def rL : Decl :=
  { name := `L, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .cases 0 [(0, .ret 1), (1, .let 2 (.internal) false (.proj (.obj 0) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <|
      .let 4 (.internal) false (.prim `Nat.add [1, 2]) <| .let 5 (.internal) false (.call `L [3, 4]) (.ret 5))] none }

def rSite (onto : Bool := false) (t : Bool := false) : Decl :=
  gF <| .let 1 (.internal) false (.ctor 0 0 0 0 []) <| .let 5 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 1)]) <|
    .let 2 (.internal) false (.call `P ([0, if onto then 5 else 1] ++ (if t then [0] else []))) <| .let 3 (.internal) false (.lit (.nat 0)) <|
      .let 4 (.internal) false (.call `L [2, 3]) (.ret 4)

def recsR (ds : List Decl) : Array Fuse.Outcome :=
  outcomes (Fuse.program true { decls := ds } extsR (total := totalR)).2.1
def fusedR (ds : List Decl) : Bool := (recsR ds).any (fun o => o matches .fused ..)
def keptR (ds : List Decl) : Option String := keptWhy (recsR ds)

#guard fusedR [rP, rL, rSite]
#guard fusedR [rP (el := .let 9 (.internal) false (.prim `Nat.add [5, 0])) (hd := 9), rL, rSite]
#guard keptR [rP (one := 2), rL, rSite] == some "rule R: the counter is not stepped down by 1"
#guard keptR [rP (el := .let 9 (.internal) false (.prim `Nat.add [8, 4])) (t := some 9), rL, rSite (t := true)] == some "rule R: the backward counter changes another parameter"
#guard keptR [rP (el := .let 9 (.internal) false (.prim `Nat.bitwise [5, 5, 5])) (hd := 9), rL, rSite]
  == some "rule R: the backward counter's step may have an effect, which would run in the other order"
#guard keptR [rP (el := .let 9 (.internal) false (.proj (.obj 0) 1)) (hd := 9), rL, rSite] == some "rule R: the backward counter reads its list"
#guard keptR [rP (pre := .let 9 (.internal) false (.prim `Nat.add [0, 0])), rL, rSite] == some "rule R: the backward counter reads its counter before its test"
#guard keptR [rP, rL, rSite (onto := true)] == some "rule R: the backward counter starts from a list that is not empty"
#guard (Counter.shape? (· == `P) rP).map (fun s => (s.nP, s.accP)) == some (0, 1)
#guard (Counter.shape? (· == `P) rL).isNone


def extsZ : List ExtFn := extsR ++ [ext `Nat.decLt (.standard "lean_nat_dec_lt"), ext `Nat.mul (.standard "lean_nat_mul")]
def totalZ (n : Lean.Name) : Bool := [`Nat.add, `Nat.sub, `Nat.decEq, `Nat.decLt, `Nat.mul].contains n

def zP (skip : Bool := false) : Decl :=
  let cell : Code := .let 6 (.internal) false (.call `P [5, 1]) <| .let 7 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 6)]) (.ret 7)
  { name := `P, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .let 2 (.u8) false (.prim `Nat.decLt [0, 1]) <| .cases 2 [(0, .let 3 (.internal) false (.ctor 0 0 0 0 []) (.ret 3)),
      (1, .let 4 (.internal) false (.lit (.nat 1)) <| .let 5 (.internal) false (.prim `Nat.add [0, 4]) <|
        if skip then .let 8 (.internal) false (.lit (.nat 3)) <| .let 9 (.u8) false (.prim `Nat.decEq [0, 8]) <|
          .cases 9 [(1, .let 10 (.internal) false (.call `P [5, 1]) (.ret 10)), (0, cell)] none
        else cell)] none }

def zD (nilA : Code := .let 2 (.internal) false (.lit (.nat 0)) (.ret 2)) : Decl :=
  { name := `D, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .cases 0 [(1, .let 3 (.internal) false (.proj (.obj 0) 0) <| .let 4 (.internal) false (.proj (.obj 1) 0) <|
      .cases 1 [(1, .let 6 (.internal) false (.proj (.obj 0) 1) <| .let 7 (.internal) false (.proj (.obj 1) 1) <| .let 8 (.internal) false (.prim `Nat.mul [3, 6]) <|
        .let 9 (.internal) false (.call `D [4, 7]) <| .let 10 (.internal) false (.prim `Nat.add [8, 9]) (.ret 10))] (some (.let 5 (.internal) false (.lit (.nat 0)) (.ret 5))))]
      (some nilA) }

def zSite : Decl :=
  { name := `f, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .let 2 (.internal) false (.lit (.nat 0)) <| .let 3 (.internal) false (.call `P [2, 1]) <| .let 4 (.internal) false (.call `D [0, 3]) (.ret 4) }

def recsZ (ds : List Decl) (div : Lean.Name → Bool := fun _ => true) : Array Fuse.Outcome :=
  outcomes (Fuse.program true { decls := ds } extsZ (div := fun d => div d.name) (total := totalZ)).2.1
def fusedZ (ds : List Decl) (div : Lean.Name → Bool := fun _ => true) : Bool := (recsZ ds div).any (fun o => o matches .fused ..)
def keptZ (ds : List Decl) (div : Lean.Name → Bool := fun _ => true) : Option String :=
  keptWhy (recsZ ds div)

def trustP (n : Lean.Name) : Bool := n != `P

#guard fusedZ [zP, zD, zSite] trustP
#guard keptZ [zP, zD, zSite] == some "rule Z: the pulled producer may panic or not terminate, and its steps after the consumer stops would not run"
#guard (keptZ [zP (skip := true), zD, zSite] trustP).any (·.endsWith "guarded: rule Z: the pulled producer skips (a path calls itself without an element)")
#guard (keptZ [zP, zD (nilA := .ret 1), zSite] trustP).any (·.endsWith "guarded: rule Z: the consumer returns the pulled list")

def foldrConv : Lean.Name := (Prim.nameOf? (.conv .nat .usize)).getD .anonymous

def foldrPush : Decl :=
  { name := `toArr, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .cases 0 [
      (0, .ret 1),
      (1, .let 2 (.internal) false (.proj (.obj 0) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <|
            .let 6 (.internal) false (.lit .erased) <| .let 4 (.internal) false (.prim `Array.push [6, 1, 2]) <|
            .let 5 (.internal) false (.call `toArr [3, 4]) (.ret 5))] none }

def foldrBack : Decl :=
  { name := `fold, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .usize }, { x := 2, tl := .usize }, { x := 3, tl := .internal }], ret := .internal,
    body := .let 4 (.u8) false (.prim `USize.decEq [1, 2]) <| .cases 4 [
      (0, .let 5 (.usize) false (.lit (.int .usize 1)) <| .let 6 (.usize) false (.prim `USize.sub [1, 5]) <|
            .let 8 (.internal) false (.lit .erased) <| .let 7 (.internal) false (.prim `Array.uget [8, 0, 6]) <|
            .let 10 (.internal) false (.prim `Nat.add [3, 7]) <| .let 11 (.internal) false (.call `fold [0, 6, 2, 10]) (.ret 11)),
      (1, .ret 3)] none }

def foldrSite (extra : Code → Code) : Decl :=
  { name := `site, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .let 2 (.internal) false (.lit .erased) <| .let 3 (.internal) false (.prim `Array.mkEmpty [2]) <|
      .let 4 (.internal) false (.call `toArr [0, 3]) <| .let 5 (.internal) false (.prim `Array.size [2, 4]) <|
      .let 6 (.internal) false (.lit (.nat 0)) <| .let 7 (.u8) false (.prim `Nat.decLt [6, 5]) <| .cases 7 [
        (0, .ret 1),
        (1, .let 8 (.usize) false (.prim foldrConv [5]) <| .let 9 (.usize) false (.lit (.int .usize 0)) <| extra <|
              .let 10 (.internal) false (.call `fold [4, 8, 9, 1]) (.ret 10))] none }

def foldrOut (extra : Code → Code) : Program × Array Fuse.Event :=
  Fuse.Foldr.program 64 [ext foldrConv (.standard "lean_usize_of_nat"), ext `Nat.decLt (.standard "lean_nat_dec_lt")] (fun n => n == foldrConv || n == `Nat.decLt) { decls := [foldrPush, foldrBack, foldrSite extra] }

def foldrFires (extra : Code → Code) : Nat := (foldrOut extra).2.size

def usesOf (v : Var) : Code → Nat
  | .let _ _ _ e k => ((Expr.vars e).filter (· == v)).length + usesOf v k
  | .cases s _ _ => if s.var == v then 1 else 0
  | _ => catchall% 0

def listUses (extra : Code → Code) : Nat :=
  (((foldrOut extra).1.decls.find? (·.name == `site)).map (usesOf 0 ·.body)).getD 0

#guard foldrConv != .anonymous
#guard foldrFires id == 1
#guard foldrFires (.let 12 (.internal) false (.lit (.nat 3))) == 1
#guard foldrFires (.let 12 (.internal) false (.call `spinP [1])) == 0
#guard foldrFires (.let 12 (.internal) false (.prim `Nat.bitwise [2, 1, 1])) == 0
#guard listUses id == 1

def boundedBack : Decl :=
  { foldrBack with
    body := .let 4 (.u8) false (.prim `USize.decEq [1, 2]) <| .cases 4 [
      (0, .let 5 (.usize) false (.lit (.int .usize 1)) <| .let 6 (.usize) false (.prim `USize.sub [1, 5]) <|
            .let 8 (.internal) false (.lit .erased) <| .let 7 (.internal) false (.prim `Array.uget [8, 0, 6]) <|
            .let 10 (.internal) false (.prim `Nat.sub [3, 7]) <| .let 11 (.internal) false (.call `fold [0, 6, 2, 10]) (.ret 11)),
      (1, .ret 3)] none }

def boundedOut (extra : Code → Code) : Program × Array Fuse.Event :=
  Fuse.Foldr.program 64 [ext foldrConv (.standard "lean_usize_of_nat")] (· == foldrConv) { decls := [foldrPush, boundedBack, foldrSite extra] }

def boundedFires (extra : Code → Code) : Bool :=
  match (boundedOut extra).2.toList with
  | [.bounded ..] => true
  | _ => false

#guard boundedFires id
#guard !boundedFires (.let 12 (.internal) false (.call `spinP [1]))
#guard !boundedFires (.let 12 (.internal) false (.prim `Nat.bitwise [2, 1, 1]))
#guard (boundedOut id).1.decls.any (·.name == `fold._hpl_bounded)
#guard (boundedOut id).1.decls.any fun d => (Version.lets {} d.body).fold (init := false) fun b _ e => b || e matches .op (.fuse .stackLow) []

#guard match Fuse.Foldr.litOf {(0, (.u8, .lit (.int .u8 255))), (1, (.stated (.const ``Int8) .u8, .var 0))} 1 with
  | some (1, t, .int .u8 255) => t.key == .const ``Int8 && t.lay == .u8
  | _ => false

namespace WorkerCaptures

def scalar := Ty.Lean.const ``Float

def a (k : Ty.Lean) : Place.TL := .stated k .obj

def loop (n g : Lean.Name) (source : Ty.Lean) : Decl :=
  let plan : Conversion := ⟨⟨source, .obj⟩, ⟨scalar, .f64⟩, .arg `consume 0, .unbox, none⟩
  { name := n, formals := [{ x := 0, tl := a .anyTy }, { x := 1, tl := a (.listOf .anyTy) }], ret := a .natTy
    body := .let 2 (Place.TL.stated scalar .f64) false (.conv (.ofPlan plan) 0) <|
      .let 3 (a .natTy) false (.call g [0, 1]) (.ret 3) }

def site (k : Ty.Lean) : Decl :=
  { name := `site, formals := [{ x := 0, tl := a scalar }, { x := 1, tl := a (.listOf scalar) }, { x := 2, tl := a k }], ret := a .natTy
    body := .let 3 (a .natTy) false (.call `left [0, 1]) <|
      .let 4 (a .natTy) false (.call `right [2, 1]) (.ret 4) }

def workers := #[loop `left `right scalar, loop `right `left .anyTy]

#guard (Fuse.captureKeys (site scalar) workers).all fun d =>
  let events := Rep.events (.of { decls := [d] }) d
  d.keySig.1 == [scalar, .listOf scalar] && events.length == 1 &&
    events.all fun e => !e.stale && e.plan.src.key == scalar && e.plan.edge == .arg `consume 0

#guard [Ty.Lean.u64Ty, .anyTy, .var 0].all fun k =>
  (Fuse.captureKeys (site k) workers).all fun d => d.keySig.1 == [.anyTy, .listOf scalar]

def tree (x y : Ty.Lean) : Ty.Lean := .app `Tree [] [x, y]

def recursiveField (fields : List Ty.Lean) (owner : Operand := 0) (tail : Operand := 2)
    (cast := false) : List Ty.Lean :=
  let openKey := tree .anyTy .anyTy
  let d : Ty.Data := { head := `Tree, arity := 2, ctors := fields.map fun k => [(.obj 0, k)] }
  let worker : Decl :=
    { name := `walk, formals := [{ x := 0, tl := a openKey }], ret := a .natTy
      body := .let 1 (a openKey) false (.proj (.obj 0) owner) <|
        .let 2 (a openKey) cast (.proj (.obj 0) 1) <|
        .let 3 (a .natTy) false (.call `walk [tail]) (.ret 3) }
  let caller : Decl :=
    { name := `start, formals := [{ x := 0, tl := a (tree .u64Ty scalar) }], ret := a .natTy
      body := .let 1 (a .natTy) false (.call `walk [0]) (.ret 1) }
  (Fuse.captureKeys caller #[worker] (Thunk.mk fun _ => Ty.Data.index [d]))[0]!.keySig.1

def self := tree (.var 0) (.var 1)
def swapped := tree (.var 1) (.var 0)

#guard recursiveField [self, self] == [tree .u64Ty scalar]
#guard recursiveField [self, swapped] == [tree .anyTy .anyTy]
#guard recursiveField [swapped] == [tree .anyTy .anyTy]
#guard recursiveField [] == [tree .anyTy .anyTy]
#guard recursiveField [self] ⟨0, some .any⟩ == [tree .anyTy .anyTy]
#guard recursiveField [self] 0 ⟨2, some .any⟩ == [tree .anyTy .anyTy]
#guard recursiveField [self] 0 2 true == [tree .anyTy .anyTy]

end WorkerCaptures
