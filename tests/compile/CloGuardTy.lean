import Leaner.Annot.Expect
import Hpl.Pass.Unbox.Program
import Hpl.Pass.Closure
open Hpl

private def arrayWord : Ty.Lean := .app ``Array [] [.u64Ty]
private def boxedWord := Place.TL.stated .u64Ty .obj
private def boxedArray := Place.TL.stated arrayWord .obj
private def boxedInt := Place.TL.stated (.const ``Int) .obj
private def callable (a b : Ty.Lean) := Place.TL.stated (.arrow a b) .obj

def cand : Decl := { name := `cand, formals := [{ x := 0, tl := .stated .u64Ty .u64 }, { x := 1, tl := .stated .u64Ty .u64 }], ret := .stated .u64Ty .u64, body := .ret 0 }

def icand : Decl := { name := `icand, formals := [{ x := 0, tl := (boxedInt.setWant (some .int)) }], ret := boxedInt, body := .ret 0 }

def useArr : Decl :=
  { name := `useArr, formals := [{ x := 0, tl := callable arrayWord .u64Ty }, { x := 1, tl := (boxedArray.setWant (some (.arr .u64))) }], ret := boxedWord
    body := .let 2 (.stated .boolTy .bool) false (.op (.clo (.test (.decl `cand "l_cand___boxed" 3) 1)) [0]) <| .cases 2 [
      (0, .let 3 boxedWord false (.ap 0 [1]) (.ret 3)),
      (1, .let 4 boxedWord false (.op (.clo (.get 0)) [0]) <| .let 5 (.stated .u64Ty .u64) false (.unbox .u64 4) <| .let 6 (.stated .u64Ty .u64) false (.unbox .u64 1) <|
          .let 7 (.stated .u64Ty .u64) false (.call `cand [5, 6]) <| .let 8 boxedWord false (.box .u64 7) (.ret 8))] none }

def useAlias : Decl :=
  { useArr with
    name := `useAlias, ret := .u64
    body := .let 2 .bool false (.op (.clo (.test (.decl `cand "l_cand___boxed" 3) 1)) [0]) <| .let 3 .bool false (.var 2) <| .cases 3 [
      (0, .let 4 boxedWord false (.ap 0 [1]) <| .let 5 .u64 false (.unbox .u64 4) (.ret 5)),
      (1, .let 6 boxedWord false (.op (.clo (.get 0)) [0]) <| .let 7 .u64 false (.unbox .u64 6) <|
          .let 8 .u64 false (.unbox .u64 1) <| .let 9 .u64 false (.call `cand [7, 8]) (.ret 9))] none }

def useU : Decl :=
  { name := `useU, formals := [{ x := 0, tl := callable .u64Ty (.const ``Int) }, { x := 1, tl := (boxedWord.setWant (some .u64)) }], ret := boxedInt
    body := .let 2 (.stated .boolTy .bool) false (.op (.clo (.test (.decl `icand "l_icand" 1) 0)) [0]) <| .cases 2 [
      (0, .let 3 boxedInt false (.ap 0 [1]) (.ret 3)),
      (1, .let 4 boxedInt false (.call `icand [1]) (.ret 4))] none }

def acand : Decl := { name := `acand, formals := [{ x := 0, tl := (boxedArray.setWant (some (.arr .u64))) }], ret := boxedArray, body := .ret 0 }

def useOk : Decl :=
  { name := `useOk, formals := [{ x := 0, tl := callable arrayWord arrayWord }, { x := 1, tl := (boxedArray.setWant (some (.arr .u64))) }], ret := boxedArray
    body := .let 2 (.stated .boolTy .bool) false (.op (.clo (.test (.decl `acand "l_acand" 1) 0)) [0]) <| .cases 2 [
      (0, .let 3 boxedArray false (.ap 0 [1]) (.ret 3)),
      (1, .let 4 boxedArray false (.call `acand [1]) (.ret 4))] none }

def bad : Decl :=
  { name := `bad, formals := [{ x := 0, tl := (boxedArray.setWant (some (.arr .u64))) }], ret := .stated .u64Ty .u64, body := .let 1 (.stated .u64Ty .u64) false (.unbox .u64 0) (.ret 1) }

def prog (ds : List Decl) : Program := { decls := ds }

partial def tests (gs : List (Var × Lean.Name)) : Code → List Lean.Name
  | .let x _ _ e k =>
    let gs := if let .op (.clo (.test t k)) _ := e then (x, cloIsName t.tested k) :: gs else gs
    (if let .call f _ := e then [f] else []) ++ tests gs k
  | .inc _ _ k | .dec _ k => tests gs k
  | .jp _ _ _ b k => tests gs b ++ tests gs k
  | .cases x alts d => (gs.lookup x.var).toList ++ alts.flatMap (tests gs ·.2) ++ ((d.map (tests gs)).getD [])
  | .jmp .. | .ret _ | .unreachable => []

def unboxed (ds : List Decl) : Except String (List (Lean.Name × List Lean.Name)) := do
  let (q, _) ← (Unbox.lowerOnce (prog ds) Target.host.bits (Lower.Table.of Target.host.layout {} (prog ds)) (fun _ => true) false false).mapError (·.text)
  return q.decls.map fun d => (d.name, tests [] d.body)

def after (ds : List Decl) (f : Lean.Name) : String :=
  match unboxed ds with
  | .ok r => toString (r.filter fun (n, _) => n == f || n.getPrefix == f)
  | .error e => e

#eval after [cand, useArr] `useArr
#guard match unboxed [cand, useArr] with
  | .ok r => r.all fun (n, ts) => n == `cand || !(ts.contains (cloIsName `cand 1) || ts.contains `cand)
  | .error _ => false
#guard match unboxed [cand, useAlias] with
  | .ok r => r.lookup `useAlias == some [] && r.lookup `useAlias._hpl == some []
  | .error _ => false
#eval after [icand, useU] `useU
#guard match unboxed [icand, useU] with
  | .ok r => r.all fun (n, ts) => n == `icand || !(ts.contains (cloIsName `icand 0) || ts.contains `icand)
  | .error _ => false
#eval after [acand, useOk] `useOk
#guard match unboxed [acand, useOk] with
  | .ok r => (r.lookup `useOk._hpl).any fun ts => ts.contains (cloIsName `acand 0) && ts.any (·.getPrefix == `acand)
  | .error _ => false
#guard match unboxed [bad] with
  | .error e => (e.splitOn "internal: unbox UInt64 of a Array (UInt64)").length > 1
  | .ok _ => false

#guard !Closure.fits useArr.wants cand 1 3 [1]
#guard Closure.fits useArr.wants cand 1 3 [3]

@[expect elab] def guardTyDone : Nat := 0

namespace LeanForward

def result (d : Decl) (flat := false) : Option (Decl × List Decl) := do
  let p := (prog [acand, d]).withExts [flatCallExt 0 [.obj] [.arr .u64] .obj .obj]
  let a := Unbox.attemptEnv p 64 (fun _ => true) (if flat then {d.name} else {})
  let (w, _) ← (a.worker d).toOption
  let (entries, _) ← (a.forLean d w).toOption
  return (w, entries)

def guarded (entry : Decl) : Bool :=
  match entry.body with
  | .let _ _ _ (.op (.clo (.test ..)) _) (.cases _ [(0, slow), (1, fast)] none) =>
    !Unbox.deepConversion {} slow && slow.any (· matches .let _ _ _ (.ap ..) _) &&
      Unbox.deepConversion {} fast && fast.any (· matches .let _ _ _ (.call ..) _)
  | _ => false

def pad (d : Decl) : Decl :=
  { d with body := (List.range 65).foldr (fun i k => .let (i+10) .bool false (.lit (.bool false)) k) d.body }

#guard [useOk, pad useOk].all fun d => match result d with
  | some (w, [entry]) => guarded entry && w.params.map (·.2.lay) == [.obj, .arr .u64] &&
    (tests [] w.body).contains (cloIsName `acand 0)
  | _ => false

def projected : Decl :=
  { name := `projected, formals := [{ x := 0, tl := callable arrayWord arrayWord }, { x := 1, tl := .stated (.app ``Prod [] [arrayWord, .natTy]) .obj }], ret := boxedArray,
    body := .let 2 (boxedArray.setWant (some (.arr .u64))) false (.proj (.obj 0) 1) <|
      .let 3 .bool false (.op (.clo (.test (.sig ⟨0, [.arr .u64], .obj⟩) 0)) [0]) <|
      .let 4 .bool false (.var 3) <|
      .cases 4 [(0, .let 5 boxedArray false (.ap 0 [{ var := 2, cast := some .any }]) (.ret 5)),
        (1, .let 6 boxedArray false (.op (.clo (.call ⟨0, [.arr .u64], .obj⟩)) [0, 2]) (.ret 6))] none }

#guard match result projected with
  | some (w, []) => match w.body with
    | .let 2 _ _ (.proj ..) (.let 3 _ _ (.op (.clo (.test ..)) _) (.cases _ [(0, slow), (1, fast)] none)) =>
      (slow matches .let _ _ _ (.ap _ [{ var := 2, cast := some .any }]) _) &&
        Unbox.deepConversion {} fast && fast.any fun
          | .let _ _ _ (.op (.clo (.call s)) _) _ => s.idx == 0
          | _ => false
    | _ => false
  | _ => false

#guard match result projected true with
  | some (w, []) =>
    match w.body with
    | .let 2 _ _ (.proj ..) (.let _ _ _ (.conv c _) _) => c.layKind == .unbox && c.held == .arr .u64
    | _ => false
  | _ => false

def required : Decl :=
  { useOk with body := .let 2 boxedArray false (.call `acand [1]) (.ret 2) }

#guard match result required with
  | some (w, [entry]) => tests [] entry.body == [w.name] && Unbox.deepConversion {} entry.body
  | _ => false

end LeanForward
