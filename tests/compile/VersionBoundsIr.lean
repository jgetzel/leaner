import Leaner.Annot.Expect
import Hpl.Pass.Version

open Hpl Hpl.Version

@[expect elab]
def checkAt (x : Var) : Code := .let 4 .bool false (.prim `Nat.decLt [.of x, 1]) (.ret 4)

private def initial : Ctx := { sym := {(0, .var 0)}, sizes := {(1, (2, `Array.size))} }

private def probe (body : Code) (b : Nat := 10) (st : VSt := { bits := 64, next := 20 }) :=
  (fast `probe b {} initial body).run st

private def twice := Code.let 3 .nat false (.prim `Nat.add [0, 0]) (checkAt 3)

#guard Id.run do
  let (_, rejected) := probe twice (2^62)
  let (_, accepted) := probe twice (2^31)
  return rejected.hoisted == 0 && rejected.agrees (Narrow.smallMaxOn 64) && !rejected.agrees (2^31) &&
    accepted.hoisted == 1 && accepted.agrees (2^20) && !accepted.agrees (Narrow.smallMaxOn 64)

private def bounded : Ctx := { sym := {(10, .var 10), (11, .var 11)} }

private def under (first second : Lean.Name) (q : Var) : Code :=
  .let 12 .bool false (.prim first [1, 10]) <|
    .cases 12 [(0, .let 13 .bool false (.prim second [1, .of q]) (.ret 13)),
      (1, .let 14 .bool false (.prim second [1, .of q]) (.ret 14))] none

private def relate (first second : Lean.Name) (q : Var) : Array (Var × Var × Bool) × Nat × Bool × Bool :=
  let (c, st) := (fast `probe 10 {} bounded (under first second q)).run { bits := 64, next := 20 }
  let (kept, decided) := match c with
    | .let _ _ _ _ (.cases _ [(0, .let _ _ _ e0 _), (1, .let _ _ _ e1 _)] none) =>
      (!(e0 matches .lit (.bool true)), e1 matches .lit (.bool true))
    | _ => (false, false)
  (st.relations, st.hoisted, kept, decided)

#guard relate `Nat.decLt `Nat.decLt 11 == (#[(10, 11, false)], 1, true, true)
#guard relate `Nat.decLt `Nat.decLe 11 == (#[(10, 11, false)], 1, true, true)
#guard relate `Nat.decLe `Nat.decLt 11 == (#[(10, 11, true)], 1, true, true)
#guard relate `Nat.decLe `Nat.decLe 11 == (#[(10, 11, false)], 1, true, true)
#guard relate `Nat.decLt `Nat.decLt 10 == (#[], 0, true, true)
#guard relate `Nat.decLe `Nat.decLt 10 == (#[], 0, true, false)
#guard relate `Nat.decLt `Nat.decLt 15 == (#[], 0, true, false)

private def fork (a b : Code) := Code.cases 5 [(0, a)] (some b)

private def write (n : Nat) := Code.let 0 .nat false (.lit (.nat n)) (.jmp 8 [0])

private def joined (x : Var) (a b : Code) :=
  Code.jp 8 [(3, .nat)] {} (checkAt x) (fork a b)

#guard (probe (joined 0 (write 7) (write 8))).2.guards.isEmpty
#guard (probe (joined 3 (write 7) (write 8))).2.guards.isEmpty
#guard (probe (joined 3 (write 7) (write 7))).2.guards.map (·.bound) == #[.lit 7]
#guard (probe (joined 0 (.jmp 8 [0]) (write 7))).2.guards.isEmpty
#guard (probe (joined 0 (.jmp 8 [0]) (.jmp 8 []))).2.guards.map (·.bound) == #[.var 0]

private def nested := joined 0 (.jmp 8 [0]) (.jp 9 [] {} (.jmp 8 [0]) .unreachable)

#guard (probe nested).2.hoisted == 1
#guard Id.run do
  let stale := { initial with sym := {(0, .lit 1)} }
  let st : VSt := { bits := 64, next := 20, jumps := {(9, [(stale, [])])} }
  return (probe nested 10 st).2.hoisted == 0

#guard Id.run do
  let body := fork (.let 0 .nat false (.lit (.nat 9)) (.jmp 8 [0])) (joined 0 (.jmp 8 [0]) (.jmp 8 [0]))
  return (probe body).2.hoisted == 0

private def transfer (j x : Nat) (a b : List Operand) (k : Code) :=
  Code.jp j [(x, .nat)] {} k (fork (.jmp j a) (.jmp j b))

#guard Id.run do
  let body := transfer 8 1 [0] [0] <| transfer 9 2 [1] [0] <| transfer 10 3 [2] [] .unreachable
  let origins := sizeOriginsJ {(0, 0)} body
  return origins[1]? == some 0 && origins[2]? == some 0 && origins[3]?.isNone

#guard Id.run do
  let body := fork (transfer 8 1 [0] [0] .unreachable) (transfer 8 3 [2] [2] .unreachable)
  let origins := sizeOriginsJ {(0, 0), (2, 2)} body
  return origins[1]?.isNone && origins[3]?.isNone

private def loop : Decl :=
  { name := `loop, formals := [{ x := 0, tl := .nat }, { x := 2, tl := .internal }], ret := .bool,
    body := .let 6 .erased false (.lit .erased) <|
      .let 1 .nat false (.prim `Array.size [6, 2]) <|
      .let 3 .nat false (.prim `Nat.add [0, 0]) <|
      .let 4 .bool false (.prim `Nat.decLt [3, 1]) <|
      .cases 4 [(0, .let 5 .bool false (.call `loop [0, 2]) (.ret 5))] (some (.ret 4)) }

#guard Id.run do
  let size : ExtFn :=
    { name := `Array.size, kind := .standard "lean_array_get_size", ret := .obj,
      params := [{ ty := .obj, borrow := false, erased := true }, { ty := .obj, borrow := true, erased := false }] }
  let .ok ([dispatch, _, _], [(_, seed, _)], line, _, _) := versionDecl 64 {} {} (extMap [size]) ({}, {}, true) true loop | return false
  return seed == [(0, 2^31)] && line.contains "hoisted=1" && dispatch.body.any fun
    | .let _ _ _ (.prim f _) _ => f == size.name
    | _ => false

private def arm (x : Var) : Code :=
  .let 6 .nat false (.prim `Nat.sub [.of x, 5]) <| .let 7 .nat false (.call `f [.of x]) (.ret 7)

#guard Id.run do
  let body := Code.jp 8 [] {} (arm 0) (.cases 5 [(0, arm 1), (1, arm 2)] (some (arm 3)))
  return natArgs body == [0, 5, 3, 5, 1, 5, 2, 5] &&
    subArgs body == [(0, 5), (3, 5), (1, 5), (2, 5)] && selfTail `f body == [[0], [3], [1], [2]]
