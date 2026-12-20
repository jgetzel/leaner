import Leaner.Annot.Expect
import Hpl.Pass.Elems

open Hpl Hpl.Elems

@[expect elab]
def vector := Place.TL.stated (.app ``Array [] [.natTy]) .obj

private def box := Place.TL.stated (.const `Box) .obj

private def make (name : Lean.Name) (small : Bool) : Decl :=
  let e := if small then Expr.prim `Array.empty [] else .var 0
  { name, formals := [{ x := 0, tl := vector }], ret := box,
    body := .let 1 vector false e <| .let 2 box false (.ctor 0 1 0 0 [(.obj 0, 1)]) (.ret 2) }

private def unbox (name source : Lean.Name) : Decl :=
  { name, formals := [{ x := 0, tl := vector }], ret := vector,
    body := .let 1 box false (.call source [0]) <|
      .jp 3 [(2, box)] {} (.let 4 vector false (.proj (.obj 0) 2) (.ret 4)) (.jmp 3 [1]) }

private def fields (a b : Bool) : Program :=
  { decls := [make `left a, make `right b, unbox `first `left, unbox `second `right] }

private def allOpen (_ : Lean.Name) := true

#guard Id.run do
  let p := fields true false
  let r := solve 64 p allOpen
  let some st := r.states[`first]? | return false
  let (a, la) := analyse 64 p allOpen
  let (b, lb) := analyse 64 (p.withDecls p.decls.reverse) allOpen
  return st.inputs.contains (.field ((`left, 0, 1, 0, 0), 0)) &&
    !st.inputs.contains (.field ((`right, 0, 1, 0, 0), 0)) && st.inputs.contains (.sum `left) &&
    st.inputs.contains (.pf `first) && r.cx.sums[`first]?.any isArray && !(r.cx.sums[`second]?.any isArray) &&
    sameMap a b && la == lb

private def nested : Decl :=
  { name := `nested, formals := [{ x := 0, tl := vector }, { x := 1, tl := .u8 }], ret := vector,
    body := .jp 2 [(3, vector)] {}
      (.jp 4 [(5, vector)] {}
        (.cases 1 [(0, .jmp 2 [0])] (some (.ret 5)))
        (.jmp 4 [3]))
      (.let 6 vector false (.prim `Array.empty []) (.jmp 2 [6])) }

#guard Id.run do
  let loops := nested.body.recursiveJps
  let a := Hpl.Elems.decl { bits := 64 } nested
  let b := Hpl.Elems.decl { bits := 64 } nested {2, 4}
  return loops.size == 1 && loops.contains 2 && sameMap a.env b.env && a.rets == b.rets &&
    a.rets.size == 1 && !a.rets[0]?.any isArray

#guard Id.run do
  let body := Code.jp 2 [] {} (.jp 2 [] {} (.ret 0) (.jmp 2 [])) (.jmp 2 [])
  return body.recursiveJps.contains 2 && !((Code.jp 2 [] {} (.ret 0) (.jmp 2 [])).recursiveJps.contains 2)

private def scan (x : Var) (k : Code) : Code :=
  .let x .bool false (.op (.arr (.small 7) .obj) [0]) (.cases (.of x) [(0, .ret 0), (1, k)] none)

private def source (name target : Lean.Name) (boxed : Bool) : Decl :=
  let pass := if boxed then
      Code.let 3 box false (.ctor 0 1 0 0 [(.obj 0, 0)]) (.let 4 vector false (.call target [3]) (.ret 4))
    else .let 4 vector false (.call target [0]) (.ret 4)
  { name, formals := [{ x := 0, tl := vector }], ret := vector, body := scan 1 (scan 2 pass) }

private def sink (name : Lean.Name) : Decl :=
  { name, formals := [{ x := 0, tl := vector }], ret := vector,
    body := .let 1 vector false (.call name [0]) (.dec 0 (.ret 1)) }

private def runScans (p : Program) (roots : List Lean.Name) (keep : List (Lean.Name × List Var)) : Bool := Id.run do
  let (q, log) := program 64 p roots.contains
  let expected := p.mapDecls fun d =>
    let kept := (keep.lookup d.name).getD []
    { d with body := (scans d.body).foldl (fun b x => if kept.contains x then b else dropScan x b) d.body }
  let (sel, ls) := analyse 64 expected roots.contains
  unless log.extract 0 ls.size == ls do return false
  unless log.size == ls.size + (p.decls.flatMap (scans ·.body)).length do return false
  for d in q.decls do
    unless scans d.body == (keep.lookup d.name).getD [] do return false
    let (xs, ss, _) := sel.getD d.name ([], [], [])
    unless d.selems.mergeSort == xs.mergeSort && d.sscalars.mergeSort == ss.mergeSort do return false
  return true

#guard Id.run do
  let ds := [`first, `middle, `last].map fun n => source n `shared false
  let p : Program := { decls := ds ++ [sink `shared, source `dead `shared false] }
  return runScans p [`first, `middle, `last] [(`first, [2]), (`middle, [2]), (`last, [2])]

#guard Id.run do
  let use : Decl :=
    { name := `use, formals := [{ x := 0, tl := box }], ret := vector,
      body := .let 1 box false (.ctor 0 1 0 0 [(.obj 0, 0)]) <|
        .let 2 vector false (.proj (.obj 0) 0) (.let 3 vector false (.call `consume [2]) (.ret 3)) }
  let ds := [`z, `a, `b].map fun n => source n `use true
  let p : Program := { decls := ds ++ [use, sink `consume] }
  return runScans p [`z, `a, `b] [(`z, [2]), (`a, [2]), (`b, [2])]

private def chain (n : Nat) : Program :=
  let f := fun i => Lean.Name.num `step i
  let forward : List Decl := (List.range n).map fun i =>
    { name := f i, formals := [{ x := 0, tl := vector }], ret := vector,
      body := .let 1 vector false (.call (f (i + 1)) [0]) (.ret 1) }
  { decls := source `start (f 0) false :: forward ++ [sink (f n)] }

#guard runScans (chain 32) [`start] [(`start, [2])]

#guard Id.run do
  let d := source `driver `shared false
  let d := { d with body := .let 5 vector false (.call `shared [0]) d.body }
  let p : Program := { decls := [source `first `shared false, d, sink `shared] }
  return runScans p [`first, `driver] []
