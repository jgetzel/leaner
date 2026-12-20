import Leaner.Annot.Expect
import Hpl.Pass.Late
import Gear.Graph
open Gear

open Hpl Hpl.Late

@[expect elab]
def exhaustive (f : Flow) (others values : List Var) : Std.HashSet Var :=
  let before := Graph.reach f.preds values
  let fromArgs := others.map fun x => Graph.reach f.succs [x]
  let reads := f.reads.fold (init := []) fun a x xs =>
    if fromArgs.all fun reached => xs.any reached.contains then x :: a else a
  (Graph.reach f.succs reads).filter before.contains

private def same (f : Flow) (others values : List Var) : Bool :=
  let xs := f.between others values
  let ys := exhaustive f others values
  xs.size == ys.size && xs.toList.all ys.contains

private def fork : Code :=
  .let 1 .nat false (.prim `first [0, 11]) <|
  .let 2 .nat false (.var 1) <|
  .jp 8 [(5, .nat)] {}
    (.let 6 .nat false (.call `second [5, 12]) <| .let 7 .nat false (.var 6) (.ret 7))
    (.cases 0 [(0, .let 3 .nat false (.prim `other [11]) (.jmp 8 [3]))]
       (some (.let 4 .nat false (.var 2) (.jmp 8 [4]))))

private def cycle : Code :=
  .let 1 .nat false (.prim `first [0, 2]) <|
  .let 2 .nat false (.call `second [1]) <|
  .let 3 .nat false (.var 2) <|
  .let 4 .nat false (.prim `third [3, 11]) <|
  .let 5 .nat false (.var 4) (.ret 5)

private def reused : Code :=
  .cases 0 [(0, .let 1 .nat false (.prim `first [11]) (.ret 1))]
    (some (.let 1 .nat false (.call `second [12]) (.ret 1)))

#guard Id.run do
  let f := Flow.ofCode fork
  let a := f.between [0, 11] [7]
  let b := f.between [0, 12] [7]
  return [1, 2, 4, 5, 6, 7].all a.contains && a.size == 6 &&
    b.size == 2 && b.contains 6 && b.contains 7 && (f.between [12] [1, 5]).isEmpty

#guard [fork, cycle, reused].all fun c =>
  let f := Flow.ofCode c
  let queries := [[], [0], [1], [2], [4], [5], [7], [12], [0, 11], [11, 12], [1, 1, 2], [42]]
  queries.all fun xs => queries.all fun ys => same f xs ys
