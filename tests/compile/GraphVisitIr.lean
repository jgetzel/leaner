import Leaner.Annot.Expect
import Gear.Graph
open Gear

open Hpl

@[expect elab]
def edges : Graph Nat := {(1, [2, 10, 2]), (2, [3]), (3, [4, 1]), (4, [12])}

private def visit (lifo : Bool) :=
  let q : Graph.Queue (Nat × String) :=
    { front := [(7, "x"), (1, "head"), (2, "tail"), (7, "later")], back := [(13, "b"), (5, "skip")] }
  Graph.visitFrom (· == 5) lifo edges q {(7, "pre")} #[100]

#guard Id.run do
  let (seen, order) := visit false
  return order == #[100, 1, 2, 13, 10, 3, 4, 12] && seen[7]? == some "pre" &&
    seen[5]?.isNone && seen[12]? == some "tail" && seen[10]? == some "head"

#guard Id.run do
  let (seen, order) := visit true
  return order == #[100, 1, 2, 3, 4, 12, 10, 13] && seen[7]? == some "pre" &&
    seen[5]?.isNone && seen[12]? == some "head" && seen[13]? == some "b"

#guard (Graph.visit ({} : Graph Nat) [(2, 3), (2, 4), (1, 5)]).2 == #[2, 1]
#guard (Graph.visit edges [(1, 0)] (· == 3)).2 == #[1, 2, 10]

#guard Graph.topo? ({(1, [2, 3]), (2, [3]), (3, [])} : Graph Nat) [1] == some #[3, 2, 1]
#guard Graph.topo? ({(1, [2]), (2, [1])} : Graph Nat) [1] == none
#guard Graph.topo? ({(1, [1])} : Graph Nat) [1] == none
#guard Graph.topo? ({(1, [5])} : Graph Nat) [1, 7] == some #[5, 1, 7]
#guard Graph.topo? ({(1, [2, 3]), (2, [4]), (3, [4]), (4, [])} : Graph Nat) [3, 1] == some #[4, 3, 2, 1]

#guard (Graph.condense ({(1, [2]), (2, [1, 3]), (3, [])} : Graph Nat) [1]).map (·.2) == #[[], [0]]
#guard (Graph.condense ({(1, [2]), (2, [1, 3]), (3, [])} : Graph Nat) [1]).map (·.1.length) == #[2, 1]
#guard (Graph.condense ({(1, [2, 3]), (2, [4]), (3, [4]), (4, [])} : Graph Nat) [1]).map (·.2) == #[[], [0], [0], [1, 2]]
#guard Graph.reachOf (fun n => if n < 5 then [n + 1] else []) [0, 1, 2, 3, 4, 5] [2] == ({2, 3, 4, 5} : Std.HashSet Nat)
