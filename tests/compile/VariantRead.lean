import Leaner.Annot.Expect
import Std.Data.HashMap
open Std

structure Origin where
  id : String
  node : Nat
  what : String
  a : String := ""
  b : String := ""
  deriving Inhabited

inductive DSt where
  | deep
  | pend (p : Nat) (i : Nat) (idx : Option Nat)
  | sh (o : Origin)
  deriving Inhabited

def shJoin (n : Nat) : DSt := .sh { id := "join", node := n, what := "the branches disagree" }

def meet (n : Nat) : DSt → DSt → DSt
  | .deep, .deep => .deep
  | .pend p i a, .pend q j b => if p == q && i == j then .pend p i (if a == b then a else none) else shJoin n
  | .sh o, _ | _, .sh o => .sh o
  | _, _ => shJoin n

def DSt.show : DSt → String
  | .deep => "deep"
  | .pend p i a => s!"pend {p} {i} {a}"
  | .sh o => s!"sh {o.id} {o.node}"

structure Cfg where
  objs : List Nat
  name : String
  k : Nat

@[noinline] def skip (c : Cfg) (x : Nat) : Bool := x == c.k

@[noinline] def meetAll (c : Cfg) (n : Nat) (keys : List Nat) (ms : List (HashMap Nat DSt)) : HashMap Nat DSt :=
  match ms with
  | [] => {}
  | m :: rest => keys.foldl (init := {}) fun acc x =>
      acc.insert x (rest.foldl (fun s m' => if skip c x then s else meet n s ((m'.get? x).getD (shJoin n))) ((m.get? x).getD (shJoin n)))

@[expect run]
def main (args : List String) : IO UInt32 := do
  let a : HashMap Nat DSt := ({} : HashMap Nat DSt) |>.insert 1 .deep |>.insert 2 (.pend 7 0 (some 3)) |>.insert 3 (.pend 7 1 none)
  let b : HashMap Nat DSt := ({} : HashMap Nat DSt) |>.insert 1 .deep |>.insert 2 (.pend 7 0 (some 4)) |>.insert 4 (.pend args.length 0 none)
  let r := meetAll { objs := [], name := "c", k := args.length + 9 } 5 [1, 2, 3, 4, 5] [a, b, a]
  IO.println (([1, 2, 3, 4, 5].map fun k => ((r.get? k).map DSt.show).getD "-").toString)
  return 0