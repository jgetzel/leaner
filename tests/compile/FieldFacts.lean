import Leaner.Annot.Expect
inductive Tree where
  | leaf (ids : Array Nat)
  | node (a b : Tree)

def Tree.build (ids : Array Nat) : Nat → Tree
  | 0 => .leaf ids
  | d + 1 => if ids.size ≤ 2 then .leaf ids else .node (build (ids.filter (· % 2 == 0)) d) (build (ids.filter (· % 2 == 1)) d)

def Tree.count (i : Nat) : Tree → Nat
  | .leaf ids => ids.foldl (fun n j => if j > i then n + 1 else n) 0
  | .node a b => count i a + count i b

inductive BTree where
  | leaf (ids : Array Nat)
  | node (a b : BTree)

def BTree.build (ids : Array Nat) : Nat → BTree
  | 0 => .leaf (ids.push (2 ^ 70))
  | d + 1 => if ids.size ≤ 2 then .leaf ids else .node (build (ids.filter (· % 2 == 0)) d) (build (ids.filter (· % 2 == 1)) d)

def BTree.count (i : Nat) : BTree → Nat
  | .leaf ids => ids.foldl (fun n j => if j > i then n + 1 else n) 0
  | .node a b => count i a + count i b

inductive Chain where
  | stop
  | link (n : Nat) (tgt : Option Nat) (rest : Chain)

def Chain.mk (a : Array Nat) : Nat → Chain → Chain
  | 0, c => c
  | k + 1, c => Chain.mk a k (.link (a.size - k) (some (k % 7)) c)

@[expect emitted] def Chain.sum : Chain → Nat
  | .stop => 0
  | .link n t r => n * 3 + (match t with | some x => x | none => 1000) + r.sum

inductive OChain where
  | stop
  | link (n : Nat) (tgt : Option Nat) (rest : OChain)

def OChain.mk (env : Option Nat) : Nat → OChain → OChain
  | 0, c => c
  | k + 1, c => OChain.mk env k (.link (if k == 4 then 2 ^ 70 + k else k) (if k % 5 == 0 then none else if k % 5 == 1 then env else some k) c)

def OChain.sum : OChain → Nat
  | .stop => 0
  | .link n t r => n % 1000 + (match t with | some x => x | none => 1000) + r.sum

@[expect run,
  flags "--explain",
  herr "^elems\\tprogram\\tfield\\tTree\\.build:0\\.1\\.0\\.0#0\\telements-small$",
  herr "^elems\\tprogram\\tfield\\tChain\\.mk:1\\.3\\.0\\.0#0\\tscalar$",
  herr "^elems\\tprogram\\tfield\\tChain\\.mk:1\\.3\\.0\\.0#1\\tmade=Chain\\.mk:1\\.1\\.0\\.0$",
  herr "^elems\\tChain\\.sum\\._hpl_acc\\._hpl_fast\\tcases\\tx_[0-9]+\\tone-constructor\\t1$",
  herr "^elems\\tprogram\\tfield\\tBTree\\.build:0\\.1\\.0\\.0#0\\t.*elements-small" × 0,
  herr "^elems\\tprogram\\tfield\\tOChain|^elems\\tOChain\\S*\\tcases\\t" × 0,
  c "lean_array_uget_borrowed\\(" in "^Tree\\.count\\._hpl_acc$",
  noc "lean_array_uget_borrowed\\(" "!^if \\(!lean_is_scalar\\(x_[0-9]*\\)\\) __builtin_unreachable\\(\\);$" in "^Tree\\.count\\._hpl_acc$",
  c "lean_array_uget_borrowed\\(" in "^BTree\\.count\\._hpl_acc$",
  noc "lean_array_uget_borrowed\\(" "__builtin_unreachable" in "^BTree\\.count\\._hpl_acc$",
  c "leaner -T certify: cases: " under "-T certify",
  variant "-T" "certify"]
def main (args : List String) : IO Unit := do
  let n := (args.headD "300").toNat!
  let pts := Array.range n
  for d in [0, 1, 3, 6] do
    let t := Tree.build (Array.range pts.size) d
    let b := BTree.build (Array.range pts.size) d
    IO.println s!"tree {d}: {pts.foldl (fun c i => c + t.count i) 0} big {pts.foldl (fun c i => c + b.count i) 0} {b.count (2 ^ 69)}"
  let env := (← IO.getEnv "HPL_FIELDFACTS_UNSET").map (·.length)
  IO.println s!"chain {(Chain.mk pts pts.size .stop).sum} ochain {(OChain.mk env n .stop).sum} {(OChain.mk (some 9) 12 .stop).sum}"
