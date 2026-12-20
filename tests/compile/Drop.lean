import Leaner.Annot.Expect
import Leaner.Annot

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

inductive L where
  | nil
  | cons (h : UInt64) (t : L)

inductive Forest where
  | nil
  | cons (t : Tree) (rest : Forest)

@[expect emitted] def build : Nat → Nat → Tree
  | 0, _ => .leaf
  | d + 1, i => .node (build d (2 * i)) i (build d (2 * i + 1))

@[expect emitted] def sum : Tree → Nat
  | .leaf => 0
  | .node l v r => sum l + v + sum r

@[expect emitted] def mkL : Nat → L → L
  | 0, acc => acc
  | n + 1, acc => mkL n (.cons n.toUInt64 acc)

@[expect emitted] def lsum : L → UInt64 → UInt64
  | .nil, a => a
  | .cons h t, a => lsum t (a + h)

@[expect emitted] def mkF : Nat → Nat → Forest → Forest
  | 0, _, acc => acc
  | n + 1, d, acc => mkF n d (.cons (build d n) acc)

@[expect emitted] def fsum : Forest → Nat → Nat
  | .nil, a => a
  | .cons t r, a => fsum r (a + sum t)

@[noinline, expect emitted] def mkU : Nat → unique L → unique L
  | 0, acc => acc
  | n + 1, acc => mkU n (.cons n.toUInt64 acc)

@[expect emitted] def spineUse (n : Nat) : UInt64 :=
  let l := mkU n .nil
  (match l with | .cons h _ => h | .nil => 0) + 1

@[expect emitted] def spine : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => spine n (.node t n .leaf)

@[expect emitted] def depthL : Tree → Nat → Nat
  | .leaf, a => a
  | .node l _ _, a => depthL l (a + 1)

def small : Tree := .node (.node .leaf 3 .leaf) 7 .leaf

@[expect emitted] def withStatic (n : Nat) : Tree := .node small n (.node (build 3 n) (n + 1) small)

@[expect emitted] def prune : Tree → Tree
  | .leaf => .leaf
  | .node l v r => if v % 2 == 0 then prune l else .node (prune l) v (prune r)

@[expect emitted] def shared (n : Nat) : Nat :=
  let s := build 6 n
  let a := Tree.node s 1 .leaf
  let b := Tree.node .leaf 2 s
  let x := sum a
  x + sum b + sum s

@[expect emitted] def onTasks (n : Nat) : Nat :=
  let ts := (List.range 4).map fun k => Task.spawn fun _ => sum (build 8 (n + k))
  let t := build 7 n
  let tk := Task.spawn fun _ => sum t
  ts.foldl (fun a tk => a + tk.get) 0 + tk.get + sum t

@[expect emitted] def round (n : Nat) : String :=
  let t := build 10 n
  let a := sum t
  let l := mkL (1000 + n) .nil
  let f := mkF 20 (n % 2 + 5) .nil
  s!"{a} {lsum l 0} {fsum f 0} {sum (withStatic n)} {shared n} {onTasks n} {spineUse (500 + n)} {sum (prune (build 9 n))}"

@[expect run,
  cflags "-DHPL_POOL_BYTES=0" paranoid,
  cflags "-DHPL_POOL_BYTES=24" paranoid,
  c "^/\\* hpl: _hpl_drop_[0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f](_u)? \\*/$" × 4,
  c "^/\\* hpl: _hpl_drop_[0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]_u \\*/$",
  c "hpl_pool_put\\(x" ≥ 5,
  c "hpl_alloc_ctor\\(",
  c "hpl_pool_give\\(x",
  variant "-Z disable=pool",
  noc "hpl_pool_put|hpl_pool_give|hpl_alloc_ctor\\(" under "-Z disable=pool",
  counts "lean_free_small_object\\(x" under "-Z disable=pool" = "hpl_pool_put\\(x",
  noc "_hpl_drop_" under "-Z disable=drop",
  prof "\"event\":\"free\",\"fn\":\"_hpl_drop_[0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]\",\"kind\":\"free\"",
  mutant "^#ifdef HPL_TEST_MUTANT_DROP$" with "#if 1",
  oracle "^oracle\\tsummary\\t.*\\tfailures=0\\t" under "!-T cases=0 -Z dump=spineUse -Z dump-form=repr",
  oracle "reason=rc check" under "!-T cases=0 -Z dump=spineUse -Z dump-form=repr" × 0,
  oracle "^oracle\\tir\\t\\tspineUse\\tstage=drop\\t.*DropOp\\.owned.*DropOp\\.get.*DropOp\\.free" under "!-T cases=0 -Z dump=spineUse -Z dump-form=repr",
  herr "^moveout\\tTree\\.node\\.elim\\tx_[0-9]+\\tTree\\tslots=0,1,2$" under "--explain",
  c "^hpl_pool_put\\(x_[0-9]+, [0-9]+\\);$"]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 0
  for i in [0:5] do
    IO.println (round (n + i))
  let sp := spine 1000000 .leaf
  IO.println s!"spine {depthL sp 0}"
  let ll := mkL 1000000 .nil
  IO.println s!"list {lsum ll 0}"
  IO.println (round (n + 7))
