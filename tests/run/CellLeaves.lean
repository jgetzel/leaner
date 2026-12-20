import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

structure Inner where
  name : String
  xs : Array Nat
  k : UInt32

inductive Tree where
  | leaf
  | node (l : Tree) (v : Inner) (w : UInt64) (r : Tree)

@[noinline] def mkInner (i : Nat) : Inner := { name := s!"n{i}", xs := Array.range (i % 5 + 1), k := i.toUInt32 }

@[noinline] def insert (t : Tree) (i : Nat) : Tree := match t with
  | .leaf => .node .leaf (mkInner i) i.toUInt64 .leaf
  | .node l v w r => if i.toUInt64 < w then .node (insert l i) v w r else .node l v w (insert r i)

@[noinline] def build (n : Nat) : Tree := (List.range n).foldl (fun t i => insert t ((i * 7) % n)) .leaf

@[noinline, expect decl,
  c "(lean|hpl)_alloc_ctor\\(1, 4, 12\\)" in "^bump\\._hpl$",
  noc "(lean|hpl)_alloc_ctor\\(1, 3, 8\\)|hpl_s[0-9]*_(box|unbox)" in "^bump\\._hpl$"]
def bump : Tree → Tree
  | .leaf => .leaf
  | .node l v w r => .node (bump l) { v with xs := v.xs.push w.toNat, k := v.k + 1 } (w + 1) (bump r)

@[noinline] def total : Tree → Nat
  | .leaf => 0
  | .node l v w r => total l + v.xs.foldl (· + ·) 0 + v.name.length + v.k.toNat + w.toNat + total r

@[noinline] def leftmost : Tree → Option Inner
  | .leaf => none
  | .node .leaf v _ _ => some v
  | .node l _ _ _ => leftmost l

@[noinline] def kept (n : Nat) : Inner := (leftmost (build n)).getD (mkInner 0)

def round (n : Nat) : IO String := do
  let v := kept n
  let t := build n
  let e := bump (build n)
  let s := bump t
  let tk := Task.spawn fun _ => total s + total t
  return s!"{v.name} {v.xs} {v.k} {total e} {total s} {total t} {tk.get}"

@[expect flags "--runtime" "lean", run, flags "--root" "hpl_rt_live_blocks",
  variant "--runtime" "hpl" "-Z" "allow-rt",
  out "^leak 0$"]
def main (args : List String) : IO Unit := do
  let n := args.length + 40
  IO.println (← round n)
  let a ← liveBlocks
  IO.println (← round (n + 1))
  let b ← liveBlocks
  IO.println (← round (n + 2))
  IO.println s!"leak {(b : Int) - a}"
