import Std.Data.HashMap
import Leaner.Annot.Expect

structure Pt where
  x : Float
  y : Float
  deriving Inhabited

structure Body where
  name : String
  p : Pt
  v : Pt
  m : UInt32
  tags : List UInt64
  deriving Inhabited

structure Inner where
  name : String
  xs : Array Nat
  k : UInt32
  deriving Inhabited

inductive Tree where
  | leaf
  | node (l : Tree) (v : Inner) (w : UInt64) (r : Tree)
  deriving Inhabited

@[noinline] def mkBody (n : Nat) : Body :=
  { name := s!"b{n}", p := { x := n.toFloat, y := 0.5 }, v := { x := 2.0, y := n.toFloat / 4 },
    m := n.toUInt32 * 3, tags := (List.range (n % 4 + 1)).map (·.toUInt64 * 7) }

@[noinline] def score (b : Body) : Nat :=
  b.name.length + b.p.x.toUInt64.toNat + (b.p.y * 2).toUInt64.toNat + b.v.x.toUInt64.toNat
    + (b.v.y * 4).toUInt64.toNat + b.m.toNat + b.tags.foldl (fun s w => s + w.toNat) 0

@[noinline] def step (b : Body) : Body :=
  { b with p := { x := b.p.x + b.v.x, y := b.p.y + b.v.y }, m := b.m + 1, tags := b.m.toUInt64 :: b.tags }

@[noinline] def mkInner (i : Nat) : Inner := { name := s!"n{i}", xs := Array.range (i % 5 + 1), k := i.toUInt32 }

@[noinline] def insert (t : Tree) (i : Nat) : Tree := match t with
  | .leaf => .node .leaf (mkInner i) i.toUInt64 .leaf
  | .node l v w r => if i.toUInt64 < w then .node (insert l i) v w r else .node l v w (insert r i)

@[noinline] def build (n : Nat) : Tree := (List.range n).foldl (fun t i => insert t ((i * 7) % n)) .leaf

@[noinline] def total : Tree → Nat
  | .leaf => 0
  | .node l v w r => total l + v.xs.foldl (· + ·) 0 + v.name.length + v.k.toNat + w.toNat + total r

@[noinline] def bumpT : Tree → Tree
  | .leaf => .leaf
  | .node l v w r => .node (bumpT l) { v with xs := v.xs.push w.toNat, k := v.k + 1 } (w + 1) (bumpT r)

@[noinline] def words (n : Nat) : List UInt64 := (List.range (n % 5 + 2)).map (·.toUInt64 * 11)

@[noinline] def wsum (l : List UInt64) : Nat := l.foldl (fun s w => s + w.toNat) 0

@[noinline, nospecialize] def mapAll {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: mapAll f as

@[noinline, nospecialize] def foldAll {α β : Type} (f : β → α → β) (b : β) : List α → β
  | [] => b
  | a :: as => foldAll f (f b a) as

@[noinline, nospecialize] def apply {α β : Type} (f : α → β) (a : α) : β := f a

@[noinline, nospecialize] def pick {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: as, k + 1 => pick d as k

@[noinline, nospecialize] def pairUp {α β : Type} (a : α) (b : β) : α × β := (a, b)

@[noinline, nospecialize] def boxIn {α : Type} (a : α) : Option α := some a

@[noinline, nospecialize] def pushAll {α : Type} (xs : Array α) : List α → Array α
  | [] => xs
  | a :: as => pushAll (xs.push a) as

@[noinline, nospecialize] def foldArr {α β : Type} (f : β → α → β) (b : β) (xs : Array α) : β := xs.foldl f b

@[noinline, nospecialize] def twice {α : Type} (f : α → α) (a : α) : α := f (f a)

@[noinline] def bodies (n : Nat) : IO Nat := do
  let bs := mapAll mkBody (List.range n)
  let s1 := foldAll (fun acc b => acc + score b) 0 bs
  let us := apply (fun l => l.map step) bs
  let s2 := foldAll (fun acc b => acc + score b) 0 us
  let b3 := pick (mkBody 0) us (n / 2)
  let (p, q) := pairUp (mkBody 3) (step (mkBody 4))
  let o := boxIn (step b3)
  let s3 := match o with | some b => score b | none => 0
  let arr := pushAll #[] (mapAll step bs)
  let s4 := score arr[n / 3]! + score (arr.getD 1 (mkBody 9))
  let carr := (List.range n).foldl (fun a k => a.push (mkBody (k + 2))) (#[] : Array Body)
  let s5 := foldArr (fun acc b => acc + score b) 0 carr
  let cap := mkBody (n + 5)
  let s6 := apply (fun k => k + score cap + score (step cap)) n
  let s7 := score (twice step b3)
  let r ← IO.mkRef (mkBody n)
  r.modify step
  let rb ← r.get
  let th : Thunk Body := Thunk.mk fun _ => step (mkBody (n + 1))
  let tk := Task.spawn fun _ => mapAll step us
  let tm := tk.map fun l => foldAll (fun acc b => acc + score b) 0 l + score cap
  let m : Std.HashMap Nat Body := (List.range n).foldl (fun m k => m.insert k (mkBody k)) {}
  let m2 := m.insert 1 (step (m.getD 1 (mkBody 0)))
  let s8 := m2.fold (fun acc _ b => acc + score b) 0
  let ps := mapAll (fun k => (mkBody k, build (k + 3))) (List.range n)
  let s9 := foldAll (fun acc (b, t) => acc + score b + total t) 0 ps
  return s1 + s2 + score b3 + score p + score q + s3 + s4 + s5 + s6 + s7 + score rb + score th.get
    + foldAll (fun acc b => acc + score b) 0 tk.get + tm.get + s8 + s9

@[noinline] def trees (n : Nat) : IO Nat := do
  let ts := mapAll build (List.range n)
  let s1 := foldAll (fun acc t => acc + total t) 0 (mapAll bumpT ts)
  let t3 := pick .leaf ts (n / 2)
  let arr := pushAll #[] ts
  let s2 := total arr[2]! + foldArr (fun acc t => acc + total t) 0 (arr.map bumpT)
  let r ← IO.mkRef (build n)
  r.modify bumpT
  let rt ← r.get
  let tk := Task.spawn fun _ => bumpT t3
  let cap := build (n + 2)
  let s3 := apply (fun k => k + total cap) n
  return s1 + total t3 + s2 + total rt + total tk.get + s3 + total (twice bumpT cap)

@[noinline] def lists (n : Nat) : IO Nat := do
  let ws := mapAll words (List.range n)
  let s1 := foldAll (fun acc l => acc + wsum l) 0 ws
  let w2 := wsum (pick [] ws 2)
  let arr := pushAll #[] ws
  let s2 := wsum arr[1]! + foldArr (fun acc l => acc + wsum l) 0 arr
  let wr ← IO.mkRef (words n)
  wr.modify (fun l => 5 :: l)
  let wl ← wr.get
  let tk := Task.spawn fun _ => mapAll (fun l => 1 :: l) ws
  return s1 + w2 + s2 + wsum wl + foldAll (fun acc l => acc + wsum l) 0 tk.get

@[expect run,
  oracle "^oracle\\tsummary\\t.*\\tfailures=0\\t"]
def main (args : List String) : IO Unit := do
  let n := args.length + 9
  IO.println s!"{← bodies n} {← trees n} {← lists n}"
  IO.println s!"{← bodies (n + 3)} {← trees (n + 3)} {← lists (n + 3)}"
