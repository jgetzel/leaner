import Std.Data.HashMap
import Leaner.Annot.Expect
import Std.Data.TreeMap
open Std

def mkXs (k i : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty k
  for j in [0:k] do a := a.push (i + j)
  return a

def sumXs (a : Array Nat) : Nat := a.foldl (· + ·) 0

def showH (h : HashMap Nat (Array Nat)) : String :=
  let l := h.toList.map (fun (k, d) => (k, d.size, sumXs d))
  toString (l.toArray.qsort (fun a b => a.1 < b.1)).toList

def showT (t : TreeMap Nat (Array Nat)) : String := toString (t.toList.map fun (k, d) => (k, d.size, sumXs d))

@[noinline, expect decl,
  explain "late" "Std.DHashMap.Internal.Raw₀.insert*" "split" "*",
  prof "\"event\":\"unique\",\"fn\":\"[^\"]*loop\\._at_\\.hFind\\.spec_\\d+\\._redArg[^\"]*_hpl_fast\",\"kind\":\"uniq\".*\"count\":(3[2-9]\\d\\d|[4-9]\\d\\d\\d|\\d\\d\\d\\d\\d+),",
  prof "\"event\":\"share-copy\",\"fn\":\"[^\"]*loop\\._at_\\.hFind\\.spec_\\d+\\._redArg[^\"]*_hpl_fast\",.*\"count\":(9|[1-9]\\d+)," × 0]
def hFind (h : HashMap Nat (Array Nat)) (n k : Nat) : HashMap Nat (Array Nat) := Id.run do
  let mut h := h
  for t in [0:n] do
    let i := t % (h.size + 1)
    match h[i]? with
    | some d => h := h.insert i (d.set! (t % k) t)
    | none => pure ()
  return h

@[noinline, expect decl,
  explain "late" "Std.DHashMap.Internal.Raw₀.insert*" "split" "*"]
def hBoth (h : HashMap Nat (Array Nat)) (n k : Nat) : HashMap Nat (Array Nat) := Id.run do
  let mut h := h
  for t in [0:n] do
    let i := (t * 7) % (t / 3 + 1)
    match h[i]? with
    | some d => h := h.insert i (d.set! (t % k) t)
    | none => h := h.insert i (mkXs k t)
  return h

@[noinline, expect decl,
  explain "late" "Std.DHashMap.Internal.Raw₀.insert*" "split" "*"]
def hPush (h : HashMap Nat (Array Nat)) (n : Nat) : HashMap Nat (Array Nat) := Id.run do
  let mut h := h
  for t in [0:n] do
    let i := t % 5
    h := h.insert i ((h.getD i #[]).push t)
  return h

structure Rec where
  id : Nat
  xs : Array Nat

@[noinline, expect decl,
  explain "late" "Std.DHashMap.Internal.Raw₀.insert*" "split" "*"]
def hRec (h : HashMap Nat Rec) (n k : Nat) : HashMap Nat Rec := Id.run do
  let mut h := h
  for t in [0:n] do
    let i := t % (h.size + 1)
    match h[i]? with
    | some r => h := h.insert i { r with xs := r.xs.set! (t % k) t }
    | none => pure ()
  return h

@[noinline, expect decl,
  explain "late" "Std.DHashMap.Internal.Raw₀.insert*" "split" "*",
  c "hpl_late_hole\\(" in "loop\\._at_\\.hNest\\.spec_[0-9]+\\._redArg\\._hpl_t\\._hpl_slow$" × 2,
  c "hpl_late_fill\\(" in "loop\\._at_\\.hNest\\.spec_[0-9]+\\._redArg\\._hpl_t\\._hpl_slow$" × 4,
  c "^(x_[0-9]+) = hpl_late_fill\\(x_[0-9]+, x_[0-9]+, x_[0-9]+\\);$"
    "…"
    "^x_[0-9]+ = hpl_late_fill\\(x_[0-9]+, x_[0-9]+, \\1\\);$"
    in "loop\\._at_\\.hNest\\.spec_[0-9]+\\._redArg\\._hpl_t\\._hpl_slow$" × 2]
def hNest (o : HashMap Nat (HashMap Nat (Array Nat))) (n k : Nat) : HashMap Nat (HashMap Nat (Array Nat)) := Id.run do
  let mut o := o
  for t in [0:n] do
    let i := t % 3
    let c := t % 4
    match o[i]? with
    | some inner =>
      match inner[c]? with
      | some d => o := o.insert i (inner.insert c (d.set! (t % k) t))
      | none => o := o.insert i (inner.insert c #[t])
    | none => pure ()
  return o

@[noinline, expect decl,
  explain "late" "Std.DTreeMap.Internal.Impl.insert*" "split" "*"]
def tBoth (m : TreeMap Nat (Array Nat)) (n k : Nat) : TreeMap Nat (Array Nat) := Id.run do
  let mut m := m
  for t in [0:n] do
    let i := (t * 5) % (t / 2 + 1)
    match m[i]? with
    | some d => m := m.insert i (d.set! (t % k) t)
    | none => m := m.insert i (mkXs k t)
  return m

inductive Bst where
  | leaf
  | node (l : Bst) (k : Nat) (v : Array Nat) (r : Bst)

def Bst.find? : Bst → Nat → Option (Array Nat)
  | .leaf, _ => none
  | .node l k v r, x => if x < k then l.find? x else if k < x then r.find? x else some v

def Bst.insert : Bst → Nat → Array Nat → Bst
  | .leaf, x, v => .node .leaf x v .leaf
  | .node l k w r, x, v => if x < k then .node (l.insert x v) k w r else if k < x then .node l k w (r.insert x v) else .node l x v r

def Bst.toList : Bst → List (Nat × Nat × Nat)
  | .leaf => []
  | .node l k v r => l.toList ++ [(k, v.size, sumXs v)] ++ r.toList

@[noinline, expect decl,
  explain "late" "Bst.insert" "split" "*"]
def bFind (b : Bst) (n k : Nat) : Bst := Id.run do
  let mut b := b
  for t in [0:n] do
    let i := (t * 3) % 11
    match b.find? i with
    | some d => b := b.insert i (d.set! (t % k) t)
    | none => b := b.insert i #[t]
  return b

def alInsert : List (Nat × Array Nat) → Nat → Array Nat → List (Nat × Array Nat)
  | [], x, v => [(x, v)]
  | (k, w) :: t, x, v => if k == x then (x, v) :: t else (k, w) :: alInsert t x v

def alFind? : List (Nat × Array Nat) → Nat → Option (Array Nat)
  | [], _ => none
  | (k, w) :: t, x => if k == x then some w else alFind? t x

@[noinline, expect decl,
  explain "late" "alInsert" "split" "*"]
def aFind (l : List (Nat × Array Nat)) (n k : Nat) : List (Nat × Array Nat) := Id.run do
  let mut l := l
  for t in [0:n] do
    let i := t % 6
    match alFind? l i with
    | some d => l := alInsert l i (d.set! (t % k) t)
    | none => l := alInsert l i #[t]
  return l

def Bst.insertBig : Bst → Nat → Array Nat → Bst
  | .leaf, x, v => if v.size > 2 then .node .leaf x v .leaf else .leaf
  | .node l k w r, x, v => if x < k then .node (l.insertBig x v) k w r else if k < x then .node l k w (r.insertBig x v) else .node l x v r

@[noinline, expect decl,
  explain "late" "Bst.insertBig" "kept" "not blind: Bst.insertBig: x_* := Array.size reads x_*, which may hold the hole"]
def bBig (b : Bst) (n k : Nat) : Bst := Id.run do
  let mut b := b
  for t in [0:n] do
    let i := (t * 3) % 11
    match b.find? i with
    | some d => b := b.insertBig i (d.set! (t % k) t)
    | none => pure ()
  return b

structure K where
  n : Nat
  deriving Hashable

instance : BEq K := ⟨fun a b => a.n == b.n && a.n != 7⟩

@[noinline, expect decl,
  explain "late" "Std.DHashMap.Internal.Raw₀.insert*" "split" "*"]
def kFind (h : HashMap K (Array Nat)) (n k : Nat) : HashMap K (Array Nat) := Id.run do
  let mut h := h
  for t in [0:n] do
    let i : K := ⟨t % 9⟩
    match h[i]? with
    | some d => h := h.insert i (d.set! (t % k) t)
    | none => h := h.insert i #[t]
  return h

@[noinline, expect decl,
  explain "late" "Std.DHashMap.Internal.Raw₀.insert*" "split" "*"]
def hPanic (h : HashMap Nat (Array Nat)) (n : Nat) : HashMap Nat (Array Nat) := Id.run do
  let mut h := h
  for t in [0:n] do
    let i := t % 3
    match h[i]? with
    | some d => h := h.insert i (d.set! (t + 100) t |>.push d[t + 50]!)
    | none => pure ()
  return h

structure P where
  n : Nat

instance : Ord P := ⟨fun a b => if a.n == 13 || b.n == 13 then panic! "compare at 13" else compare a.n b.n⟩

@[noinline, expect decl,
  explain "late" "Std.DTreeMap.Internal.Impl.insert*" "kept" "x_* may print or not end, and so may the walk*"]
def tPanic (m : TreeMap P (Array Nat) compare) (n k : Nat) : TreeMap P (Array Nat) compare := Id.run do
  let mut m := m
  for t in [0:n] do
    let i : P := ⟨t % 15⟩
    match m[i]? with
    | some d => m := m.insert i (d.set! (t % (k + 1)) t)
    | none => m := m.insert i #[t]
  return m

@[expect run,
  exec args "4000"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 200
  let k := 8
  let mut h : HashMap Nat (Array Nat) := {}
  for i in [0:4] do h := h.insert i (mkXs k i)
  IO.println (showH (hFind h n k))
  let h2 := hFind h 20 k
  IO.println (showH h2 ++ " | " ++ showH h)
  IO.println (showH (hBoth {} n k))
  IO.println (showH (hPush h n))
  let mut r : HashMap Nat Rec := {}
  for i in [0:3] do r := r.insert i { id := i, xs := mkXs k i }
  let r2 := hRec r n k
  IO.println (toString ((r2.toList.map fun (i, x) => (i, x.id, sumXs x.xs)).toArray.qsort (fun a b => a.1 < b.1)).toList)
  let mut o : HashMap Nat (HashMap Nat (Array Nat)) := {}
  for i in [0:3] do
    let mut inner : HashMap Nat (Array Nat) := {}
    for c in [0:2] do inner := inner.insert c (mkXs k (i + c))
    o := o.insert i inner
  let o2 := hNest o n k
  IO.println (toString ((o2.toList.map fun (i, inner) => (i, showH inner)).toArray.qsort (fun a b => a.1 < b.1)).toList)
  IO.println (showT (tBoth {} n k))
  IO.println (toString (bFind .leaf n k).toList)
  IO.println (toString ((aFind [] n k).map fun (i, d) => (i, d.size, sumXs d)))
  IO.println (toString (bBig (bFind .leaf 30 k) n k).toList)
  let kh := kFind {} 60 k
  IO.println (toString ((kh.toList.map fun (i, d) => (i.n, d.size, sumXs d)).toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.2 < b.2.2))).toList)
  IO.println (showH (hPanic h 6))
  let tp := tPanic {} 40 k
  IO.println (toString (tp.toList.map fun (i, d) => (i.n, d.size, sumXs d)))
