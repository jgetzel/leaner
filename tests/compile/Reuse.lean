import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

inductive Tree where
  | leaf
  | node (l : Tree) (k v : UInt64) (r : Tree)

@[expect decl] def Tree.insert : Tree → UInt64 → UInt64 → Tree
  | .leaf, k, v => .node .leaf k v .leaf
  | .node l k' v' r, k, v =>
    if k < k' then .node (l.insert k v) k' v' r
    else if k' < k then .node l k' v' (r.insert k v)
    else .node l k v r

@[expect decl] def Tree.find (t : Tree) (k : UInt64) : UInt64 := Id.run do
  let mut t := t
  while true do
    match t with
    | .leaf => return 0
    | .node l k' v r =>
      if k < k' then t := l
      else if k' < k then t := r
      else return v
  return 0

@[expect decl] def Tree.sum : Tree → UInt64
  | .leaf => 0
  | .node l k v r => l.sum + k * 3 + v + r.sum

inductive AB where
  | a (x : Nat) (y : List Nat)
  | b (x : Nat) (y : List Nat)

@[noinline, expect decl] def flipAB : AB → AB
  | .a x y => .b (x + 1) y
  | .b x y => .a x (x :: y)

@[noinline, expect decl] def abSum : AB → Nat
  | .a x y => x + y.foldl (fun s z => s + z) 0
  | .b x y => 2 * x + y.length

@[noinline, expect decl] def bump : List Nat → List Nat
  | x :: xs => if x > 50 then [] else (x + 1) :: xs
  | [] => [7]

@[expect decl] def mapAdd (k : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x + k) :: mapAdd k xs

@[expect decl] def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

@[noinline, expect decl] def swapPairs : List (Nat × Nat) → List (Nat × Nat)
  | (a, b) :: rest => (b, a + b) :: swapPairs rest
  | [] => []

@[expect decl] def pairsSum : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => a + 2 * b + pairsSum rest

@[expect decl] def heapPush (a : Array (Nat × Nat)) (x : Nat × Nat) : Array (Nat × Nat) := Id.run do
  let mut a := a.push x
  let mut i := a.size - 1
  while i > 0 do
    let p := (i - 1) / 2
    if a[i]!.1 < a[p]!.1 then
      a := a.swapIfInBounds i p
      i := p
    else break
  return a

@[expect decl] def heapPop (a : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  if a.size ≤ 1 then return a.pop
  let mut a := a.pop.set! 0 a.back!
  let mut i := 0
  let n := a.size
  repeat
    let l := 2 * i + 1
    let r := l + 1
    let mut m := i
    if l < n && a[l]!.1 < a[m]!.1 then m := l
    if r < n && a[r]!.1 < a[m]!.1 then m := r
    if m == i then break
    a := a.swapIfInBounds i m
    i := m
  return a

inductive RB where
  | nil
  | node (red : Bool) (l : RB) (k : Nat) (r : RB)

@[inline] def RB.bal1 : RB → Nat → RB → RB
  | .node true (.node true a x b) y c, z, d
  | .node true a x (.node true b y c), z, d => .node true (.node false a x b) y (.node false c z d)
  | a, x, b => .node false a x b

@[expect decl] def RB.ins (k : Nat) : RB → RB
  | .nil => .node true .nil k .nil
  | .node true a y b => if k < y then .node true (a.ins k) y b else if y < k then .node true a y (b.ins k) else .node true a k b
  | .node false a y b => if k < y then bal1 (a.ins k) y b else if y < k then .node false a y (b.ins k) else .node false a k b

@[expect decl] def RB.sum : RB → Nat
  | .nil => 0
  | .node c l k r => l.sum + (if c then 3 else 5) * k + r.sum

structure Named where
  x : Float32
  name : String
  deriving Inhabited

@[expect decl] def nameStep (es : Array Named) : Array Named := es.map fun e => { e with x := e.x + 0.5 }

@[expect decl] def namedSum (es : Array Named) : UInt64 :=
  es.foldl (fun a e => a * 31 + e.x.toUInt64 + e.name.length.toUInt64) 0

def workload (seed : UInt64) : IO UInt64 := do
  let mut x := seed
  let mut t := Tree.leaf
  let mut keep : Array Tree := #[]
  for i in [0:3000] do
    x := x * 6364136223846793005 + 1442695040888963407
    t := t.insert (x >>> 52) i.toUInt64
    if i % 97 == 0 then keep := keep.push t
  let mut rb := RB.nil
  let mut rbKeep : Array RB := #[]
  for i in [0:2000] do
    x := x * 6364136223846793005 + 1442695040888963407
    rb := RB.ins (x >>> 50).toNat rb
    if i % 211 == 0 then rbKeep := rbKeep.push rb
  let mut s : UInt64 := t.sum + rb.sum.toUInt64 + (rbKeep.foldl (fun a o => a + RB.sum o) 0).toUInt64
  for old in keep do
    s := s + old.sum + old.find 1000 + old.find (x >>> 52)
  let mut ab := AB.a 3 [1, 2]
  for _ in [0:20] do ab := flipAB ab
  let ab2 := flipAB ab
  s := s + (abSum ab).toUInt64 * 5 + (abSum ab2).toUInt64
  let l := List.range 40
  let l2 := mapAdd 5 l
  let l3 := revAcc l2 []
  s := s + (l.foldl (fun a b => a + b) 0 + l2.foldl (fun a b => a + b) 0 * 2 + l3.headD 0 * 3).toUInt64
  s := s + ((bump l3).length + (bump [51, 2]).length + (bump []).headD 0 + (bump l).headD 0).toUInt64
  let ps := (List.range 30).map fun i => (i, i * i)
  let ps2 := swapPairs ps
  s := s + (pairsSum ps + pairsSum ps2 + pairsSum (swapPairs ps2)).toUInt64
  let mut h : Array (Nat × Nat) := #[]
  for i in [0:200] do
    x := x * 6364136223846793005 + 1442695040888963407
    h := heapPush h ((x >>> 40).toNat % 1000, i)
  s := s + (h.foldl (fun acc (d, v) => acc * 31 + d + v) 0 % 1000000007).toUInt64
  let mut out := 0
  while h.size > 0 do
    out := (out * 31 + h[0]!.1 + h[0]!.2) % 1000000007
    h := heapPop h
  s := s + out.toUInt64
  let mut es := (Array.range 50).map fun i => ({ x := i.toFloat32, name := s!"e{i}" } : Named)
  for _ in [0:5] do es := nameStep es
  let old := es
  es := nameStep (nameStep es)
  let ns : UInt64 := namedSum es * 7 + namedSum old
  s := s + ns + (es[3]!.name.length + old[49]!.name.length).toUInt64
  return s

@[expect flags "--runtime" "lean", run,
  out "^leak 0 0$",
  c "lean_is_exclusive" in "^Tree\\.insert(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "lean_is_exclusive" in "^flipAB(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "lean_is_exclusive" in "^bump(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "lean_is_exclusive" in "^mapAdd(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "lean_is_exclusive" in "^revAcc(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "lean_is_exclusive" in "^swapPairs(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "lean_is_exclusive" in "^RB\\.ins\\._hpl_fast$",
  noc "^lean_inc\\(x_([0-9]+)\\);$" "lean_is_exclusive\\(x_\\1\\)" in "^RB\\.ins\\._hpl_fast$",
  c "!^(lean|hpl)_dec_ref\\(" "^x_[0-9]+ = (lean|hpl)_alloc_ctor" in "^RB\\.ins\\._hpl_fast$" × 1,
  c "HPL_RESET_COPY" in "^RB\\.ins\\._hpl_fast$",
  c "lean_is_exclusive" in "Array\\.mapMUnsafe\\.map\\._at_\\.nameStep\\.spec_0\\._hpl_fast$",
  noc "!^(lean|hpl)_dec_ref\\(" "^x_[0-9]+ = ((lean|hpl)_alloc_ctor|hpl_s[0-9]+_boxm?)\\(" in "Array\\.mapMUnsafe\\.map\\._at_\\.nameStep\\.spec_0\\._hpl_fast$",
  c "lean_ctor_set_tag" in "^flipAB(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "lean_free_object" in "^bump(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "^(x_[0-9]+) = (x_[0-9]+)\\.f0;$" "^(x_[0-9]+) = \\2\\.f1;$" "…" "^(x_[0-9]+) = hpl_array_swap\\(\\1, \\3, (x_[0-9]+)\\);$" "^(x_[0-9]+) = \\(hpl_s[0-9]+\\)\\{\\.f0 = \\4, \\.f1 = \\5\\};$" "^\\2 = \\6;$" "^goto jp_[0-9]+;$" in "\\.workload\\.spec_5\\._redArg\\._hpl_u\\._hpl_fast$" under "-Z disable=stride,tuple",
  c "^(x_[0-9]+) = lean_ctor_get\\((x_[0-9]+), 0\\);$" "^(x_[0-9]+) = lean_ctor_get\\(\\2, 1\\);$" "…" "^(x_[0-9]+) = \\2;$" "…" "^(x_[0-9]+) = hpl_array_swap\\(\\1, \\3, (x_[0-9]+)\\);$" "…" "^(x_[0-9]+) = \\4;$" "^lean_ctor_set\\(\\7, 0, \\5\\);$" "^lean_ctor_set\\(\\7, 1, \\6\\);$" "^\\2 = \\7;$" "^goto jp_[0-9]+;$" in "\\.workload\\.spec_5\\._redArg\\._hpl_u\\._hpl_fast$" under "-Z disable=stride,tuple -Z no-unbox",
  c "^(x_[0-9]+) = hpl_array_swap\\(x_[0-9]+, x_[0-9]+, (x_[0-9]+)\\);$" "…" "= \\(hpl_s[0-9]+\\)\\{\\.f0 = \\1, \\.f1 = \\2\\};$" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPush\\.spec_0\\._redArg\\._hpl_slow(\\._hpl)?$" under "-Z disable=stride,tuple",
  c "^(x_[0-9]+) = lean_ctor_get\\((x_[0-9]+), 0\\);$" "^(x_[0-9]+) = lean_ctor_get\\(\\2, 1\\);$" "…" "^(x_[0-9]+) = \\2;$" "…" "^(x_[0-9]+) = hpl_array_swap\\(\\1, \\3, (x_[0-9]+)\\);$" "…" "^(x_[0-9]+) = \\4;$" "^lean_ctor_set\\(\\7, 0, \\5\\);$" "^lean_ctor_set\\(\\7, 1, \\6\\);$" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPush\\.spec_0\\._redArg\\._hpl_slow(\\._hpl)?$" under "-Z disable=stride,tuple -Z no-unbox",
  c "^(x_[0-9]+) = hpl_array_swap\\(x_[0-9]+, x_[0-9]+, (x_[0-9]+)\\);$" "…" "= \\(hpl_s[0-9]+\\)\\{\\.f0 = \\1, \\.f1 = \\2\\};$" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPop\\.spec_0\\._redArg\\._hpl_fast(\\._hpl)?$" under "-Z disable=stride,tuple",
  c "^(x_[0-9]+) = lean_ctor_get\\((x_[0-9]+), 0\\);$" "^(x_[0-9]+) = lean_ctor_get\\(\\2, 1\\);$" "…" "^(x_[0-9]+) = \\2;$" "…" "^(x_[0-9]+) = hpl_u_lean_array_swap\\(\\1, \\3, (x_[0-9]+)\\);$" "…" "^(x_[0-9]+) = \\4;$" "^lean_ctor_set\\(\\7, 0, \\5\\);$" "^lean_ctor_set\\(\\7, 1, \\6\\);$" in "\\.workload\\.spec_6\\._redArg$" under "-Z disable=stride,tuple -Z no-unbox",
  c "^(x_[0-9]+) = hpl_array_swap\\(x_[0-9]+, x_[0-9]+, (x_[0-9]+)\\);$" "…" "= \\(hpl_s[0-9]+\\)\\{\\.f0 = \\1, \\.f1 = \\2\\};$" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPop\\.spec_0\\._redArg\\._hpl_slow(\\._hpl)?$" under "-Z disable=stride,tuple",
  c "^(x_[0-9]+) = lean_ctor_get\\((x_[0-9]+), 0\\);$" "^(x_[0-9]+) = lean_ctor_get\\(\\2, 1\\);$" "…" "^(x_[0-9]+) = \\2;$" "…" "^(x_[0-9]+) = hpl_array_swap\\(\\1, \\3, (x_[0-9]+)\\);$" "…" "^(x_[0-9]+) = \\4;$" "^lean_ctor_set\\(\\7, 0, \\5\\);$" "^lean_ctor_set\\(\\7, 1, \\6\\);$" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPop\\.spec_0\\._redArg\\._hpl_slow(\\._hpl)?$" under "-Z disable=stride,tuple -Z no-unbox",
  noc "lean_is_exclusive|lean_free_object|HPL_RESET_COPY|_alloc_ctor\\(" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heap(Push|Pop)\\.spec_0\\._redArg\\._hpl_(fast|slow)(\\._hpl)?$" under "-Z disable=stride,tuple",
  noc "lean_is_exclusive|HPL_RESET_COPY|(lean|hpl)_alloc_ctor|lean_free_object" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heap(Push|Pop)\\.spec_0\\._redArg\\._hpl_slow(\\._hpl)?$" under "-Z disable=stride,tuple -Z no-unbox",
  noc "lean_is_exclusive|lean_free_object|HPL_RESET_COPY|_alloc_ctor\\(" in "\\.workload\\.spec_5\\._redArg\\._hpl_u\\._hpl_fast$" under "-Z disable=stride,tuple" from "^jp_[0-9]+: ;" until "^x_[0-9]+ = hpl_array_swap" "^goto jp_[0-9]+;",
  noc "lean_is_exclusive|lean_free_object|HPL_RESET_COPY|_alloc_ctor\\(" in "\\.workload\\.spec_5\\._redArg\\._hpl_u\\._hpl_fast$" under "-Z disable=stride,tuple -Z no-unbox" from "^jp_[0-9]+: ;" until "^x_[0-9]+ = hpl_array_swap" "^goto jp_[0-9]+;",
  noc "lean_is_exclusive|lean_free_object|HPL_RESET_COPY|_alloc_ctor\\(" in "\\.workload\\.spec_6\\._redArg$" under "-Z disable=stride,tuple -Z no-unbox" from "^jp_[0-9]+: ;" until "heapPop_spec__0___redArg___hpl__slow",
  c "= hpl_u_lean_array_swap\\(" in "\\.workload\\.spec_6\\._redArg$" under "-Z disable=stride,tuple -Z no-unbox" × 2,
  c "= lean_array_get_borrowed\\(" in "\\.workload\\.spec_6\\._redArg$" under "-Z disable=stride,tuple -Z no-unbox" × 6,
  c "= lean_array_get_borrowed\\(" in "\\.workload\\.spec_5\\._redArg\\._hpl_u\\._hpl_fast$" under "-Z disable=stride,tuple -Z no-unbox" × 2,
  c "^(x_[0-9]+) = hpl_a[0-9]+_swap_if_u\\((x_[0-9]+), " "^\\2 = \\1;$" in "\\.workload\\.spec_5\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast$",
  c "= lean_array_get_borrowed\\(" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heap(Push|Pop)\\.spec_0\\._redArg\\._hpl_(fast|slow)(\\._hpl)?$" under "-Z disable=stride,tuple -Z no-unbox" × 16,
  noc "x_([0-9]+) = lean_array_[a-z]*get_borrowed" "…" "lean_is_exclusive\\(x_\\1\\)" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heap(Push|Pop)\\.spec_0\\._redArg\\._hpl_(fast|slow)(\\._hpl)?$" under "-Z disable=stride,tuple -Z no-unbox",
  c "_swap_if" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPush\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  noc "(lean|hpl)_alloc_ctor|lean_free_object" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPush\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  c "_swap_if" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPop\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$",
  noc "(lean|hpl)_alloc_ctor|lean_free_object" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.heapPop\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?(\\._hpl_trmc(\\._hpl_(slow|fast))?)?$"]
def main : IO Unit := do
  IO.println s!"checksum {← workload 1}"
  let a ← liveBlocks
  IO.println s!"checksum {← workload 2}"
  let b ← liveBlocks
  IO.println s!"checksum {← workload 3}"
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
