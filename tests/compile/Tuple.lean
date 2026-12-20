import Leaner.Annot.Expect
@[expect decl] def gen (n : Nat) (s : UInt64) : Array UInt64 := Id.run do
  let mut a := Array.emptyWithCapacity n
  let mut x : UInt64 := s
  for _ in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    a := a.push (x >>> 60)
  return a

@[noinline, expect decl] def part (a : Array UInt64) (lo hi : Nat) : Array UInt64 × Nat := Id.run do
  let p := a[hi - 1]!
  let mut a := a
  let mut i := lo
  for j in [lo:hi-1] do
    if a[j]! < p then
      a := a.swapIfInBounds i j
      i := i + 1
  return (a, i)

@[expect decl] partial def qsort (a : Array UInt64) (lo hi : Nat) : Array UInt64 :=
  if hi - lo < 2 then a else
  let (a, i) := part a lo hi
  let a := a.swapIfInBounds i (hi - 1)
  let a := qsort a lo i
  qsort a (i + 1) hi

@[noinline, expect decl] def stats (a : Array Nat) : Nat × Nat × Nat := Id.run do
  let mut c := 0
  let mut mn := 2^70
  let mut mx := 0
  for x in a do
    c := c + 1
    if x < mn then mn := x
    if x > mx then mx := x
  return (c, mn, mx)

@[noinline, expect decl] def keepStates (a : Array Nat) : List (Nat × Nat) := Id.run do
  let mut acc : List (Nat × Nat) := []
  let mut s := (0, 1)
  for x in a do
    s := (s.2, s.1 + x)
    acc := s :: acc
  return acc

structure VMState where
  steps : Nat
  out : Int
  regs : Array Int

@[expect decl] def runVM (n : Nat) : VMState := Id.run do
  let mut vm : VMState := { steps := 0, out := 0, regs := Array.replicate 3 7 }
  let mut fuel := n
  while fuel > 0 do
    fuel := fuel - 1
    vm := { vm with steps := vm.steps + 1, out := (vm.out * 31 + fuel) % 1000007 }
  return vm

@[expect decl] def vmLoop (ns : List Nat) : Int × Nat := Id.run do
  let mut h : Int := 7
  let mut steps := 0
  for n in ns do
    let vm := runVM n
    h := (h * 131 + vm.out + vm.regs.foldl (· + ·) 0) % 1000000007
    steps := steps + vm.steps
  return (h, steps)

@[noinline, expect decl] def longest (ws : List String) : Nat × String := Id.run do
  let mut n := 0
  let mut best := ""
  for w in ws do
    if w.length > n then
      n := w.length
      best := w
  return (n, best)

@[noinline, expect decl] def longestTrace (ws : List String) (s : Nat × String) (acc : List (Nat × String)) : List (Nat × String) :=
  match ws with
  | [] => acc
  | w :: ws =>
    let s := if w.length > s.1 then (w.length, w) else s
    longestTrace ws s (s :: acc)

@[noinline, expect decl] def rngNext (s : UInt64) : UInt64 × Nat :=
  let s := s * 6364136223846793005 + 1442695040888963407
  (s, (s >>> 33).toNat)

@[noinline, expect decl] def sumRng (n : Nat) (s : UInt64) : Nat := Id.run do
  let mut s := s
  let mut t := 0
  for _ in [0:n] do
    let (s', v) := rngNext s
    s := s'
    t := t + v % 1000
  return t

@[noinline, expect decl] def scanNum (cs : Array Char) (i acc : Nat) : Nat × Nat :=
  if h : i < cs.size then
    if cs[i].isDigit then scanNum cs (i + 1) (acc * 10 + (cs[i].toNat - 48)) else (acc, i)
  else (acc, i)

@[noinline, expect decl] def sumNums (cs : Array Char) : Nat := Id.run do
  let mut i := 0
  let mut t := 0
  for _ in [0:cs.size] do
    if i < cs.size then
      let (v, j) := scanNum cs i 0
      t := t + v
      i := j + 1
  return t

@[noinline, expect decl] def fibPair (n a b : Nat) : Nat × Nat :=
  match n with
  | 0 => (a, b)
  | n + 1 => fibPair n (a + b) a

@[noinline, expect decl] def keepPairs (n : Nat) : List (Nat × Nat) × Nat := Id.run do
  let mut acc := []
  let mut t := 0
  for i in [0:n] do
    acc := fibPair i 1 0 :: acc
    let (a, b) := fibPair (i + 1) 2 1
    t := t + a + b
  return (acc, t)

@[noinline, expect decl] def tally (ws : List String) : Nat × Nat × Nat × String := Id.run do
  let mut n := 0
  let mut total := 0
  let mut count := 0
  let mut best := ""
  for w in ws do
    total := total + w.length
    if w.length > n then
      n := w.length
      best := w
      count := count + 1
  return (n, total, count, best)

@[noinline, expect decl] def nestTrace (ws : List String) (s : Nat × (Nat × String)) (acc : List (Nat × String)) : Nat × List (Nat × String) :=
  match ws with
  | [] => (s.1, acc)
  | w :: ws =>
    let s := (s.1 + w.length, if w.length > s.2.1 then (w.length, w) else s.2)
    nestTrace ws s (s.2 :: acc)

@[noinline, expect decl] def escape (cr ci : Float) : Nat × Float := Id.run do
  let mut zr := 0.0
  let mut zi := 0.0
  let mut tr := 0.0
  let mut ti := 0.0
  let mut i := 0
  while i < 50 && tr + ti <= 4.0 do
    zi := 2.0 * zr * zi + ci
    zr := tr - ti + cr
    tr := zr * zr
    ti := zi * zi
    i := i + 1
  return (i, tr + ti)

@[noinline, expect decl] def escapes (n : Nat) : Nat × Float := Id.run do
  let mut t := 0
  let mut s := 0.0
  for k in [0:n] do
    let (i, m) := escape (k.toFloat / n.toFloat * 3.0 - 2.0) 0.3
    t := t + i
    s := s + m
  return (t, s)

@[noinline, expect decl] def floatTrace (n : Nat) (s : Float × (Float × Nat)) (acc : List (Float × Nat)) : Float × List (Float × Nat) :=
  match n with
  | 0 => (s.1, acc)
  | n + 1 => floatTrace n (s.1 + s.2.1, (s.2.1 * 0.5, s.2.2 + 1)) (s.2 :: acc)

structure W where
  a : Array Float32
  b : Array Float32
  k : UInt32 := 0
  on : Bool := true
  live : Nat := 0
  e : Float32 := 0.5
  d : UInt64 := 7

@[noinline, expect decl] def warmW (w : W) : W := Id.run do
  let mut w := w
  for i in [0:w.a.size] do
    w := { w with a := w.a.set! i (w.a[i]! * 0.5 + w.b[i]!.abs), k := w.k + 3, live := w.live + i }
  return w

@[noinline, expect decl] def stressW (w : W) : W := Id.run do
  let mut w := w
  let mut r := w.k
  for i in [0:w.a.size] do
    r := r * 1664525 + 1013904223
    w := { w with a := w.a.set! i (w.a[i]! + (r >>> 24).toFloat32) }
  return { w with k := r }

def showW (w : W) : String := s!"{w.a.toList} {w.b.toList} {w.k} {w.on} {w.live} {w.e} {w.d}"

@[noinline] def look (k : Nat) : Option Nat := if k % 3 == 0 then some (k / 3) else none

@[noinline, expect decl] def lookups (n v0 : Nat) : IO (Nat × Nat) := do
  let mut r : UInt64 := 99
  let mut hits := 0
  let mut vsum := v0
  for _ in [0:n] do
    r := r * 6364136223846793005 + 1442695040888963407
    match look (r >>> 30).toNat with
    | some v => hits := hits + 1; vsum := vsum + v
    | none => pure ()
  return (hits, vsum)

@[noinline, expect decl] def countSt (n : Nat) : StateM UInt64 (Nat × Nat × String) := do
  let mut a := 0
  let mut b := 0
  let mut w := ""
  for _ in [0:n] do
    let s ← get
    set (s * 6364136223846793005 + 1442695040888963407)
    if s % 3 == 0 then a := a + 1 else b := b + (s >>> 60).toNat
    if s % 7 == 0 then w := w.push 'x'
  return (a, b, w)

inductive Tr (α : Type) where
  | leaf
  | node (l : Tr α) (v : α) (r : Tr α)

@[inline] def Tr.bal : Tr α → α → Tr α → Tr α
  | .node (.node a x b) y c, z, d => .node (.node a x b) y (.node c z d)
  | l, v, r => .node l v r

@[noinline, expect decl] def tins (kv : Nat × Nat) : Tr (Nat × Nat) → Tr (Nat × Nat)
  | .leaf => .node .leaf kv .leaf
  | .node l y r => if kv.1 < y.1 then (tins kv l).bal y r else if kv.1 == y.1 then .node l kv r else .node l y (tins kv r)

def Tr.sum : Tr (Nat × Nat) → Nat
  | .leaf => 0
  | .node l y r => l.sum + y.1 * y.2 + r.sum

def tinsRun (n : Nat) : Nat := Id.run do
  let mut t : Tr (Nat × Nat) := .leaf
  for i in [0:n] do
    t := tins ((i * 37) % 101, i) t
  let u := tins (5, 2^70) t
  return t.sum + u.sum

def uFoldl {α β} (f : β → α → β) (b : β) : List α → β
  | [] => b
  | x :: xs => uFoldl f (f b x) xs

@[noinline, expect decl] def foldPair (xs : List Nat) (t : Nat) : Nat :=
  let (a, b) := uFoldl (fun (a, b) x => (a + x, b + a % 7)) (0, t) xs; a + b

@[noinline, expect decl] def foldKeep (xs : List Nat) (t : Nat) : (Nat × Nat) × List (Nat × Nat) :=
  uFoldl (fun (s : (Nat × Nat) × List (Nat × Nat)) x => ((s.1.1 + x, s.1.2 + 1), s.1 :: s.2)) ((t, 0), []) xs

@[expect run,
  noc "lean_nat_" in "part\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "hpl_a[0-9]+_get_bang" in "part\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "hpl_a[0-9]+_swap_if" in "part\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "hpl_a[0-9]+_u?swap\\(" in "part\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "lean_is_exclusive\\(" in "part\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "outOfBounds" in "part\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  c "hpl_a[0-9]+_u?swap_u\\(" in "part\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive\\(|hpl_ensure_exclusive\\(" in "(part\\.spec_0\\._redArg|part\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*)(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box" in "longest\\.spec_0\\._redArg\\._hpl_t(\\._hpl)?$",
  c "(lean|hpl)_alloc_ctor\\(|hpl_s[0-9]*_boxm?\\(" in "^longest(\\._hpl)?$" × 1,
  c "lean_is_exclusive\\((x_[0-9]+)\\)" "^(x_[0-9]+) = \\1;$" "^\\} else \\{$" "…"
    "^\\2 = (lean|hpl)_alloc_ctor\\(0, 2, 0\\);$" "^\\}$" "…" "^(x_[0-9]+) = \\2;$" "^lean_ctor_set_tag\\(\\4, 0\\);$" "…"
    "^(x_[0-9]+) = (lean|hpl)_alloc_ctor\\(1, 2, 0\\);$" "^lean_ctor_set\\(\\5, 0, \\4\\);$" in "^longestTrace\\._hpl_t$",
  c "(lean|hpl)_alloc_ctor\\(" in "^longestTrace\\._hpl_t$" × 2,
  noc "hpl_[a-z][0-9]*_box|lean_box" in "^longestTrace\\._hpl_t$",
  c "^static hpl_s[0-9]* hpl_l_longest(__[0-9a-f]+)?\\(",
  c "^static hpl_s[0-9]* hpl_l_rngNext(__[0-9a-f]+)?\\(",
  c "^static hpl_s[0-9]* hpl_l_scanNum(__[0-9a-f]+)?\\(",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox" in "^rngNext\\._hpl$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox" in "^scanNum\\._hpl$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox" in "scanNum\\._hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox" in "scanNum\\._hpl_slow(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox|lean_(un)?box_uint64" in "sumRng\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox|lean_(un)?box_uint64" in "sumRng\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_slow(\\._hpl)?$",
  c "_Pragma" in "sumRng\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  c "= hpl_l_rngNext(__[0-9a-f]+)?\\(" "…" "^goto _start;$" in "sumRng\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_slow(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox" in "sumNums\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox" in "sumNums\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_slow(\\._hpl)?$",
  noc "_get_bang" in "warmW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "_set_bang" in "warmW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "lean_is_exclusive\\(" in "warmW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "hpl_ensure_exclusive\\(" in "warmW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "lean_alloc_ctor\\(" in "warmW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "hpl_alloc_ctor\\(" in "warmW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  c "_uset_u\\(" in "warmW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  c "_uset_u\\(" in "stressW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "_get_bang|_set_bang|lean_is_exclusive\\(|(lean|hpl)_alloc_ctor\\(" in "stressW\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(" in "tally\\.spec_0\\._redArg\\._hpl_t(\\._hpl)?$",
  c "\\(lean_object\\* x_[0-9]*, lean_object\\* x_[0-9]*, lean_object\\* x_[0-9]*, lean_object\\* x_[0-9]*, lean_object\\* x_[0-9]*\\) \\{$" in "tally\\.spec_0\\._redArg\\._hpl_t(\\._hpl)?$",
  herr "^tuple\\tnestTrace\\tunpacked\\tx_[0-9]+\\tinto nestTrace\\._hpl_t$" under "--decl nestTrace --explain" × 1,
  c "\\(lean_object\\* x_[0-9]+, lean_object\\* x_[0-9]+, lean_object\\* x_[0-9]+, lean_object\\* x_[0-9]+, lean_object\\* x_[0-9]+\\) \\{$" in "^nestTrace\\._hpl_t$",
  noc "(lean|hpl)_alloc_ctor\\(" in "countSt\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(" in "countSt\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_slow(\\._hpl)?$",
  c "lean_is_exclusive\\(" in "tins\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive\\(" in "tins\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox|lean_ctor_get" in "escape\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox|lean_ctor_get" in "escape\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_[a-z][0-9]*_box|hpl_[a-z][0-9]*_unbox|lean_ctor_get" in "escapes\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "\\(double x_[0-9]*, double x_[0-9]*, double x_[0-9]*, double x_[0-9]*, double x_[0-9]*, double x_[0-9]*, size_t x_[0-9]*\\) \\{$" in "escape\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "^static hpl_s[0-9]* [A-Za-z0-9_]*escape_spec__0___redArg___hpl__t\\(",
  herr "^tuple\tfloatTrace[._a-z]*\tunpacked\t" under "--explain" × 1,
  noc "(lean|hpl)_alloc_ctor\\(|lean_ctor_get" in "lookups\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(|lean_ctor_get" in "lookups\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_slow(\\._hpl)?$",
  herr "^callpat\tfoldPair\t.*\tspecialised\tcopy=([^\t]*)" "…" "^tuple\t\\1\tunpacked\t" under "--explain",
  c "= hpl_l_uFoldl[^ (]*___hpl__t(___hpl_u)?\\([^,]+, [^,]+, [^,]+\\);" in "^foldPair$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_s[0-9]+_box" in "fn:l_uFoldl[^ (]*___hpl__t(___hpl_u)?\\([^,]+, [^,]+, [^,]+\\) \\{$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_s[0-9]+_box" in "fn:l_uFoldl[^ (]*___hpl__t___hpl__slow(___hpl_u)?\\([^,]+, [^,]+, [^,]+\\) \\{$",
  noc "(lean|hpl)_alloc_ctor\\(|hpl_s[0-9]+_box" in "fn:l_uFoldl[^ (]*___hpl__t___hpl__fast(___hpl_u)?\\([^,]+, [^,]+, [^,]+\\) \\{$"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  let a := gen (20 + z) 7
  IO.println s!"gen {a.toList}"
  let (b, i) := part a 0 a.size
  IO.println s!"part exclusive {b.toList} {i}"
  let (c, j) := part a 0 a.size
  IO.println s!"part shared {c.toList} {j} kept {a.toList}"
  let (d, k) := part a (3 + z) 10
  IO.println s!"part mid {d.toList} {k}"
  for (lo, hi) in [(5, 5), (7, 3), (0, 0), (0, 1), (2, 3), (19, 20), (0, 25), (18, 30), (30, 40)] do
    let (e, m) := part (gen (20 + z) 11) (lo + z) (hi + z)
    IO.println s!"part {lo} {hi}: {e.toList} {m}"
  let big := 2^64 + z
  let (f, m) := part (gen (10 + z) 5) big (big + 3)
  IO.println s!"part bignum {f.toList} {m}"
  IO.println s!"qsort {(qsort (gen (1000 + z) 3) 0 (1000 + z)).toList.take 40}"
  let g := gen (200 + z) 9
  let s := qsort g 0 g.size
  IO.println s!"qsort shared {s.toList.take 20} {g.toList.take 20}"
  IO.println s!"stats {stats #[5, 3, 9 + z, 2^65, 1]} {stats #[]} {stats (Array.range (50 + z))}"
  IO.println s!"keep {keepStates #[1, 2, 3, 4 + z]}"
  IO.println s!"vmLoop {vmLoop [5 + z, 100, 7]}"
  let ws := ["a", "abc", "ab", String.ofList (List.replicate (5 + z) 'x'), "", "abcde"]
  IO.println s!"longest {longest ws} {longest []} {longestTrace ws (z, "") []}"
  IO.println s!"rng {rngNext 42} {sumRng (1000 + z) 7} {sumRng z 7}"
  IO.println s!"scan {scanNum "123x".toList.toArray z 0} {sumNums "12 345 6,,78901234567890123456789 9".toList.toArray} {sumNums #[]}"
  IO.println s!"pairs {keepPairs (5 + z)} {fibPair (100 + z) 1 0}"
  IO.println s!"tally {tally ws} {tally []} {tally ["", ""]} nestTrace {nestTrace ws (z, z, "") []}"
  IO.println s!"escape {escape (-0.5) 0.3} {escape 2.0 2.0} {escape 0.0 0.0} {escapes (40 + z)} {escapes z} floatTrace {floatTrace (5 + z) (1.0, 2.0, z) []}"
  let w0 : W := { a := Array.replicate (5 + z) 1.0, b := (Array.range (6 + z)).map (·.toFloat32), on := z != 0 }
  let w1 := warmW w0
  IO.println s!"warmW shared {showW w1} kept {showW w0}"
  IO.println s!"warmW exclusive {showW (warmW { a := Array.replicate (5 + z) 2.0, b := Array.replicate (5 + z) (-3.0), live := 2^64 - 3, d := 9 })}"
  IO.println s!"stressW {showW (stressW w0)} kept {showW w0} exclusive {showW (stressW { a := Array.replicate (4 + z) 0.25, b := #[], k := 9 })} empty {showW (stressW { a := #[], b := #[1.0] })}"
  IO.println s!"warmW short {showW (warmW { a := Array.replicate (3 + z) 2.0, b := #[1.5], k := 4294967295 })} empty {showW (warmW { a := #[], b := #[] })}"
  IO.println s!"lookups {← lookups (1000 + z) z} {← lookups z 5} {← lookups (50 + z) (2^64 - 3)} {← lookups 7 (2^70 + z)}"
  IO.println s!"countSt {(countSt (100 + z)).run 5} {(countSt z).run 5} {(countSt (3 + z)).run (2^64 - 1)}"
  IO.println s!"uFoldl {foldPair (List.range (1000 + z)) 3} {foldPair [] (5 + z)} {foldPair [2^64 + z, 1] (2^65)} {foldKeep [1, 2 + z, 3] 9} {foldKeep [] z}"
  IO.println s!"tins {tinsRun (300 + z)} {tinsRun z} {(tins (2^64 + z, 1) (tins (3, 4) .leaf)).sum}"
  return 0
