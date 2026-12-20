import Leaner.Annot.Expect
@[noinline, expect decl,
  c "^/\\* hpl: " under "-Z enable=wf-strict",
  c "^/\\* hpl: " under "-Z enable=wf-strict -Z no-unbox"] partial def sumTo (a : FloatArray) (i : Nat) (acc : Float) : Float :=
  if i < a.size then sumTo a (i + 1) (acc + a[i]!) else acc

@[noinline, expect decl] partial def sumLit (i : Nat) (acc : UInt64) : UInt64 :=
  if i < 1000 then sumLit (i + 1) (acc + (i * 3 + 7).toUInt64) else acc

@[noinline, expect decl] partial def loopN (n i acc : Nat) : Nat :=
  if i < n then loopN n (i + 1) (acc + i) else acc

@[noinline, expect decl] def getAt (a : FloatArray) (i : Nat) : Float := a[i]!

@[noinline, expect decl] partial def prodLoop (a : FloatArray) (i j : Nat) (acc : Nat) : Nat :=
  if i < a.size then
    if j < a.size then prodLoop a i (j + 1) (acc + i * j) else prodLoop a (i + 1) 0 acc
  else acc

@[noinline, expect decl] def ofNatB (a : Array UInt64) (i : Nat) : UInt64 :=
  (if i < 10 then UInt64.ofNat (i + 1) else 0) + UInt64.ofNat (a.size - 1)

@[noinline, expect decl] def toF (n : Nat) : UInt64 := n.toFloat.toBits

@[noinline, expect decl] partial def subLoop (n i acc : Nat) : Nat :=
  if i < n then subLoop n (i + 1) (acc + (i - 15)) else acc
@[noinline, expect decl] def subTop (n : Nat) : Nat := subLoop n 16 0

@[noinline, expect decl] def relCnt (lo hi off s : Nat) : Nat × Nat := Id.run do
  let mut i := lo + off
  let mut c := 0
  if h : 0 < s then
    for j in ({ start := lo, stop := hi, step := s, step_pos := h } : Std.Legacy.Range) do
      if j % 3 != 1 then
        i := i + 1
        c := c + 2
  return (i, c)

@[noinline, expect decl] partial def relLoop (stop s fuel j : Nat) (st : Nat × Nat) : Nat × Nat :=
  if j < stop && fuel > 0 then
    relLoop stop s (fuel - 1) (j + s) (if j % 3 != 1 || s == 0 then (st.1 + 1, st.2 + j) else st)
  else st

inductive Sh where | circ (r : Nat) | empty

@[noinline, expect decl] def shLoop (n : Nat) (sh : Sh) (i acc : Nat) : Nat := Id.run do
  let mut acc := acc
  for j in [i:n] do acc := acc + j + (match sh with | .circ r => r | .empty => 0)
  return acc

@[noinline, expect decl] def siftDown (a0 : Array Nat) : Array Nat := Id.run do
  let mut a := a0
  let mut i := 0
  let n := a.size
  repeat
    let l := 2 * i + 1
    let r := l + 1
    let mut m := i
    if l < n && a[l]! < a[m]! then m := l
    if r < n && a[r]! < a[m]! then m := r
    if m == i then break
    a := a.swapIfInBounds i m
    i := m
  return a

@[noinline, expect decl] def siftUp (a : Array Nat) (x : Nat) : Array Nat := Id.run do
  let mut a := a.push x
  let mut i := a.size - 1
  while i > 0 do
    let p := (i - 1) / 2
    if a[i]! < a[p]! then
      a := a.swapIfInBounds i p
      i := p
    else break
  return a

@[noinline, expect decl] def halve (start : Nat) (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  let mut i := start
  while i > 0 do
    let p := (i - 1) / 2
    if a.size < 70 then
      a := a.push (i % 1000)
      i := p
    else break
  return a

@[noinline, expect decl] def gsafe (queen diag : Nat) : List Nat → Bool
  | [] => true
  | q :: t => queen != q && queen != q + diag && queen + diag != q && gsafe queen (diag + 1) t

@[noinline, expect decl] def gsum (queen diag : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | q :: t, acc => gsum queen (diag + 1) t (if queen != q + diag && queen + diag != q then acc + q + diag else acc * 3 + 1)

@[noinline, expect decl] def gbump (w : String) : List (String × Nat) → List (String × Nat)
  | [] => [(w, 1)]
  | (v, c) :: rest => if v == w then (v, c + 1) :: rest else (v, c) :: gbump w rest

@[noinline, expect decl] def gcount (c n0 : Nat) (ids : List Nat) : Nat :=
  ids.foldl (fun n j => if j > c then n + 1 else n) n0

@[noinline, expect decl] def gcountA (c n0 : Nat) (b ids : Array Nat) : Nat :=
  ids.foldl (fun n j => if j > c && b[j]! > 2 then n + 1 else n) n0

@[expect run,
  noc "lean_nat_" in "^sumTo$",
  noc "lean_nat_" in "^sumLit$",
  noc "lean_nat_" in "^ofNatB$",
  noc "outOfBounds" in "^sumTo$",
  c "lean_nat_add" in "^loopN\\._hpl_slow$",
  c "lean_is_scalar\\(x_0\\) && lean_unbox\\(x_0\\) <= " in "^loopN$",
  c "outOfBounds" in "^getAt$",
  c "lean_nat_mul" in "^prodLoop\\._hpl_fast$",
  c "lean_nat_sub" in "^subLoop\\._hpl_slow$",
  c "UINT64_C\\(15\\)" in "^subLoop$",
  noc " >= |lean_nat_sub" in "^subLoop\\._hpl_fast$",
  noc "lean_uint64_of_nat" in "^ofNatB$",
  noc "lean_nat_" in "^gsafe\\._hpl_fast$",
  c "lean_is_scalar\\(x_[0-9]*\\) && lean_unbox\\(x_[0-9]*\\) <= " in "^gsafe\\._hpl_fast$",
  c "l_gsafe___hpl__slow\\(" in "^gsafe\\._hpl_fast$" ≥ 2,
  c "lean_nat_add" in "^gsafe\\._hpl_slow$",
  noc "lean_obj_tag" in "^gsafe\\._hpl_fast$",
  c "switch \\(hpl_tag1\\(x_[0-9]*, 1, 0, 1\\)\\)" in "^gsafe\\._hpl_fast$",
  c "lean_is_scalar\\(x_[0-9]*\\) && lean_unbox\\(x_[0-9]*\\) <= " in "^gsafe$" ≥ 2,
  noc "lean_nat_" in "^gsum\\._hpl_fast$",
  c "lean_is_scalar\\(x_[0-9]*\\) && lean_unbox\\(x_[0-9]*\\) <= " in "^gsum\\._hpl_fast$",
  c "l_gsum___hpl__slow\\(" in "^gsum\\._hpl_fast$" ≥ 2,
  c "lean_nat_add" in "^gsum\\._hpl_slow$",
  noc "lean_obj_tag" in "^gsum\\._hpl_fast$",
  c "switch \\(hpl_tag1\\(x_[0-9]*, 1, 0, 1\\)\\)" in "^gsum\\._hpl_fast$",
  c "lean_is_scalar\\(x_[0-9]*\\) && lean_unbox\\(x_[0-9]*\\) <= " in "^gsum$" ≥ 2,
  c "^LEAN_EXPORT lean_object\\* [a-zA-Z0-9_]*\\(size_t x_[0-9]*, size_t x_[0-9]*, lean_object\\* x_[0-9]*\\) \\{$" in "^List\\.foldl\\._at_\\.gcount\\.spec_0\\._hpl_fast$",
  noc "lean_inc|(lean|hpl)_dec" in "^List\\.foldl\\._at_\\.gcount\\.spec_0\\._hpl_fast$",
  c "size_t x_.*size_t x_.*size_t x_.*size_t x_.*\\) \\{$" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.foldlMUnsafe\\.fold\\._at_\\.gcountA\\.spec_0\\._hpl_fast$",
  noc "^/\\* hpl: gbump.*_hpl_fast \\*/$",
  c "= x_4\\.f0;$" in "^relLoop\\._hpl$" under "--decl relLoop -Z disable=tuple,gword",
  c "\\(!lean_is_scalar\\(x_1\\) \\|\\| lean_unbox\\(x_[0-9]*\\) <= lean_unbox\\(x_1\\)" in "^relLoop\\._hpl$" under "--decl relLoop -Z disable=tuple,gword",
  c " >> " in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.siftUp\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$",
  noc "lean_nat_sub|lean_nat_shiftr" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.siftUp\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$",
  noc "lean_is_scalar" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.siftUp\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$" except "__builtin_unreachable",
  c "lean_nat_shiftr" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.siftUp\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow$",
  c "lean_is_scalar\\(x_[0-9]*\\) && lean_unbox\\(x_[0-9]*\\) <= " in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.siftUp\\.spec_0\\._redArg\\._hpl_t$",
  c " >> " in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.halve\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$",
  noc "lean_nat_sub|lean_nat_shiftr" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.halve\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$",
  noc "lean_is_scalar" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.halve\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$" except "__builtin_unreachable",
  c "lean_nat_shiftr" in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.halve\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow$",
  c "lean_is_scalar\\(x_[0-9]*\\) && lean_unbox\\(x_[0-9]*\\) <= " in "^_private\\.Init\\.While\\.0\\.repeatM\\.erased\\._at_\\.halve\\.spec_0\\._redArg\\._hpl_t$",
  c "_hpl__fast\\(" in "^siftUp$",
  noc "_hpl__fast\\(" in "^halve$",
  noc "lean_nat_mul|lean_nat_add" in "^[^ ]*siftDown[^ ]*_hpl_t\\._hpl_fast$",
  c "UINT64_C\\(2305843009213693952\\)" in "^[^ ]*siftDown[^ ]*_hpl_t$",
  variant "--split 3"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  let a : FloatArray := (List.range (37 + z)).foldl (fun a k => a.push (k.toFloat / 7.0)) FloatArray.empty
  IO.println s!"{(sumTo a z 0.0).toBits} {(sumLit z 0)}"
  IO.println s!"{loopN 20 z 0} {loopN (2^64 + 3) (2^64 - 2 + z) 0} {loopN (2^70 + z) (2^70 - 5) 1}"
  IO.println s!"{(getAt a (z + 5)).toBits} {(getAt a (z + 500)).toBits} {(getAt a (2^64 + z)).toBits}"
  IO.println s!"{prodLoop a z z 0} {prodLoop a (a.size - 3) z 0}"
  IO.println s!"{ofNatB #[1, 2, 3] z} {ofNatB #[1, 2, 3] (z + 10)} {ofNatB #[1, 2, 3] (2^64 + z)}"
  IO.println s!"{toF z} {toF (z + 7)} {toF (2^53 - 1 + z)} {toF (2^53 + z)} {toF (2^53 + 1 + z)} {toF (2^63 - 1 + z)} {toF (2^64 - 1 + z)} {toF (2^64 + 1 + z)} {toF (2^1030 + z)}"
  IO.println s!"{subTop (40 + z)} {subLoop 40 (3 + z) 0} {subLoop (2^64 + z) (2^64 - 3) 7} {subLoop (2^70) (2^70 - 2 + z) 1}"

  let b := 2 ^ 62 + z
  IO.println s!"{relCnt z 40 0 1} {relCnt z 40 0 2} {relCnt z 40 5 1} {relCnt (b - 7) (b + 7) 0 1} {relCnt (b - 7) (b + 7) 3 3}"
  IO.println s!"{relCnt (2^63 - 9 + z) (2^63 + 9) 0 1} {relCnt z 20 (2^63 - 4) 1} {relCnt (2^64 + z) (2^64 + 12) 0 1} {relCnt z 20 (2^62 - 4) 1}"
  IO.println s!"{relCnt (2^63 - 20 + z) (2^63 - 4) 0 5} {relCnt z 30 (2^64 + z) 1} {relCnt (b - 3) (b + 5) (2^63 + z) 2}"
  IO.println s!"{relLoop 50 1 100 z (z, 0)} {relLoop 50 2 100 z (z + 3, 0)} {relLoop 50 0 100 z (z, 0)} {relLoop 50 1 100 z (z + 70, 0)}"
  IO.println s!"{relLoop (b + 5) 1 100 (b - 3) (b - 3, 0)} {relLoop (b + 5) 0 100 (b - 3) (b - 3, 0)} {relLoop (2^64 + 9) 1 5 (2^64 + z) (2^64 + z, 0)}"
  IO.println s!"{relLoop 60 0 20 (z + 59) (2^63 - 3 + z, 0)} {relLoop 60 0 20 z (2^64 - 3 + z, 0)} {relLoop (b + 5) 0 (2^20) (b - 2) (b - 2, 0)}"
  IO.println s!"{shLoop (5 + z) .empty 0 0} {shLoop (5 + z) (.circ 3) 0 0}"
  IO.println s!"{siftDown #[]} {siftDown #[9 + z]} {siftDown #[9, 3 + z, 5, 4, 8, 6, 7, 10, 2^64 + z, 1]} {siftDown ((Array.range (40 + z)).map (50 - ·))}"
  IO.println s!"{siftUp #[1, 5, 6, 7, 8, 9, 10] z} {siftUp #[] z} {siftUp ((Array.range 40).map (· + 3)) (z + 2)}"
  IO.println s!"{halve (2^63 - 1 + z) #[]} {halve (2^63 + z) #[1]} {halve (2^64 - 1 + z) #[]} {halve (2^64 + z) #[1, 2, 7]} {halve z #[1]} {halve (2^70 + z) #[]}"
  let g := 2 ^ 61 + z
  let ls : List (List Nat) := [[], [3, 9, 4], [g + 1, 2, 3], [1, 2, g + 1, 4, 5], [1, 2, 3, g], [2^63 + z, 1], [1, 2^64 + z, 2^70 + 3],
    [5, 6, g - 1, g, g + 1, g + 2, 2 * g + 3, 2 * g + 4], [7, 8, 9, 10, 11, 12]]
  let qs : List (Nat × Nat) := [(z, 1), (9, 1), (5, 2), (g, g - 2), (g - 3, g - 3), (g + 3, 1), (2 * g + 5, 2), (2^62 + 1 + z, g), (2^64 + z, 2^64 - 2), (2^70 + 3, 0), (3, g - 1), (g + 1, 0)]
  IO.println s!"{qs.map fun (q, d) => ls.map (gsafe q d)}"
  IO.println s!"{qs.map fun (q, d) => ls.map fun l => gsum q d l z} {gsum 3 1 (List.replicate 70 (2^60 + z)) 0} {gsum 3 1 (List.replicate 200 1) 5}"
  let h := 2 ^ 62 + z
  let hls : List (List Nat) := [[h + 7], [h - 5], [1, 2^63 - 1, 2^64 + z], [2^63 - 1 - z, h + 7], [2^63 - 2 + z, 9, h + 9], [2^63 + z, 4], [6, 2^63 - 1 + z]]
  let hqs : List (Nat × Nat) := [(h, 7), (h, 5), (h - 1, 8), (h, 0), (3, 2^61 - 1 + z), (z, 2^61), (h, 2^61 - 2)]
  IO.println s!"{hqs.map fun (q, d) => hls.map (gsafe q d)} {hqs.map fun (q, d) => hls.map fun l => gsum q d l z}"
  IO.println s!"{[0, 2^61 - 3, 2^61 - 1 + z, 2^61 + 5, 2^62 + z, 2^63 - 2 + z, 2^63 + z, 2^64 - 1 + z, 2^70 + z].map fun n0 => gcount z n0 [1, 2, 3, 0, 5, 2^64 + z, 7]}"
  IO.println s!"{[0, 2^61 - 3, 2^61 - 1 + z, 2^61 + 5, 2^63 - 2 + z, 2^63 + z, 2^64 + z].map fun n0 => gcountA z n0 #[1, 2, 3, 4, 5, 1, 9] #[0, 3, 2, 6, 4, 5, 1, 6, 6, 0]} {gcountA 2 (2^61 - 4 + z) (Array.range 20) (Array.range 40)}"
  IO.println s!"{gcount z (2^61 - 3 + z) (List.range 10)} {gcount z (2^63 - 4 + z) (List.range 10)} {gcount 100 (2^61 - 2) (List.range 200)}"
  IO.println s!"{gbump "b" [("a", z), ("b", g - 1), ("c", 1)]} {gbump "b" [("a", 1), ("b", g + z)]} {gbump "c" [("a", 2^64 + z)]} {gbump "a" []}"
  return 0
