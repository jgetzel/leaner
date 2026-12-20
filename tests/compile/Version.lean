import Leaner.Annot.Expect
@[noinline, expect decl] def sumRange (a b : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [a:b:3] do
    acc := acc + i * 3
  return acc

@[noinline, expect decl] partial def loopN (n i acc : Nat) : Nat :=
  if i < n then loopN n (i + 1) (acc + i) else acc

@[noinline, expect decl] partial def loopS (n s i acc : Nat) : Nat :=
  if i < n then loopS n s (i + s) (acc + i * 2) else acc

@[noinline, expect decl] def rowSum (a : FloatArray) (off n : Nat) : Float := Id.run do
  let mut s := 0.0
  for j in [0:n] do
    s := s + a[off + j]!
  return s

@[noinline, expect decl] def scaleRow (a : Array Float) (off n : Nat) (k : Float) : Array Float := Id.run do
  let mut a := a
  for j in [0:n] do
    a := a.set! (off + j) (a[off + j]! * k)
  return a

@[noinline, expect decl] def matmul (n : Nat) (a b : FloatArray) : FloatArray := Id.run do
  let mut c := (List.replicate (n * n) 0.0).foldl FloatArray.push (FloatArray.emptyWithCapacity (n * n))
  for i in [0:n] do
    for k in [0:n] do
      let aik := a[i * n + k]!
      for j in [0:n] do
        c := c.set! (i * n + j) (c[i * n + j]! + aik * b[k * n + j]!)
  return c

@[noinline, expect decl] def keepRange (a b : Nat) : Std.Legacy.Range × Nat := Id.run do
  let r : Std.Legacy.Range := [a:b]
  let mut acc := 0
  for i in r do
    acc := acc + i
  return (r, acc)

def fsum (c : FloatArray) : Float := c.foldl (· + ·) 0.0

@[expect run,
  variant "--split 3",
  noc "lean_nat_" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  noc "outOfBounds|(hpl_l_panic___redArg[_a-zA-Z0-9]*|(lean|hpl_rt)_panic_fn_borrowed)\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  noc "(^|[^_])lean_float_array_set\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  noc "(^|[^_])lean_float_array_get\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "lean_nat_add" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  c "x_[0-9]+ = (hpl_l_panic___redArg[_a-zA-Z0-9]*|(lean|hpl_rt)_panic_fn_borrowed)\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  c "index out of bounds" in "_hpl_closed_[0-9a-f]+$|matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  c "lean_float_array_set\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  noc "lean_nat_" in "scaleRow\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_array_set\\(" in "scaleRow\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "lean_array_get\\(" in "scaleRow\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "_set_bang\\(" in "scaleRow\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "_get_bang(_p)?\\(" in "scaleRow\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  c "hpl_array_set\\(|_set_bang\\(|_set_bang_u\\(" in "scaleRow\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_slow(\\._hpl)?$",
  noc "outOfBounds|(hpl_l_panic___redArg[_a-zA-Z0-9]*|(lean|hpl_rt)_panic_fn_borrowed)\\(" in "rowSum\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  noc "lean_nat_mul" in "loopS\\._hpl_fast(\\._hpl)?$",
  c "lean_nat_mul" in "loopS\\._hpl_slow(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor|hpl_s[0-9]*_boxm?\\(" in "sumRange(\\._hpl)?$",
  noc "lean_ctor_get" in "sumRange\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]*\\._hpl_fast(\\._hpl)?$",
  c "(lean|hpl)_alloc_ctor|hpl_s[0-9]*_boxm?\\(" in "keepRange(\\._hpl)?$",
  noc "lean_nat_" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "outOfBounds|(hpl_l_panic___redArg[_a-zA-Z0-9]*|(lean|hpl_rt)_panic_fn_borrowed)\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "(^|[^_])lean_float_array_set\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "(^|[^_])lean_float_array_get\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  c "^static inline lean_object\\* hpl_u_lean_float_array_uset\\(lean_object\\* a, size_t i, double v\\) \\{ lean_float_array_cptr\\(a\\)\\[i\\] = v; return a; \\}$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  c "x_[0-9]* = hpl_u_lean_float_array_uset\\(x_[0-9]*, x_[0-9]*, x_[0-9]*\\);" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "(^|[^_])lean_float_array_fset\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "(^|[^_])lean_float_array_uset\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "(^|[^_])lean_float_array_fget\\(" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "lean_unbox\\(x_7\\)" in "matmul\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  c "lean_is_exclusive\\(|hpl_ensure_exclusive\\(" in "matmul\\.spec_1\\._redArg(\\._hpl_t)?(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "matmul_spec__1___redArg___hpl__[tu](___hpl__fast)?(___hpl_u)?\\(" in "matmul\\.spec_2\\.spec_2\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  c "matmul_spec__1___redArg___hpl__t___hpl__slow(___hpl_u)?\\(" in "matmul\\.spec_2\\.spec_2\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/Matmul.lean" under "--decl matmul --decl fill",
  noc "advance_spec__0___redArg___hpl__[tu]\\w*\\(|lean_is_exclusive\\(" in "advance\\.spec_1\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/NBody.lean" under "--decl advance --decl energy --decl offsetMomentum",
  c "restrict (x_[0-9]+), lean_object\\* x_" "…" "_size\\(\\1\\);" "…" "___hpl__fast___hpl_u\\(.*, \\1, " "…" "___hpl__slow___hpl_u\\(.*, \\1, "
    "…" "^\\1 = hpl_ensure_exclusive\\(\\1\\);" "^return .*___hpl_u\\(.*, \\1, "
    in "advance\\.spec_1\\.spec_1\\._redArg\\._hpl_t(\\._hpl)?$" of "tests/corpus/lean/NBody.lean" under "--decl advance --decl energy --decl offsetMomentum",
  noc "advance_spec__0___redArg___hpl__[tu]\\w*\\(|lean_is_exclusive\\(" in "advance\\.spec_1\\._redArg\\._hpl_u\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/NBody.lean" under "--decl advance --decl energy --decl offsetMomentum",
  c "restrict (x_[0-9]+), lean_object\\* x_" "…" "_size\\(\\1\\);" "…" "___hpl__fast___hpl_u\\(.*, \\1, " "…" "___hpl__slow___hpl_u\\(.*, \\1, "
    "…" "^\\1 = hpl_ensure_exclusive\\(\\1\\);" "^return .*___hpl_u\\(.*, \\1, "
    in "advance\\.spec_1\\._redArg\\._hpl_u(\\._hpl)?$" of "tests/corpus/lean/NBody.lean" under "--decl advance --decl energy --decl offsetMomentum",
  noc "lean_is_exclusive\\(|hpl_ensure_exclusive\\(" in "fn:advance_spec__1(_spec__1)?___redArg___hpl__[tu](___hpl__(fast|slow))?___hpl_u\\(" of "tests/corpus/lean/NBody.lean" under "--decl advance --decl energy --decl offsetMomentum",
  c "^x_([0-9]+) = \\(lean_is_scalar\\(x_[0-9]+\\) && lean_unbox\\(x_[0-9]+\\) <= " "…" "switch \\(x_\\1\\)" in "advance\\.spec_1\\._redArg\\._hpl_u\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/NBody.lean" under "--decl advance --decl energy --decl offsetMomentum" until "^jp_7: ;" ≤ 1,
  c "^x_([0-9]+) = \\(lean_is_scalar\\(x_[0-9]+\\) && lean_unbox\\(x_[0-9]+\\) <= " "…" "switch \\(x_\\1\\)" in "qsort\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/QSort.lean" under "--decl qsort --decl gen -Z decl-like=loop._at_.main" ≤ 1,
  noc "lean_inc_n\\(x_1, 2\\)" in "qsort\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/QSort.lean" under "--decl qsort --decl gen -Z decl-like=loop._at_.main"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  IO.println s!"sumRange {sumRange z 10} {sumRange (3 + z) 50} {sumRange (2^64 + z) (2^64 + 9)} {sumRange 10 z} {sumRange (2^64 - 4 + z) (2^64 + 7)}"
  IO.println s!"loopN {loopN (20 + z) z 0} {loopN (2^64 + 3) (2^64 - 2 + z) 0} {loopN (2^70 + z) (2^70 - 5) 1} {loopN z 5 0}"
  IO.println s!"loopS {loopS 40 (3 + z) z 0} {loopS 40 (2^65 + z) 1 0} {loopS (2^64 + 1 + z) (2^63 + z) z 0} {loopS (2^62 + 9) (2^62 + z) 0 0}"
  let a : FloatArray := (List.range (37 + z)).foldl (fun a k => a.push (k.toFloat / 7.0)) FloatArray.empty
  IO.println s!"rowSum {(rowSum a z 10).toBits} {(rowSum a 30 7).toBits} {(rowSum a 30 9).toBits} {(rowSum a (2^64 + z) 2).toBits} {(rowSum a 5 40).toBits} {(rowSum a z 0).toBits}"
  let v : Array Float := (List.range (20 + z)).toArray.map (·.toFloat)
  IO.println s!"scaleRow {(scaleRow v z 5 2.0).toList} {(scaleRow v 17 5 3.0).toList} {(scaleRow v (2^64 + z) 1 3.0).size}"
  IO.println s!"scaleRow fresh {(scaleRow ((List.range (20 + z)).toArray.map (·.toFloat + 1.0)) (3 + z) 6 2.5).toList}"
  for n in [z, 1 + z, 3 + z, 8 + z] do
    let fa : FloatArray := (List.range (n * n)).foldl (fun a k => a.push ((k * 7 % 13).toFloat / 8.0)) FloatArray.empty
    let fb : FloatArray := (List.range (n * n)).foldl (fun a k => a.push ((k * 5 % 11).toFloat / 4.0)) FloatArray.empty
    IO.println s!"matmul {n} {(fsum (matmul n fa fb)).toBits}"
  let short : FloatArray := (List.range 5).foldl (fun a k => a.push k.toFloat) FloatArray.empty
  IO.println s!"matmul short {(fsum (matmul (3 + z) short short)).toBits}"
  let (r, s) := keepRange (2 + z) 9
  let (r2, s2) := keepRange (2^64 + z) (2^64 + 4)
  IO.println s!"keepRange {r.start} {r.stop} {r.step} {s} {r2.start} {r2.stop} {s2}"
  return 0
