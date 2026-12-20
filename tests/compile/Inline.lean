import Leaner.Annot.Expect
@[noinline, expect decl] def evalA (i j : Nat) : Float :=
  1.0 / (((i + j) * (i + j + 1) / 2 + i + 1).toFloat)

@[noinline, expect decl] def mulAv (n : Nat) (v : FloatArray) : FloatArray := Id.run do
  let mut r := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    let mut s := 0.0
    for j in [0:n] do
      s := s + evalA i j * v[j]!
    r := r.push s
  return r

@[noinline, expect decl] partial def evalSum (n i : Nat) (acc : Float) : Float :=
  if i < n then evalSum n (i + 1) (acc + evalA i (i + 3)) else acc

@[noinline, expect decl] def mix (i : Nat) : Nat :=
  let a := i + 1
  let b := if a % 2 == 0 then a + 7 else a + 11
  let c := b + 13
  let d := if c % 3 == 1 then c + 5 else c - 3
  let e := d + 17
  let f := if e % 5 == 2 then e + 19 else e - 23
  let g := f + 29
  let h := if g % 7 == 3 then g + 31 else g - 37
  let k := h + 41
  let k := if k % 11 == 4 then k + 43 else k - 47
  let k := k + 61
  let k := if k % 13 == 0 then k + 15 else k - 9
  let k := k + 63
  let k := if k % 17 == 1 then k + 19 else k - 13
  let k := k + 65
  let k := if k % 19 == 2 then k + 21 else k - 15
  let k := k + 67
  let k := if k % 23 == 3 then k + 25 else k - 19
  let k := k + 69
  let k := if k % 29 == 4 then k + 31 else k - 25
  let k := k + 71
  let k := if k % 31 == 0 then k + 33 else k - 27
  let k := k + 73
  let k := if k % 37 == 1 then k + 39 else k - 33
  let k := k + 75
  let k := if k % 41 == 2 then k + 43 else k - 37
  let k := k + 77
  let k := if k % 43 == 3 then k + 45 else k - 39
  let k := k + 79
  let k := if k % 47 == 4 then k + 49 else k - 43
  let k := k + 81
  let k := if k % 53 == 0 then k + 55 else k - 49
  let k := k + 83
  let k := if k % 59 == 1 then k + 61 else k - 55
  k

@[expect decl] def mixS (i : Nat) : Nat :=
  let a := i + 1
  let b := if a % 2 == 0 then a + 3 else a + 5
  let c := b + 7
  let d := if c % 3 == 1 then c + 11 else c + 13
  let e := d + 17
  let f := if e % 5 == 2 then e + 19 else e + 23
  let g := f + 29
  let h := if g % 7 == 3 then g + 31 else g + 37
  let k := h + 41
  if k % 11 == 4 then k + 43 else k + 47
@[noinline, expect decl] partial def mixSLoop (n i acc : Nat) : Nat :=
  if i < n then mixSLoop n (i + 1) (acc + mixS i) else acc

structure P2 where
  x : Float
  y : Float

@[expect decl] def mixQ (x y : Float) : Float :=
  let a := x * 1.5 + y
  let b := if a > 3.0 then a - 3.0 else a + 0.25
  let c := b * y + 0.5
  let d := if c > 7.0 then c - 7.0 else c + 0.125
  let e := d * x + 0.75
  let f := if e > 5.0 then e - 5.0 else e + 1.0
  let g := f * 0.5 + x
  if g > 9.0 then g - 9.0 else g + y
@[expect decl] def mixP (p : P2) (k : Float) : P2 :=
  let a := p.x + k
  let b := if a > 10.0 then a - 10.0 else a + 0.5
  let c := p.y * 0.75 + b
  let d := if c > 20.0 then c - 20.0 else c + 1.25
  let e := mixQ b d
  let f := if e > 4.0 then e - 4.0 else e + 2.0
  if f > d then { x := f, y := d + k } else { x := d, y := f - k }
@[noinline, expect decl] partial def mixPLoop (n i : Nat) (p : P2) : P2 :=
  if i < n then mixPLoop n (i + 1) (mixP p i.toFloat) else p

@[noinline, expect decl] partial def mixLoop (n i acc : Nat) : Nat :=
  if i < n then mixLoop n (i + 1) (acc + mix i) else acc

@[expect run,
  noc "(= |return )l_[A-Za-z0-9_]*\\(" in "mulAv\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$" except "= l_evalA___hpl__(fast|slow)\\(",
  c "= l_evalA___hpl__fast\\(" in "mulAv\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  noc "lean_nat_" in "mulAv\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  noc "(= |return )l_[A-Za-z0-9_]*\\(" in "evalSum\\._hpl_fast(\\._hpl)?$" except "= l_evalA___hpl__(fast|slow)\\(",
  c "= l_evalA___hpl__fast\\(" in "evalSum\\._hpl_fast(\\._hpl)?$",
  noc "lean_nat_" in "evalSum\\._hpl_fast(\\._hpl)?$",
  c "= l_evalA\\(" in "mulAv\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_slow(\\._hpl)?$",
  c "= l_evalA\\(" in "evalSum\\._hpl_slow(\\._hpl)?$",
  c "lean_nat_mul" in "^evalA\\._hpl_slow(\\._hpl)?$",
  c "l_mix___hpl__fast\\(" in "mixLoop\\._hpl_fast(\\._hpl)?$",
  c "l_mix\\(" in "mixLoop\\._hpl_slow(\\._hpl)?$",
  c "lean_nat_add" in "mix\\._hpl_slow(\\._hpl)?$",
  c "lean_is_scalar\\(x_0\\) && lean_unbox\\(x_0\\) <= " in "mix(\\._hpl)?$",
  noc "lean_nat_" in "mix\\._hpl_fast(\\._hpl)?$",
  c "l_mixS" in "mixSLoop\\._hpl_fast(\\._hpl)?$",
  noc "l_mix[PQ][(_]" in "mixPLoop\\._hpl_fast(\\._hpl)?$",
  noc "l_mix[PQ][(_]" in "mixPLoop\\._hpl_slow(\\._hpl)?$",
  c "l_mixQ" in "mixP(\\._hpl)?$",
  c "lean_float_array_[fu]get\\(" in "mulAv\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/SpectralNorm.lean" under "--decl mulAv --decl mulAtv --decl mulAtAv",
  noc "(= |return )l_[A-Za-z0-9_]*\\(" in "mulAv\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/SpectralNorm.lean" under "--decl mulAv --decl mulAtv --decl mulAtAv",
  noc "lean_nat_" in "mulAv\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/SpectralNorm.lean" under "--decl mulAv --decl mulAtv --decl mulAtAv",
  c "lean_float_array_[fu]get\\(" in "mulAtv\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/SpectralNorm.lean" under "--decl mulAv --decl mulAtv --decl mulAtAv",
  noc "(= |return )l_[A-Za-z0-9_]*\\(" in "mulAtv\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/SpectralNorm.lean" under "--decl mulAv --decl mulAtv --decl mulAtAv",
  noc "lean_nat_" in "mulAtv\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$" of "tests/corpus/lean/SpectralNorm.lean" under "--decl mulAv --decl mulAtv --decl mulAtAv"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  let v := (List.range (7 + z)).foldl (fun a k => a.push (k.toFloat + 0.5)) (FloatArray.emptyWithCapacity 7)
  IO.println s!"evalA {(evalA z 0).toBits} {(evalA (3 + z) 9).toBits} {(evalA (2^20 + z) 1).toBits} {(evalA (2^64 + z) 5).toBits} {(evalA 2 (2^70 + z)).toBits}"
  IO.println s!"mulAv {(mulAv (7 + z) v).toList.map Float.toBits} {(mulAv z v).toList.map Float.toBits}"
  IO.println s!"mulAv short {(mulAv (9 + z) v).toList.map Float.toBits}"
  IO.println s!"evalSum {(evalSum (50 + z) z 0.0).toBits} {(evalSum (2^64 + 4) (2^64 + z) 0.0).toBits} {(evalSum (2^20 + 3) (2^20 - 2 + z) 0.0).toBits}"
  IO.println s!"mix {mix z} {mix (999 + z)} {mix (2^62 + z)} {mix (2^64 + z)} {mix (2^70 + 1 + z)}"
  IO.println s!"mixLoop {mixLoop (100 + z) z 0} {mixLoop (2^64 + 3) (2^64 + z) 0} {mixLoop (2^62 + 2) (2^62 - 3 + z) 0}"
  IO.println s!"mixSLoop {mixSLoop (100 + z) z 0} {mixSLoop (2^64 + 3) (2^64 + z) 0}"
  let q := mixPLoop (1000 + z) z { x := 0.5, y := 1.5 }
  IO.println s!"mixPLoop {q.x.toBits} {q.y.toBits}"
  return 0
