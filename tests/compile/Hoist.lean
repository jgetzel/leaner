import Leaner.Annot.Expect
@[noinline, expect decl] def axpy (y x : FloatArray) (a : Float) (n : Nat) : FloatArray := Id.run do
  let mut y := y
  for j in [0:n] do
    y := y.set! j (y[j]! + a * x[j]!)
  return y

@[noinline, expect decl] def bump (a : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut a := a
  for j in [0:n] do
    a := a.set! j (a[j]! * 3 + 2^65)
  return a

@[noinline, expect decl] def xorBytes (b : ByteArray) (k : UInt8) (n : Nat) : ByteArray := Id.run do
  let mut b := b
  for j in [0:n] do
    b := b.set! j (b[j]! ^^^ k)
  return b

@[noinline, expect decl] def keepOld (a : Array Nat) (n : Nat) : Array Nat × List (Array Nat) := Id.run do
  let mut a := a
  let mut olds := []
  for j in [0:n] do
    olds := a :: olds
    a := a.set! j (j * 2)
  return (a, olds)

@[noinline, expect decl] def readOld (a : FloatArray) (n : Nat) : FloatArray × Float := Id.run do
  let mut a := a
  let mut s := 0.0
  for j in [0:n] do
    let old := a
    a := a.set! j (j.toFloat + 0.5)
    s := s + old[j]!
  return (a, s)

@[noinline, expect decl] def readAfter (a : FloatArray) (n : Nat) : FloatArray := Id.run do
  let mut a := a
  for j in [0:n] do
    let old := a
    a := a.set! j (j.toFloat * 4.0)
    a := a.set! j (a[j]! + old[j]!)
  return a

@[noinline] partial def peek (a : FloatArray) (i : Nat) : Float := if i == 0 then a[0]! else peek a (i - 1)

@[noinline, expect decl] def callIn (a : FloatArray) (n : Nat) : FloatArray := Id.run do
  let mut a := a
  for j in [0:n] do
    a := a.set! j (peek a (j % 2) + 1.0)
  return a

@[noinline, expect decl] def pushRange (a : FloatArray) (n : Nat) : FloatArray := Id.run do
  let mut a := a
  for j in [0:n] do
    a := a.push (j.toFloat * 0.5)
  return a

@[noinline, expect decl] def pushBytes (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut b := b
  for j in [0:n] do
    b := b.push (if j % 3 == 0 then 7 else j.toUInt8)
  return b

@[noinline, expect decl] def pushPlain (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut b := b
  for j in [0:n] do
    b := b.push j.toUInt8
  return b

@[noinline, expect decl] def pushNats (a : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut a := a
  for j in [0:n] do
    a := a.push (j * 3)
  return a

@[noinline, expect decl] def genBytes (n : Nat) (s0 : UInt64) : ByteArray × UInt64 := Id.run do
  let mut buf := ByteArray.emptyWithCapacity n
  let mut s := s0
  for _ in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    buf := buf.push (s >>> 56).toUInt8
  return (buf, s)

@[noinline, expect decl] def genBytesIO (n : Nat) (s0 : UInt64) : IO (ByteArray × UInt64) := do
  let mut buf := ByteArray.emptyWithCapacity n
  let mut s := s0
  for _ in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    buf := buf.push (s >>> 56).toUInt8
  return (buf, s)

@[noinline, expect decl] def flipFront (a : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut a := a
  let mut i := 0
  while 2 * i < k do
    a := a.swapIfInBounds i (k - i)
    i := i + 1
  return a

def fsum (c : FloatArray) : Float := c.foldl (· + ·) 0.0

@[expect run,
  noc "(^|[^_])lean_(float_|byte_)?array_(f|u)?set\\(" in "axpy\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive\\(" in "axpy\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$",
  noc "(^|[^_])lean_(float_|byte_)?array_(f|u)?set\\(" in "bump\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive\\(" in "bump\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$",
  noc "(^|[^_])lean_(float_|byte_)?array_(f|u)?set\\(" in "xorBytes\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive\\(" in "xorBytes\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$",
  c "(^|[^_])lean_float_array_(f|u)?set\\(" in "readAfter\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "(^|[^_])lean_float_array_(f|u)?set\\(" in "callIn\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  c "hpl_(u|nc)_lean_(float|byte)_array_push\\(" in "pushRange\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  noc "hpl_[bf]a_push\\(" in "pushRange\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive\\(" in "pushRange\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$",
  c "_hpl__t___hpl__cp__[0-9]+\\(x_" in "pushRange\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_slow(\\._hpl)?$",
  c "hpl_(u|nc)_lean_(float|byte)_array_push\\(" in "pushBytes\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  noc "hpl_[bf]a_push\\(" in "pushBytes\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive\\(" in "pushBytes\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$",
  c "_hpl__t___hpl__cp__[0-9]+\\(x_" in "pushBytes\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_slow(\\._hpl)?$",
  c "hpl_nc_lean_(float_|byte_|)array_push\\(" in "pushRange\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  noc "hpl_u_lean_(float_|byte_|)array_push\\(" in "pushRange\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "_capacity\\(.*_size\\(.*>=" in "pushRange\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$",
  c "hpl_nc_lean_(float_|byte_|)array_push\\(" in "pushPlain\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  noc "hpl_u_lean_(float_|byte_|)array_push\\(" in "pushPlain\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "_capacity\\(.*_size\\(.*>=" in "pushPlain\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$",
  c "hpl_nc_lean_(float_|byte_|)array_push\\(" in "pushNats\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  noc "hpl_u_lean_(float_|byte_|)array_push\\(" in "pushNats\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "_capacity\\(.*_size\\(.*>=" in "pushNats\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$",
  c "hpl_(u|nc)_lean_byte_array_push\\(" in "genBytes\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  noc "lean_is_exclusive\\(|[^_]lean_byte_array_push\\(" in "genBytes\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "hpl_(u|nc)_lean_byte_array_push\\(" in "genBytesIO\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  noc "lean_is_exclusive\\(|[^_]lean_byte_array_push\\(" in "genBytesIO\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "hpl_ensure_exclusive_array\\(x_" in "flipFront\\.spec_0\\._redArg\\._hpl_t(\\._hpl)?$",
  c "_hpl__slow\\(" in "flipFront\\.spec_0\\._redArg\\._hpl_t(\\._hpl)?$"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  let mk (n : Nat) : FloatArray := (List.range n).foldl (fun a k => a.push ((k * 7 % 13).toFloat / 8.0)) FloatArray.empty
  for n in [z, 1 + z, 5 + z, 33 + z] do
    let x := mk n
    let y1 := axpy (mk n) x 0.5 n
    let y := mk n
    let y2 := axpy y x 2.0 n
    let y3 := axpy x x 1.5 n
    IO.println s!"axpy {n} {(fsum y1).toBits} {(fsum y2).toBits} {(fsum y).toBits} {(fsum y3).toBits} {(fsum x).toBits}"
  let v : Array Nat := (List.range (12 + z)).toArray.map (· + 2^64)
  let w := bump v (10 + z)
  IO.println s!"bump {w.toList} {v.toList} {(bump (Array.replicate (4 + z) 7) (4 + z)).toList}"
  let b : ByteArray := ⟨(List.range (9 + z)).toArray.map (·.toUInt8)⟩
  IO.println s!"xorBytes {(xorBytes b 0x5a (9 + z)).toList} {b.toList} {(xorBytes ⟨#[1, 2, 3]⟩ 0xff (3 + z)).toList}"
  let (k, olds) := keepOld ((List.range (4 + z)).toArray) (4 + z)
  IO.println s!"keepOld {k.toList} {olds.map (·.toList)}"
  let (r, s) := readOld (mk (6 + z)) (6 + z)
  IO.println s!"readOld {(fsum r).toBits} {s.toBits}"
  IO.println s!"readAfter {(fsum (readAfter (mk (7 + z)) (7 + z))).toBits}"
  IO.println s!"callIn {(fsum (callIn (mk (5 + z)) (5 + z))).toBits}"
  for n in [z, 1 + z, 40 + z] do
    let s := mk 3
    let e1 := pushRange (FloatArray.emptyWithCapacity (n + 1)) n
    let e2 := pushRange (mk 2) n
    let e3 := pushRange s n
    let e4 := pushRange s (n + 1)
    IO.println s!"pushRange {n} {(fsum e1).toBits} {e1.size} {(fsum e2).toBits} {e2.size} {(fsum e3).toBits} {e3.size} {(fsum e4).toBits} {e4.size} {(fsum s).toBits} {s.size}"
    let bb : ByteArray := ⟨#[9, 8]⟩
    for cap in [n, n / 2, 0] do
      let e := pushRange (FloatArray.emptyWithCapacity (cap + z)) n
      IO.println s!"pushRange cap {n} {cap} {(fsum e).toBits} {e.size}"
      let b := pushPlain (ByteArray.emptyWithCapacity (cap + z)) (n + 250)
      IO.println s!"pushPlain {n} {cap} {b.size} {b.toList.foldl (· + ·.toNat) 0}"
      let a := pushNats (Array.emptyWithCapacity (cap + z)) n
      IO.println s!"pushNats {n} {cap} {a.size} {a.foldl (· + ·) 0}"
    IO.println s!"pushBytes {n} {(pushBytes bb n).toList} {bb.toList} {(pushBytes ByteArray.empty n).size}"
    let (g, gs) := genBytes (n + 3) (n.toUInt64 + 1)
    let (g2, gs2) ← genBytesIO (n + 3) (n.toUInt64 + 1)
    IO.println s!"genBytes {n} {g.toList} {gs} {g2.toList} {gs2}"
  let p : Array Nat := (List.range (9 + z)).toArray.map (· + 3)
  IO.println s!"flipFront {(flipFront p (6 + z)).toList} {(flipFront p z).toList} {(flipFront (p.push z) (8 + z)).toList} {p.toList}"
  return 0
