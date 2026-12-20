import Leaner.Annot.Expect
@[noinline, expect decl] def i8 (x y : Int8) : Int8 :=
  if x < y then x * 3 + y / (x % 5) - (x >>> y) else (x - y) ^^^ (y <<< 3) ||| (x / y) &&& (-x) + x.abs
@[noinline, expect decl] def i16 (x y : Int16) : Int16 :=
  if x < y then x * 3 + y / (x % 5) - (x >>> y) else (x - y) ^^^ (y <<< 3) ||| (x / y) &&& (-x) + x.abs
@[noinline, expect decl] def i32 (x y : Int32) : Int32 :=
  if x < y then x * 3 + y / (x % 5) - (x >>> y) else (x - y) ^^^ (y <<< 3) ||| (x / y) &&& (-x) + x.abs
@[noinline, expect decl] def i64 (x y : Int64) : Int64 :=
  if x < y then x * 3 + y / (x % 5) - (x >>> y) else (x - y) ^^^ (y <<< 3) ||| (x / y) &&& (-x) + x.abs

@[noinline, expect decl] def convI (x : Int64) : UInt64 :=
  let a := x.toInt8; let b := x.toInt16; let c := x.toInt32
  a.toUInt8.toUInt64 + b.toUInt16.toUInt64 * 3 + c.toUInt32.toUInt64 * 5 + a.toInt64.toUInt64 + b.toInt32.toInt64.toUInt64 +
  (x.toInt.toNat).toUInt64 + (Int32.ofInt x.toInt).toUInt32.toUInt64 + a.toInt.toNat.toUInt64 +
  x.toNatClampNeg.toUInt64 + (Int8.ofNat x.toNatClampNeg).toUInt8.toUInt64

@[noinline, expect decl] def fromF (f : Float) : UInt64 :=
  f.toInt8.toUInt8.toUInt64 + f.toInt16.toUInt16.toUInt64 * 3 + f.toInt32.toUInt32.toUInt64 * 5 + f.toInt64.toUInt64 * 7

@[noinline, expect decl] def toF (x : Int64) : UInt64 := x.toFloat.toBits + x.toInt32.toFloat.toBits + x.toInt8.toFloat.toBits

@[noinline, expect decl] def f32 (x y : Float32) : Float32 :=
  if x < y then x * 2.5 + Float32.sqrt y else if x == y then x / 3.0e-2 else (x - y) * 4 + Float32.abs x

@[noinline, expect decl] def f32m (x y : Float32) : Float32 :=
  Float32.floor x + Float32.ceil y + Float32.round x - Float32.sin x * Float32.cos y + Float32.exp (x / 100) +
  Float32.log (Float32.abs y) + Float32.atan2 x y + Float32.pow (Float32.abs x) 0.5 + (-x)

@[noinline, expect decl] def f32c (x : Float32) (y : Float) : UInt64 :=
  x.toBits.toUInt64 + (x.toFloat.toBits >>> 3) + (y.toFloat32.toBits.toUInt64 <<< 7) +
  x.toUInt8.toUInt64 + x.toUInt16.toUInt64 * 3 + x.toUInt32.toUInt64 * 5 + x.toUInt64 * 7 + x.toUSize.toUInt64 +
  x.toInt8.toUInt8.toUInt64 + x.toInt16.toUInt16.toUInt64 + x.toInt32.toUInt32.toUInt64 + x.toInt64.toUInt64 +
  (if x.isNaN then 1 else 0) + (if x.isInf then 2 else 0) + (if x.isFinite then 4 else 0) +
  (if x != x then 8 else 0) + (if x ≤ 1 then 16 else 0) + (if x == 0 then 32 else 0)

@[noinline, expect decl] def fromI (x : UInt64) : UInt64 :=
  (x.toFloat32.toBits + x.toUInt32.toFloat32.toBits + x.toUInt8.toFloat32.toBits + x.toUInt16.toFloat32.toBits +
   (x.toUInt32.toInt32.toFloat32.toBits) + (Float32.ofNat x.toNat).toBits + (Float32.ofInt x.toInt64.toInt).toBits +
   x.toInt64.toFloat32.toBits).toUInt64

structure Vtx where
  x : Float32
  y : Float32
  z : Float32
  id : Int32
  tag : Int8
  w : Int16
  big : Int64
deriving Inhabited

@[noinline, expect decl] def mkVtx (a : Float32) (n : Int64) : Vtx :=
  { x := a, y := a * 2, z := a + 1, id := n.toInt32, tag := n.toInt8, w := n.toInt16, big := n }

@[noinline, expect decl] def vtxLen (v : Vtx) : Float32 := Float32.sqrt (v.x * v.x + v.y * v.y + v.z * v.z)
@[noinline, expect decl] def vtxMix (v : Vtx) : Int64 := v.big + v.id.toInt64 * 3 - v.tag.toInt64 + v.w.toInt64

@[noinline, expect decl] def pairF (a b : Float32) : Float32 × Int32 :=
  let p := (a + b, (a - b).toInt32); (p.1 * 2, p.2 * 3)

@[noinline, expect decl] def addTo (k : Float32) (j : Int64) (x : Float32) : Float32 := x + k + j.toFloat32
@[noinline, expect decl] def papF (k : Float32) (j : Int64) : Float32 → Float32 := addTo k j
@[noinline, expect decl] def applyF (f : Float32 → Float32) (x : Float32) : Float32 := f (f x)

@[noinline, expect decl] def f32s (n : Nat) (s : Float32) : Array Float32 := Id.run do
  let mut a := Array.replicate n (0 : Float32)
  for i in [0:n] do a := a.set! i (s * i.toFloat.toFloat32 + 0.5)
  for i in [0:n / 2] do a := a.push (s - i.toFloat32)
  return a

@[noinline, expect decl] def f32Sum (a : Array Float32) : Float32 := Id.run do
  let mut s : Float32 := 0
  for i in [0:a.size + 2] do s := s + a[i]! * 2 + a.getD (i + 1) 1
  return s

@[noinline, expect decl] def i64s (n : Nat) (s : Int64) : Array Int64 := Id.run do
  let mut a : Array Int64 := #[]
  for i in [0:n] do a := a.push (s * i.toInt64 - 7)
  return a.pop.push (-s) |>.swapIfInBounds 0 (n - 1)

@[noinline, expect decl] def i64Sum (a : Array Int64) : Int64 := Id.run do
  let mut s : Int64 := 0
  for i in [0:a.size + 1] do s := s * 3 + a[i]!
  return s

@[noinline, expect decl] def i32s (n : Nat) (s : Int32) : Array Int32 := Id.run do
  let mut a : Array Int32 := #[]
  for i in [0:n] do a := a.push (s - i.toUInt32.toInt32)
  return a

@[noinline, expect decl] def i32Sum (a : Array Int32) : Int32 := a.foldl (fun s x => s * 5 + x) 0

@[noinline, expect decl] def vtxs (n : Nat) (s : Float32) : Array Vtx := Id.run do
  let mut a : Array Vtx := #[]
  for i in [0:n] do a := a.push (mkVtx (s + i.toFloat.toFloat32) (i.toInt64 * 40000 - 3))
  return a

@[noinline, expect decl] def vtxSum (a : Array Vtx) : Float32 := a.foldl (fun s v => s + vtxLen v + v.id.toFloat32) 0
@[noinline, expect decl] def vtxInts (a : Array Vtx) : Int64 := a.foldl (fun s v => s * 3 + vtxMix v) 0

@[noinline, expect decl] def oobF (a : Array Float32) (i : Nat) : Float32 := a[i]! + (a.set! i 1)[0]!
@[noinline, expect decl] def oobI (a : Array Int64) (i : Nat) : Int64 := a[i]! + (a.set! i 1)[0]!

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def specials : List UInt64 := [0, 1, 2, 3, 5, 7, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
  0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
  0x7F800000, 0xFF800000, 0x7FC00000, 0x7FC00001, 0xFFC00000, 0x80000000, 0x3F800000, 0x00000001,
  0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x3FF0000000000000, 0xC1E0000000000000,
  0x43E0000000000000, 0x47EFFFFFE0000000]

@[expect run,
  c "lean_unbox_float32\\(",
  c "lean_box_float32\\(",
  c "lean_ctor_set_float32\\(",
  c "lean_int8_div\\(",
  c "lean_int16_mod\\(",
  c "lean_int32_shift_right\\(",
  c "lean_int64_to_int",
  c "lean_float32_to_int8\\(",
  c "hpl_f32_of_bits\\(",
  c "lean_alloc_sarray\\(sizeof\\(float\\)",
  noc "lean_box_float32|lean_array_(get|fget|uget)" in "^(_private.*f32Sum\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast)$"]
def main : IO Unit := do
  let mut s : UInt64 := 42
  let mut ins : Array (UInt64 × UInt64) := #[]
  for a in specials do
    for b in specials do ins := ins.push (a, b)
  for _ in [0:3000] do
    s := lcg s; let a := s; s := lcg s; ins := ins.push (a, s >>> (a % 64))
  for (a, b) in ins do
    let fa := Float32.ofBits a.toUInt32; let fb := Float32.ofBits b.toUInt32
    IO.println s!"{a} {b}: {i8 a.toUInt8.toInt8 b.toUInt8.toInt8} {i16 a.toUInt16.toInt16 b.toUInt16.toInt16} \
      {i32 a.toUInt32.toInt32 b.toUInt32.toInt32} {i64 a.toInt64 b.toInt64} {convI a.toInt64} {fromF (Float.ofBits a)} \
      {toF a.toInt64} {(f32 fa fb).toBits} {(f32m fa fb).toBits} {f32c fa (Float.ofBits b)} {fromI a}"
  for x in ([0.0, 1.0, 2.5, -7.25, 1.0e10, 1.5e-3] : List Float) do
    let v := mkVtx (Float32.ofScientific 15 true 1 + x.toFloat32) (specials[7]!.toInt64 - 5)
    IO.println s!"vtx {(vtxLen v).toBits} {vtxMix v} {v.id} {v.tag} {v.w} {(pairF x.toFloat32 3).1.toBits} {(pairF x.toFloat32 3).2}"
    IO.println s!"pap {(applyF (papF x.toFloat32 (-3)) 1.5).toBits}"
  for n in [0, 1, 2, 3, 10, 101] do
    let a := f32s n 1.25
    IO.println s!"f32s {n} {a.size} {(f32Sum a).toBits} {a.toList.map Float32.toBits |>.take 6}"
    let b := i64s n (-9)
    IO.println s!"i64s {n} {b.size} {i64Sum b} {b.toList.take 6}"
    let c := i32s n (-1000000000)
    IO.println s!"i32s {n} {i32Sum c} {c.toList.take 6}"
    let d := vtxs n 0.75
    IO.println s!"vtxs {n} {(vtxSum d).toBits} {vtxInts d}"
  IO.println s!"oob {(oobF (f32s 3 1) 9).toBits} {oobI (i64s 3 1) 9} {(oobF (f32s 3 1) 1).toBits} {oobI (i64s 3 4) 2}"
