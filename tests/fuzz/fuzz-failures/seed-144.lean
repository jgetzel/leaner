-- decls: f0 f1 f2 hApp hAppF
import Std.Data.HashMap
structure Pt where
  a : UInt64
  b : Float
  c : UInt8
  n : Nat
  deriving Inhabited
structure Q where
  a : UInt64
  b : Float
  c : UInt8
  d : Bool
  deriving Inhabited
structure V where
  x : Float32
  n : Int32
  s : Int8
  w : UInt16
deriving Inhabited
inductive Shape where
  | circle (r : Float) | rect (w h : UInt32) (tag : Nat) | empty
def Pt.show (p : Pt) : String := s!"Pt {p.a} {p.b.toBits} {p.c} {p.n}"
def Q.show (q : Q) : String := s!"Q {q.a} {q.b.toBits} {q.c} {q.d}"
def V.show (v : V) : String := s!"V {v.x.toBits} {v.n} {v.s} {v.w}"
def Shape.show : Shape → String
  | .circle r => s!"circle {r.toBits}" | .rect w h t => s!"rect {w} {h} {t}" | .empty => "empty"
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat
@[noinline] partial def hSumF (a : FloatArray) (i : Nat) (acc : Float) : Float :=
  if i < a.size then hSumF a (i + 1) (acc + a[i]!) else acc
@[noinline] partial def hSumA (a : Array UInt64) (i : Nat) (acc : UInt64) : UInt64 :=
  if i < a.size then hSumA a (i + 1) (acc + a[i]! * (i * 3 + 1).toUInt64) else acc
@[noinline] partial def hSumB (a : ByteArray) (i : Nat) (acc : UInt8) : UInt8 :=
  if i + 1 < a.size then hSumB a (i + 1) (acc + a[i]! + a[i + 1]!) else acc
@[noinline] def hAdd3 (a b c : UInt64) : UInt64 := a * 3 + b + c
@[noinline] def hMix (a : UInt8) (n : Nat) (f : Float) : Float := f + a.toFloat + n.toFloat
@[noinline] def hApp (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[noinline] def hAppF (f : Float → Float) (x : Float) : Float := f (f x)
def hIdN {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdN n f
structure HFn where
  f : UInt64 → UInt64
  s : String
@[noinline] def hMkFn (a : UInt64) (s : String) : HFn := ⟨fun x => x * a + s.length.toUInt64, s⟩
@[noinline] def hRun (h : HFn) (x : UInt64) : UInt64 := h.f (h.f x) + h.s.utf8ByteSize.toUInt64
@[noinline] partial def sNear (n i : Nat) (acc : UInt64) : UInt64 :=
  if i < n then sNear n (i + 1) (acc * 31 + i.toUInt64) else acc
@[noinline] def hNear (n k : Nat) : UInt64 := sNear n (n - k % 5) 0
@[noinline] partial def sAff (a : Array UInt64) (n i : Nat) (acc : UInt64) : UInt64 :=
  if i < n % 9 then sAff a n (i + 1) (acc + a[2 * i + 1]! + a[i + 3]!) else acc
@[noinline] partial def sSize (a : Array UInt64) (i : Nat) (acc : UInt64) : UInt64 :=
  if i < a.size then sSize a (i + 1) (acc * 3 + a[i + 1]! + a[i]!) else acc
@[noinline] def hRange (a : Array UInt64) (s n st : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  if st % 2 == 0 then
    for i in [s:s + n % 7] do acc := acc * 3 + a[i]! + i.toUInt64
  else
    for i in [s:s + n % 7:2] do acc := acc * 3 + a[i]! + i.toUInt64
  return acc
@[noinline] def hRangeB (a : ByteArray) (n : Nat) : UInt8 := Id.run do
  let mut acc : UInt8 := 0
  for i in [0:n % 10] do acc := acc + a[i]! + a[i + 1]!
  return acc
@[noinline] partial def sShare (a : Array UInt64) (i n : Nat) (keep : Array UInt64) : UInt64 :=
  if i < n % 10 then sShare (a.set! (i + n % 3) (a[i]! + 1)) (i + 1) n (if i == n % 4 then a else keep)
  else a.foldl (· + ·) 0 * 7 + keep.foldl (· + ·) 0
@[noinline] partial def sPair (a : Array UInt64) (i n : Nat) (p : UInt64 × Float) : UInt64 × Float :=
  if i < n % 8 then sPair a (i + 1) n (p.1 + a[i]!, p.2 * 1.5 + a[i]!.toFloat) else p
@[noinline] partial def sPN (i n : Nat) (p : Nat × Nat) : Nat :=
  if i < n % 10 then sPN (i + 1) n (p.1 + i, p.2 * n + p.1) else p.1 + p.2
@[noinline] partial def sPts (a : Array Pt) (i : Nat) (acc : UInt64) : UInt64 :=
  if i < a.size then sPts a (i + 1) (acc + a[i]!.a + a[i]!.n.toUInt64) else acc
@[noinline] partial def sPtsSet (a : Array Pt) (i : Nat) (d : UInt64) : Array Pt :=
  if i < a.size then sPtsSet (a.set! i { a[i]! with a := a[i]!.a + d }) (i + 1) d else a

@[noinline] partial def hCnt (n i acc : Nat) : Nat :=
  if i < n % 12 then hCnt n (i + 1) (acc + i * n) else acc
set_option linter.unusedVariables false
@[noinline] def f0 (a0 : Shape) (a1 : Int32) (a2 : UInt16) : Float32 :=
  let v0 : UInt16 := (a2 >>> ((if true then (0 : UInt64) else (188420809277 : UInt64))).toUInt16)
  (Float32.sin ((Float32.floor (Float32.ofNat 817)) + ((3.0e-2 : Float32) / (Float32.ofBits 1459095149))))

@[noinline] def f1 (a0 : Float32) (a1 : UInt16) : Float32 :=
  let v0 : UInt8 := ((((⟨((hApp (fun (lv : UInt64) => lv * (670069404018 : UInt64) + (4607182418800017408 : UInt64)) (398430688103 : UInt64))), (7.125 : Float), (((ByteArray.emptyWithCapacity 4))[(((121 : UInt64)) % 8).toNat]!), (((#[(⟨(62 : UInt64), (1.0e10 : Float), (226 : UInt8), false⟩ : Q)] : Array Q)).size)⟩ : Pt))).c)
  let v1 : Pt := ({ (if (((3424257912 : UInt32)).toInt32 != ((0 : UInt32)).toInt32) then (⟨(45300 : UInt64), (Float.ofNat 766), (241 : UInt8), (36 : Nat)⟩ : Pt) else ({ (⟨(13830554455654793216 : UInt64), (Float.ofBits 0), (178 : UInt8), (257 : Nat)⟩ : Pt) with n := (1180591620717411303424 + 829 : Nat) })) with a := (((((if false then (#[(13005782930679860728 : UInt64)] : Array UInt64) else (#[(4845873199050653696 : UInt64), (8230473 : UInt64), (44072363117478093 : UInt64)] : Array UInt64))).map (fun (lv : UInt64) => (((#[(4845873199050653696 : UInt64), (26065020709395 : UInt64)] : Array UInt64)))[lv.toNat % ((((#[(4845873199050653696 : UInt64), (26065020709395 : UInt64)] : Array UInt64))).size + 1)]!)).foldl (· + ·) 0)) })
  let v2 : UInt8 := ((if true then (if true then (1439887288163388606 : UInt64) else (15657243 : UInt64)) else (a0).toUInt64)).toUInt8
  ((-(f0 Shape.empty ((3039947610 : UInt32)).toInt32 a1)) + (Float32.sqrt (Float32.sin a0)))

@[noinline] def f2 (a0 : Bool) (a1 : UInt64) : (Array Float32) :=
  let v0 : (UInt64 × Float) := (if (((if a0 then (none : Option UInt64) else (some (200484512051 : UInt64) : Option UInt64))).isSome) then ((((#[(((9218868437227405312 : UInt64), (3.0e-2 : Float)) : UInt64 × Float), (((226 : UInt64), (7.125 : Float)) : UInt64 × Float)] : Array (UInt64 × Float))))[((((hApp (hAdd3 (0 : UInt64) 1) (30330062741135 : UInt64)))) % 8).toNat]!) else (((0 : UInt64), (Float.ofNat 940)) : UInt64 × Float))
  let v1 : (Option UInt64) := ((none : Option UInt64))
  let v2 : (Array UInt64) := (((if (if a0 then a0 else a0) then ((#[a1, (18446744073709551615 : UInt64)] : Array UInt64)) else (#[(48 : UInt64), (2171132458 : UInt64)] : Array UInt64))).pop)
  (((((#[(Float32.ofBits 1)] : Array Float32)).push ((⟨(Float32.ofBits 2325215320), ((0 : UInt32)).toInt32, ((150 : UInt8)).toInt8, (0 : UInt16)⟩ : V)).x)).push (f1 ((50024592755349340 : USize)).toFloat32 ((52157 : UInt16) % (2 : UInt16))))

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {(f0 Shape.empty (((13785413 : UInt32) ^^^ z.toUInt32)).toInt32 ((23221 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f0: {(f0 (Shape.rect ((0 : UInt32) ^^^ z.toUInt32) ((23197 : UInt32) ^^^ z.toUInt32) (238 + z.toNat : Nat)) (((4294967295 : UInt32) ^^^ z.toUInt32)).toInt32 ((29615 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f0: {(f0 Shape.empty (((3721902095 : UInt32) ^^^ z.toUInt32)).toInt32 ((38016 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f0: {(f0 (Shape.rect ((3 : UInt32) ^^^ z.toUInt32) ((1598861576 : UInt32) ^^^ z.toUInt32) (1180591620717411303424 + 409 + z.toNat : Nat)) (((256 : UInt32) ^^^ z.toUInt32)).toInt32 ((52091 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f0: {(f0 (Shape.rect ((1488347923 : UInt32) ^^^ z.toUInt32) ((3324651 : UInt32) ^^^ z.toUInt32) (1180591620717411303424 + 499 + z.toNat : Nat)) (((4294967295 : UInt32) ^^^ z.toUInt32)).toInt32 ((1507 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f0: {(f0 (Shape.rect ((155 : UInt32) ^^^ z.toUInt32) ((1059238052 : UInt32) ^^^ z.toUInt32) (24 + z.toNat : Nat)) (((0 : UInt32) ^^^ z.toUInt32)).toInt32 ((65535 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f0: {(f0 (Shape.rect ((2064342288 : UInt32) ^^^ z.toUInt32) ((32133 : UInt32) ^^^ z.toUInt32) (317 + z.toNat : Nat)) (((1256017588 : UInt32) ^^^ z.toUInt32)).toInt32 ((5411 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f0: {(f0 (Shape.circle (Float.ofBits (((Float.ofBits 29)).toBits ^^^ z))) (((4294967295 : UInt32) ^^^ z.toUInt32)).toInt32 ((44801 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f1: {(f1 (Float32.ofBits (((Float32.ofBits 1561617053)).toBits ^^^ z.toUInt32)) ((38724 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f1: {(f1 (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)) ((8570 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f1: {(f1 (Float32.ofBits (((Float32.ofBits 2439700578)).toBits ^^^ z.toUInt32)) ((0 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f1: {(f1 (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)) ((27673 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f1: {(f1 (Float32.ofBits (((Float32.ofBits 3684860533)).toBits ^^^ z.toUInt32)) ((17419 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f1: {(f1 (Float32.ofBits (((Float32.ofNat 831)).toBits ^^^ z.toUInt32)) ((224 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f1: {(f1 (Float32.ofBits (((Float32.ofNat 161)).toBits ^^^ z.toUInt32)) ((256 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f1: {(f1 (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)) ((58555 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"f2: {((f2 (true != (z == 7)) ((63314 : UInt64) ^^^ z)).toList.map Float32.toBits)}"
  IO.println s!"f2: {((f2 (false != (z == 7)) ((233 : UInt64) ^^^ z)).toList.map Float32.toBits)}"
  IO.println s!"f2: {((f2 (true != (z == 7)) ((255 : UInt64) ^^^ z)).toList.map Float32.toBits)}"
  IO.println s!"f2: {((f2 (false != (z == 7)) ((2509993896 : UInt64) ^^^ z)).toList.map Float32.toBits)}"
  IO.println s!"f2: {((f2 (true != (z == 7)) ((31588367045926086 : UInt64) ^^^ z)).toList.map Float32.toBits)}"
  IO.println s!"f2: {((f2 (true != (z == 7)) ((4607182418800017408 : UInt64) ^^^ z)).toList.map Float32.toBits)}"
  IO.println s!"f2: {((f2 (true != (z == 7)) ((3 : UInt64) ^^^ z)).toList.map Float32.toBits)}"
  IO.println s!"f2: {((f2 (true != (z == 7)) ((254 : UInt64) ^^^ z)).toList.map Float32.toBits)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
