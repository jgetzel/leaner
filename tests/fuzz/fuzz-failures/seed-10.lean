-- decls: f0 f1 f2 f3 f4 hApp hAppF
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
inductive Shape where
  | circle (r : Float) | rect (w h : UInt32) (tag : Nat) | empty
def Pt.show (p : Pt) : String := s!"Pt {p.a} {p.b.toBits} {p.c} {p.n}"
def Q.show (q : Q) : String := s!"Q {q.a} {q.b.toBits} {q.c} {q.d}"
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
@[noinline] def f0 (a0 : UInt64) : (Array (UInt64 × Float)) :=
  let v0 : UInt16 := (((34766 : UInt16)).toUInt8).toUInt16
  let v1 : UInt16 := (v0 - v0)
  let v2 : (Array Pt) := ((#[] : Array Pt))
  let v3 : UInt8 := ((hRangeB (((((((ByteArray.emptyWithCapacity 4).push (132 : UInt8)).push (45 : UInt8))).set! ((a0) % 8).toNat (184 : UInt8))).set! ((((hRange (#[(9223372036854775808 : UInt64)] : Array UInt64) (609 : Nat) (385 : Nat) (281 : Nat)))) % 8).toNat (((⟨(2 : UInt64), (Float.ofBits 4607182418800017408), (96 : UInt8), (766 : Nat)⟩ : Pt)).c)) (if (if false then true else true) then (((864 : Nat) % (1180591620717411303424 + 671 : Nat))) else (((#[(0.0 : Float)] : Array Float)).size))))
  (if true then (if ((1.0e10 : Float) <= (Float.ofBits 1909160407)) then (((#[(((41409124530557488 : UInt64), (1.0e10 : Float)) : UInt64 × Float), (((2372701066 : UInt64), (1.0e10 : Float)) : UInt64 × Float)] : Array (UInt64 × Float))).push (((65535 : UInt64), (Float.ofNat 616)) : UInt64 × Float)) else (#[(((35485 : UInt64), (Float.ofNat 534)) : UInt64 × Float), (((7 : UInt64), (7.125 : Float)) : UInt64 × Float), (((17 : UInt64), (Float.ofNat 497)) : UInt64 × Float)] : Array (UInt64 × Float))) else (#[(((9223372036854775808 : UInt64), (Float.ofNat 810)) : UInt64 × Float), (((7 : UInt64), (3.0e-2 : Float)) : UInt64 × Float), (((58189996829378877 : UInt64), (Float.ofBits 4607182418800017408)) : UInt64 × Float)] : Array (UInt64 × Float)))

partial def l1 (i : UInt64) (n : UInt64) (acc : UInt16) (a0 : String) : UInt16 :=
  if i < n then l1 (i + 1) n (n).toUInt16 a0 else acc

@[noinline] def f1 (x : UInt64) (acc0 : UInt16) (a0 : String) : UInt16 := l1 0 (x % 12) acc0 a0

partial def l2 (i : UInt64) (n : UInt64) (acc : UInt64) (a0 : UInt8) (a1 : Bool) (a2 : Bool) : UInt64 :=
  if i < n then l2 (i + 1) n n a0 a1 a2 else acc

@[noinline] def f2 (x : UInt64) (acc0 : UInt64) (a0 : UInt8) (a1 : Bool) (a2 : Bool) : UInt64 := l2 0 (x % 12) acc0 a0 a1 a2

@[noinline] def f3 (a0 : Float) (a1 : (Array Pt)) (a2 : (Std.HashMap UInt64 UInt64)) : Nat :=
  let v0 : USize := ((((0 : UInt16)).toUSize >>> ((86 : UInt8)).toUSize) / ((2 : USize) &&& (114597177744784 : USize)))
  let v1 : UInt64 := ((hRange ((#[] : Array UInt64)) ((((#[a0, (Float.ofNat 449)] : Array Float))).size) (((((((FloatArray.emptyWithCapacity 4).push (3.0e-2 : Float)).push (Float.ofNat 565))).push (Float.ofBits 4300873))).size) (((({} : Std.HashMap UInt64 UInt64))).size)))
  let v2 : UInt64 := ((sShare (#[(713358493876 : UInt64), (48704 : UInt64), (0 : UInt64)] : Array UInt64) 0 (if true then (((#[] : Array UInt64)).size) else ((sPN 0 (1180591620717411303424 + 958 : Nat) ((952 : Nat), 1)))) (#[(4607182418800017408 : UInt64), (9221120237041090560 : UInt64)] : Array UInt64)))
  ((((sPtsSet ((((((#[] : Array Pt).push (⟨(40381 : UInt64), (Float.ofBits 9218868437227405312), (119 : UInt8), (1180591620717411303424 + 428 : Nat)⟩ : Pt)).push (⟨(13830554455654793216 : UInt64), (7.125 : Float), (35 : UInt8), (210 : Nat)⟩ : Pt)).push (⟨(13119440357794174250 : UInt64), (Float.ofBits 7), (86 : UInt8), (503 : Nat)⟩ : Pt))).push (⟨(256 : UInt64), (Float.ofNat 850), (116 : UInt8), (1180591620717411303424 + 245 : Nat)⟩ : Pt)) 0 v2))).size)

@[noinline] def f4 (a0 : (Option UInt64)) (a1 : USize) : Nat :=
  let v0 : (Array Pt) := ((((sPtsSet ((#[] : Array Pt)) 0 ((3645863966 : UInt32)).toUInt64))).push (if false then ({ (⟨(48588620127105537 : UInt64), (1.0e10 : Float), (101 : UInt8), (845 : Nat)⟩ : Pt) with a := (35 : UInt64) }) else ((⟨(9223372036854775808 : UInt64), (Float.ofBits 379159195734), (40 : UInt8), (200 : Nat)⟩ : Pt))))
  let v1 : UInt8 := ((234 : UInt8) % ((if true then (0 : UInt8) else (255 : UInt8)) <<< (a1).toUInt8))
  let v2 : (Array UInt64) := ((((#[] : Array UInt64))).push (((((#[(((4391199619373622 : UInt64), (Float.ofBits 255)) : UInt64 × Float), (((260513494657597 : UInt64), (Float.ofBits 14808504935686720745)) : UInt64 × Float)] : Array (UInt64 × Float)))).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0)))
  let v3 : UInt32 := ((if (a1 <= (9221120237041090560 : USize)) then ((256 : UInt16) * (1 : UInt16)) else ((1935797 : USize)).toUInt16)).toUInt32
  ((("abc")).length)

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {((f0 ((9844050077675057582 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 ((4294967295 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 ((29945265715524251 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 ((5581547530651694472 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 ((18442240474082181120 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 ((3 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 ((0 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 ((9211696109553244 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f1: {f1 ((12740 : UInt64) ^^^ z) ((47367 : UInt16) ^^^ z.toUInt16) ("??/" : String)}"
  IO.println s!"f1: {f1 ((254 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) ("??/" : String)}"
  IO.println s!"f1: {f1 ((238651049261346 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) ("" : String)}"
  IO.println s!"f1: {f1 ((21102 : UInt64) ^^^ z) ((56399 : UInt16) ^^^ z.toUInt16) ("a" : String)}"
  IO.println s!"f1: {f1 ((0 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) ("héllo" : String)}"
  IO.println s!"f1: {f1 ((33475693311584685 : UInt64) ^^^ z) ((35562 : UInt16) ^^^ z.toUInt16) ("" : String)}"
  IO.println s!"f1: {f1 ((120808577568311 : UInt64) ^^^ z) ((14076 : UInt16) ^^^ z.toUInt16) ("😀 x" : String)}"
  IO.println s!"f1: {f1 ((11319429670438 : UInt64) ^^^ z) ((101 : UInt16) ^^^ z.toUInt16) ("😀 x" : String)}"
  IO.println s!"f2: {f2 ((62431032619752992 : UInt64) ^^^ z) ((52318 : UInt64) ^^^ z) ((0 : UInt8) ^^^ z.toUInt8) (true != (z == 7)) (false != (z == 7))}"
  IO.println s!"f2: {f2 ((2 : UInt64) ^^^ z) ((11009224300615305628 : UInt64) ^^^ z) ((110 : UInt8) ^^^ z.toUInt8) (false != (z == 7)) (true != (z == 7))}"
  IO.println s!"f2: {f2 ((1 : UInt64) ^^^ z) ((67149383030037790 : UInt64) ^^^ z) ((61 : UInt8) ^^^ z.toUInt8) (false != (z == 7)) (true != (z == 7))}"
  IO.println s!"f2: {f2 ((1 : UInt64) ^^^ z) ((493991474751219872 : UInt64) ^^^ z) ((251 : UInt8) ^^^ z.toUInt8) (false != (z == 7)) (false != (z == 7))}"
  IO.println s!"f2: {f2 ((76888397115643 : UInt64) ^^^ z) ((256 : UInt64) ^^^ z) ((229 : UInt8) ^^^ z.toUInt8) (true != (z == 7)) (true != (z == 7))}"
  IO.println s!"f2: {f2 ((45084 : UInt64) ^^^ z) ((65535 : UInt64) ^^^ z) ((209 : UInt8) ^^^ z.toUInt8) (true != (z == 7)) (true != (z == 7))}"
  IO.println s!"f2: {f2 ((9218868437227405312 : UInt64) ^^^ z) ((11404 : UInt64) ^^^ z) ((204 : UInt8) ^^^ z.toUInt8) (false != (z == 7)) (true != (z == 7))}"
  IO.println s!"f2: {f2 ((18442240474082181120 : UInt64) ^^^ z) ((15367887283533081783 : UInt64) ^^^ z) ((157 : UInt8) ^^^ z.toUInt8) (true != (z == 7)) (true != (z == 7))}"
  IO.println s!"f3: {f3 (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)) (((#[] : Array Pt).push (⟨((267956496663120 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 56)).toBits ^^^ z)), ((244 : UInt8) ^^^ z.toUInt8), (530 + z.toNat : Nat)⟩ : Pt)).push (⟨((21089054537087663 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 24773499574644037)).toBits ^^^ z)), ((118 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 416 + z.toNat : Nat)⟩ : Pt)) ((({} : Std.HashMap UInt64 UInt64).insert ((18442240474082181120 : UInt64) ^^^ z) ((63534530977193643 : UInt64) ^^^ z)).insert ((1 : UInt64) ^^^ z) ((5465538 : UInt64) ^^^ z))}"
  IO.println s!"f3: {f3 (Float.ofBits (((7.125 : Float)).toBits ^^^ z)) (((#[] : Array Pt).push (⟨((701871537049 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (668 + z.toNat : Nat)⟩ : Pt)).push (⟨((54226588930866645 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 44819616435573)).toBits ^^^ z)), ((120 : UInt8) ^^^ z.toUInt8), (13 + z.toNat : Nat)⟩ : Pt)) ((({} : Std.HashMap UInt64 UInt64).insert ((18446744073709551615 : UInt64) ^^^ z) ((7122 : UInt64) ^^^ z)).insert ((2400895435258973 : UInt64) ^^^ z) ((38915 : UInt64) ^^^ z))}"
  IO.println s!"f3: {f3 (Float.ofBits (((Float.ofNat 233)).toBits ^^^ z)) ((((#[] : Array Pt).push (⟨((9221120237041090560 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 9221120237041090560)).toBits ^^^ z)), ((187 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 57 + z.toNat : Nat)⟩ : Pt)).push (⟨((10861382984752072428 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((164 : UInt8) ^^^ z.toUInt8), (48 + z.toNat : Nat)⟩ : Pt)).push (⟨((210 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 886)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (92 + z.toNat : Nat)⟩ : Pt)) ({} : Std.HashMap UInt64 UInt64)}"
  IO.println s!"f3: {f3 (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)) ((((#[] : Array Pt).push (⟨((9345041352256624520 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((4 : UInt8) ^^^ z.toUInt8), (756 + z.toNat : Nat)⟩ : Pt)).push (⟨((60367634242347869 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 2603067314)).toBits ^^^ z)), ((36 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 254 + z.toNat : Nat)⟩ : Pt)).push (⟨((78632298159183 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 0)).toBits ^^^ z)), ((232 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 986 + z.toNat : Nat)⟩ : Pt)) (((({} : Std.HashMap UInt64 UInt64).insert ((188331064194773 : UInt64) ^^^ z) ((751726930896 : UInt64) ^^^ z)).insert ((99617231024874 : UInt64) ^^^ z) ((0 : UInt64) ^^^ z)).insert ((177922599 : UInt64) ^^^ z) ((574170495 : UInt64) ^^^ z))}"
  IO.println s!"f3: {f3 (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)) (((#[] : Array Pt).push (⟨((4294967295 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((50 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 695 + z.toNat : Nat)⟩ : Pt)).push (⟨((141 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 272)).toBits ^^^ z)), ((123 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 188 + z.toNat : Nat)⟩ : Pt)) (((({} : Std.HashMap UInt64 UInt64).insert ((7 : UInt64) ^^^ z) ((18446744073709551615 : UInt64) ^^^ z)).insert ((2064769 : UInt64) ^^^ z) ((10319 : UInt64) ^^^ z)).insert ((16159972780809607257 : UInt64) ^^^ z) ((31403 : UInt64) ^^^ z))}"
  IO.println s!"f3: {f3 (Float.ofBits (((Float.ofNat 301)).toBits ^^^ z)) ((#[] : Array Pt).push (⟨((42127 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4607182418800017408)).toBits ^^^ z)), ((252 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 610 + z.toNat : Nat)⟩ : Pt)) ((({} : Std.HashMap UInt64 UInt64).insert ((254 : UInt64) ^^^ z) ((243974397 : UInt64) ^^^ z)).insert ((3 : UInt64) ^^^ z) ((31 : UInt64) ^^^ z))}"
  IO.println s!"f3: {f3 (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)) (#[] : Array Pt) (((({} : Std.HashMap UInt64 UInt64).insert ((2 : UInt64) ^^^ z) ((13731179464465464 : UInt64) ^^^ z)).insert ((190457157238528 : UInt64) ^^^ z) ((4845873199050653696 : UInt64) ^^^ z)).insert ((3142369777567586178 : UInt64) ^^^ z) ((0 : UInt64) ^^^ z))}"
  IO.println s!"f3: {f3 (Float.ofBits (((Float.ofNat 488)).toBits ^^^ z)) ((#[] : Array Pt).push (⟨((30162762498 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 67)).toBits ^^^ z)), ((175 : UInt8) ^^^ z.toUInt8), (388 + z.toNat : Nat)⟩ : Pt)) (((({} : Std.HashMap UInt64 UInt64).insert ((378977 : UInt64) ^^^ z) ((224 : UInt64) ^^^ z)).insert ((18446744073709551615 : UInt64) ^^^ z) ((13651 : UInt64) ^^^ z)).insert ((4294967295 : UInt64) ^^^ z) ((7092 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (none : Option UInt64) ((1805292298 : USize) ^^^ z.toUSize)}"
  IO.println s!"f4: {f4 (some ((105942359620497 : UInt64) ^^^ z) : Option UInt64) ((55022754740501137 : USize) ^^^ z.toUSize)}"
  IO.println s!"f4: {f4 (some ((9223372036854775808 : UInt64) ^^^ z) : Option UInt64) ((818165440994 : USize) ^^^ z.toUSize)}"
  IO.println s!"f4: {f4 (none : Option UInt64) ((918876196404 : USize) ^^^ z.toUSize)}"
  IO.println s!"f4: {f4 (some ((255 : UInt64) ^^^ z) : Option UInt64) ((49258649847351933 : USize) ^^^ z.toUSize)}"
  IO.println s!"f4: {f4 (none : Option UInt64) ((708231372733 : USize) ^^^ z.toUSize)}"
  IO.println s!"f4: {f4 (some ((7 : UInt64) ^^^ z) : Option UInt64) ((47041912680775 : USize) ^^^ z.toUSize)}"
  IO.println s!"f4: {f4 (none : Option UInt64) ((4294967295 : USize) ^^^ z.toUSize)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
