-- decls: f0 f1 f2 f3 f4 hApp hAppF
import Std.Data.HashMap
structure Pt where
  a : UInt64
  b : Float
  c : UInt8
  n : Nat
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
@[noinline] partial def hCnt (n i acc : Nat) : Nat :=
  if i < n % 12 then hCnt n (i + 1) (acc + i * n) else acc
set_option linter.unusedVariables false
partial def l0 (i : UInt64) (n : UInt64) (acc : Int64) (a0 : FloatArray) (a1 : (List UInt64)) : Int64 :=
  let v0 : Pt := ((⟨i, (3.0e-2 : Float), ((if false then ((161 : UInt8)).toInt8 else ((7 : UInt8)).toInt8)).toUInt8, (((((#[(Float32.ofNat 621), (Float32.ofNat 743), (7.125 : Float32)] : Array Float32)).push (Float32.ofBits 3529193060))).size)⟩ : Pt))
  if i < n then l0 (i + 1) n ((-((0.0 : Float32)).toInt64) * acc) a0 a1 else acc

@[noinline] def f0 (x : UInt64) (acc0 : Int64) (a0 : FloatArray) (a1 : (List UInt64)) : Int64 := l0 0 (x % 12) acc0 a0 a1

@[noinline] def f1 (a0 : Pt) : UInt64 :=
  let v0 : Int32 := ((53971 : UInt32)).toInt32
  let v1 : UInt8 := ((((2 : USize) ^^^ (18446744073709551615 : USize))).toUInt32).toUInt8
  let v2 : (Array Int64) := (((((#[] : Array Int64) ++ (if true then (#[] : Array Int64) else (#[((97937826367539 : UInt64)).toInt64, ((42682840182498357 : UInt64)).toInt64] : Array Int64)))) ++ (((((#[((13830554455654793216 : UInt64)).toInt64, ((14011 : UInt64)).toInt64, ((13830554455654793216 : UInt64)).toInt64] : Array Int64)).set! (((58152024791523290 : UInt64)) % 8).toNat ((4604483 : UInt64)).toInt64)).push ((3875936418182074818 : UInt64)).toInt64)))
  ((((((([(249114617445127 : UInt64)] : List UInt64)).reverse) ++ (if false then ([(467544401307 : UInt64)] : List UInt64) else ([(148 : UInt64), (65535 : UInt64), (54 : UInt64)] : List UInt64))))).headD (if ((256 : USize) < (5681154241035772907 : USize)) then (7 : UInt64) else ((4607182418800017408 : UInt64) >>> (1014961397923 : UInt64))))

@[noinline] def f2 (x : UInt64) (r : IO.Ref V) (cell : IO.Ref UInt64) (msg : String) (a0 : (Array (UInt64 × Float))) : IO V := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (129517347381192 : UInt64))
    if (false) && i % 5 == 1 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : USize := (if (if true then true else (((3665271295 : UInt32)).toInt32 != ((6350 : UInt32)).toInt32)) then ((1554189821 : UInt32)).toUSize else (((68554998361346829 : USize) - (969138905726521470 : USize)) / (255 : USize)))
    let v1 : (Array Float) := (((if (if false then false else false) then (((#[(1.0e10 : Float), (2.5 : Float), (Float.ofBits 4031017255253279679)] : Array Float)).pop) else (#[(Float.ofBits 18442240474082181120)] : Array Float))).pop)
    r.set ({ acc with x := ((v0 / v0)).toFloat32 })
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

partial def l3 (i : UInt64) (n : UInt64) (acc : V) (a0 : (Array Float)) : V :=
  if i < n then l3 (i + 1) n ({ ({ ({ acc with x := (Float32.ofNat 705) }) with x := (if false then (Float32.ofBits 512934995) else (Float32.ofNat 11)) }) with x := ((if true then (Float32.ofNat 43) else (Float32.ofNat 114)) - ((0 : UInt16)).toFloat32) }) a0 else acc

@[noinline] def f3 (x : UInt64) (acc0 : V) (a0 : (Array Float)) : V := l3 0 (x % 12) acc0 a0

partial def l4 (i : UInt64) (n : UInt64) (acc : UInt16) (a0 : Float32) (a1 : UInt8) : UInt16 :=
  let v0 : (Array Int64) := (((((#[((199523169533567 : UInt64)).toInt64, ((13830554455654793216 : UInt64)).toInt64, ((6501548043619451581 : UInt64)).toInt64] : Array Int64)).set! ((((hApp (hAdd3 n 1) n))) % 8).toNat (((4845873199050653696 : UInt64)).toInt64 <<< ((4588108 : UInt64)).toInt64))).push ((70987647825306275 : UInt64)).toInt64)
  let v1 : Bool := (a1 != a1)
  if i < n then l4 (i + 1) n (61741 : UInt16) a0 a1 else acc

@[noinline] def f4 (x : UInt64) (acc0 : UInt16) (a0 : Float32) (a1 : UInt8) : UInt16 := l4 0 (x % 12) acc0 a0 a1

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {f0 ((15572781 : UInt64) ^^^ z) (((63238 : UInt64) ^^^ z)).toInt64 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) ([((13796056636651 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ((2 : UInt64) ^^^ z) (((1542680620 : UInt64) ^^^ z)).toInt64 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 2)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 13830554455654793216)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 746)).toBits ^^^ z))) ([((10466 : UInt64) ^^^ z), ((918482307533 : UInt64) ^^^ z), ((490763638441 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ((15582147108723992626 : UInt64) ^^^ z) (((1751615349 : UInt64) ^^^ z)).toInt64 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 846)).toBits ^^^ z))) ([((7 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ((124794177456546 : UInt64) ^^^ z) (((12942946 : UInt64) ^^^ z)).toInt64 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 221)).toBits ^^^ z))) ([((256 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ((8570776703288037454 : UInt64) ^^^ z) (((859813 : UInt64) ^^^ z)).toInt64 (FloatArray.emptyWithCapacity 4) ([((125192835173999 : UInt64) ^^^ z), ((68267324941299439 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ((193 : UInt64) ^^^ z) (((186 : UInt64) ^^^ z)).toInt64 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 50)).toBits ^^^ z))).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))) ([((45673550636522322 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ((3 : UInt64) ^^^ z) (((15738 : UInt64) ^^^ z)).toInt64 (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 1)).toBits ^^^ z))).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) ([((425940990563 : UInt64) ^^^ z), ((92932158482 : UInt64) ^^^ z), ((65778207941190447 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ((45096904746254983 : UInt64) ^^^ z) (((1005619214656 : UInt64) ^^^ z)).toInt64 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 9223372036854775808)).toBits ^^^ z))).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))).push (Float.ofBits (((2.5 : Float)).toBits ^^^ z))) ([] : List UInt64)}"
  IO.println s!"f1: {f1 (⟨((9221120237041090560 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 276)).toBits ^^^ z)), ((232 : UInt8) ^^^ z.toUInt8), (145 + z.toNat : Nat)⟩ : Pt)}"
  IO.println s!"f1: {f1 (⟨((0 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4253982378)).toBits ^^^ z)), ((166 : UInt8) ^^^ z.toUInt8), (7 + z.toNat : Nat)⟩ : Pt)}"
  IO.println s!"f1: {f1 (⟨((50916017632026374 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((37 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 408 + z.toNat : Nat)⟩ : Pt)}"
  IO.println s!"f1: {f1 (⟨((1701185654 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 18446744073709551615)).toBits ^^^ z)), ((63 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 548 + z.toNat : Nat)⟩ : Pt)}"
  IO.println s!"f1: {f1 (⟨((35228 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 185)).toBits ^^^ z)), ((211 : UInt8) ^^^ z.toUInt8), (206 + z.toNat : Nat)⟩ : Pt)}"
  IO.println s!"f1: {f1 (⟨((236895077881 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((223 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 876 + z.toNat : Nat)⟩ : Pt)}"
  IO.println s!"f1: {f1 (⟨((270033493575200 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 56)).toBits ^^^ z)), ((199 : UInt8) ^^^ z.toUInt8), (71 + z.toNat : Nat)⟩ : Pt)}"
  IO.println s!"f1: {f1 (⟨((503943 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((21 : UInt8) ^^^ z.toUInt8), (360 + z.toNat : Nat)⟩ : Pt)}"
  let r ← IO.mkRef (⟨(Float32.ofBits (((Float32.ofNat 99)).toBits ^^^ z.toUInt32)), (((0 : UInt32) ^^^ z.toUInt32)).toInt32, (((253 : UInt8) ^^^ z.toUInt8)).toInt8, ((16906 : UInt16) ^^^ z.toUInt16)⟩ : V)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" (#[((((21756715760665386 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((0 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 65535)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))).show}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(Float32.ofBits (((Float32.ofBits 453962409)).toBits ^^^ z.toUInt32)), (((2583428468 : UInt32) ^^^ z.toUInt32)).toInt32, (((213 : UInt8) ^^^ z.toUInt8)).toInt8, ((62889 : UInt16) ^^^ z.toUInt16)⟩ : V)
  let c ← IO.mkRef ((201664725650088 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((967738455454 : UInt64) ^^^ z) r c "boom" (#[((((4845873199050653696 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 11972099)).toBits ^^^ z))) : UInt64 × Float), ((((68361810868778453 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))).show}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)), (((14886245 : UInt32) ^^^ z.toUInt32)).toInt32, (((102 : UInt8) ^^^ z.toUInt8)).toInt8, ((41483 : UInt16) ^^^ z.toUInt16)⟩ : V)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((11344834050261862388 : UInt64) ^^^ z) r c "boom" (#[((((3196468120 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 622)).toBits ^^^ z))) : UInt64 × Float), ((((600964524866 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 18446744073709551615)).toBits ^^^ z))) : UInt64 × Float), ((((14927307828440312279 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 991)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))).show}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (((65030243 : UInt32) ^^^ z.toUInt32)).toInt32, (((0 : UInt8) ^^^ z.toUInt8)).toInt8, ((8224 : UInt16) ^^^ z.toUInt16)⟩ : V)
  let c ← IO.mkRef ((36895947329140199 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((230 : UInt64) ^^^ z) r c "boom" (#[((((256 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((777210348572 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 6)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))).show}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)), (((256 : UInt32) ^^^ z.toUInt32)).toInt32, (((65 : UInt8) ^^^ z.toUInt8)).toInt8, ((0 : UInt16) ^^^ z.toUInt16)⟩ : V)
  let c ← IO.mkRef ((4294967295 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((39543 : UInt64) ^^^ z) r c "boom" (#[((((23082275574771840 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((8945967 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 32587384188181835)).toBits ^^^ z))) : UInt64 × Float), ((((145820900349757 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 855)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))).show}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(Float32.ofBits (((Float32.ofBits 7)).toBits ^^^ z.toUInt32)), (((12019 : UInt32) ^^^ z.toUInt32)).toInt32, (((82 : UInt8) ^^^ z.toUInt8)).toInt8, ((44592 : UInt16) ^^^ z.toUInt16)⟩ : V)
  let c ← IO.mkRef ((16464486254705635207 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" (#[] : Array (UInt64 × Float))).show}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(Float32.ofBits (((Float32.ofNat 419)).toBits ^^^ z.toUInt32)), (((29685 : UInt32) ^^^ z.toUInt32)).toInt32, (((142 : UInt8) ^^^ z.toUInt8)).toInt8, ((38557 : UInt16) ^^^ z.toUInt16)⟩ : V)
  let c ← IO.mkRef ((15932450317343006 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((2485545745 : UInt64) ^^^ z) r c "boom" (#[((((47100 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 660)).toBits ^^^ z))) : UInt64 × Float), ((((0 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 391)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))).show}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (((2432040 : UInt32) ^^^ z.toUInt32)).toInt32, (((81 : UInt8) ^^^ z.toUInt8)).toInt8, ((0 : UInt16) ^^^ z.toUInt16)⟩ : V)
  let c ← IO.mkRef ((289096563284 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((995957184844 : UInt64) ^^^ z) r c "boom" (#[((((202588625858109 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 2988333531)).toBits ^^^ z))) : UInt64 × Float), ((((9223372036854775808 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))).show}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).show} cell {← c.get}"
  IO.println s!"f3: {(f3 ((214 : UInt64) ^^^ z) (⟨(Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)), (((15634587 : UInt32) ^^^ z.toUInt32)).toInt32, (((144 : UInt8) ^^^ z.toUInt8)).toInt8, ((26730 : UInt16) ^^^ z.toUInt16)⟩ : V) (#[(Float.ofBits (((Float.ofBits 65535)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 521)).toBits ^^^ z))] : Array Float)).show}"
  IO.println s!"f3: {(f3 ((233 : UInt64) ^^^ z) (⟨(Float32.ofBits (((Float32.ofNat 720)).toBits ^^^ z.toUInt32)), (((59022 : UInt32) ^^^ z.toUInt32)).toInt32, (((0 : UInt8) ^^^ z.toUInt8)).toInt8, ((53904 : UInt16) ^^^ z.toUInt16)⟩ : V) (#[(Float.ofBits (((Float.ofNat 762)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 699)).toBits ^^^ z))] : Array Float)).show}"
  IO.println s!"f3: {(f3 ((195339 : UInt64) ^^^ z) (⟨(Float32.ofBits (((Float32.ofBits 65535)).toBits ^^^ z.toUInt32)), (((1458605264 : UInt32) ^^^ z.toUInt32)).toInt32, (((42 : UInt8) ^^^ z.toUInt8)).toInt8, ((0 : UInt16) ^^^ z.toUInt16)⟩ : V) (#[(Float.ofBits (((Float.ofNat 508)).toBits ^^^ z))] : Array Float)).show}"
  IO.println s!"f3: {(f3 ((13472741 : UInt64) ^^^ z) (⟨(Float32.ofBits (((Float32.ofNat 737)).toBits ^^^ z.toUInt32)), (((2262252388 : UInt32) ^^^ z.toUInt32)).toInt32, (((157 : UInt8) ^^^ z.toUInt8)).toInt8, ((10576 : UInt16) ^^^ z.toUInt16)⟩ : V) (#[(Float.ofBits (((Float.ofBits 18075084286381403464)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 71820065223471977)).toBits ^^^ z))] : Array Float)).show}"
  IO.println s!"f3: {(f3 ((256 : UInt64) ^^^ z) (⟨(Float32.ofBits (((Float32.ofNat 56)).toBits ^^^ z.toUInt32)), (((2808 : UInt32) ^^^ z.toUInt32)).toInt32, (((248 : UInt8) ^^^ z.toUInt8)).toInt8, ((65535 : UInt16) ^^^ z.toUInt16)⟩ : V) (#[(Float.ofBits (((Float.ofBits 4607182418800017408)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 9221120237041090560)).toBits ^^^ z))] : Array Float)).show}"
  IO.println s!"f3: {(f3 ((16316236543627 : UInt64) ^^^ z) (⟨(Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)), (((164 : UInt32) ^^^ z.toUInt32)).toInt32, (((0 : UInt8) ^^^ z.toUInt8)).toInt8, ((0 : UInt16) ^^^ z.toUInt16)⟩ : V) (#[(Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))] : Array Float)).show}"
  IO.println s!"f3: {(f3 ((899795342206 : UInt64) ^^^ z) (⟨(Float32.ofBits (((Float32.ofNat 651)).toBits ^^^ z.toUInt32)), (((25648 : UInt32) ^^^ z.toUInt32)).toInt32, (((54 : UInt8) ^^^ z.toUInt8)).toInt8, ((20231 : UInt16) ^^^ z.toUInt16)⟩ : V) (#[(Float.ofBits (((7.125 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 226)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 26157)).toBits ^^^ z))] : Array Float)).show}"
  IO.println s!"f3: {(f3 ((6523071 : UInt64) ^^^ z) (⟨(Float32.ofBits (((Float32.ofNat 157)).toBits ^^^ z.toUInt32)), (((157 : UInt32) ^^^ z.toUInt32)).toInt32, (((206 : UInt8) ^^^ z.toUInt8)).toInt8, ((256 : UInt16) ^^^ z.toUInt16)⟩ : V) (#[(Float.ofBits (((Float.ofNat 920)).toBits ^^^ z))] : Array Float)).show}"
  IO.println s!"f4: {f4 ((3470822086 : UInt64) ^^^ z) ((52477 : UInt16) ^^^ z.toUInt16) (Float32.ofBits (((Float32.ofBits 1081652495)).toBits ^^^ z.toUInt32)) ((158 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f4: {f4 ((13830554455654793216 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)) ((25 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f4: {f4 ((4294967295 : UInt64) ^^^ z) ((8573 : UInt16) ^^^ z.toUInt16) (Float32.ofBits (((Float32.ofBits 3)).toBits ^^^ z.toUInt32)) ((242 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f4: {f4 ((180 : UInt64) ^^^ z) ((65535 : UInt16) ^^^ z.toUInt16) (Float32.ofBits (((Float32.ofNat 162)).toBits ^^^ z.toUInt32)) ((55 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f4: {f4 ((0 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) (Float32.ofBits (((Float32.ofNat 549)).toBits ^^^ z.toUInt32)) ((111 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f4: {f4 ((4294967295 : UInt64) ^^^ z) ((29150 : UInt16) ^^^ z.toUInt16) (Float32.ofBits (((Float32.ofBits 3850679310)).toBits ^^^ z.toUInt32)) ((65 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f4: {f4 ((57753079169577348 : UInt64) ^^^ z) ((56854 : UInt16) ^^^ z.toUInt16) (Float32.ofBits (((Float32.ofNat 413)).toBits ^^^ z.toUInt32)) ((81 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f4: {f4 ((26462 : UInt64) ^^^ z) ((3311 : UInt16) ^^^ z.toUInt16) (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)) ((244 : UInt8) ^^^ z.toUInt8)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
