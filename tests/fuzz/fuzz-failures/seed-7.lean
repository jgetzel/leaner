-- decls: f0 f1 f2 f3 hApp hAppF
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
structure HFn where
  f : UInt64 → UInt64
  s : String
@[noinline] def hMkFn (a : UInt64) (s : String) : HFn := ⟨fun x => x * a + s.length.toUInt64, s⟩
@[noinline] def hRun (h : HFn) (x : UInt64) : UInt64 := h.f (h.f x) + h.s.utf8ByteSize.toUInt64
@[noinline] partial def hCnt (n i acc : Nat) : Nat :=
  if i < n % 12 then hCnt n (i + 1) (acc + i * n) else acc
set_option linter.unusedVariables false
@[noinline] def f0 (x : UInt64) (r : IO.Ref (Array Q)) (cell : IO.Ref UInt64) (msg : String)  : IO (Array Q) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + i)
    if (((((4845873199050653696 : UInt64)).toInt64 <<< ((75 : UInt64)).toInt64) < (((2 : UInt64)).toInt64 ||| ((536991902482 : UInt64)).toInt64))) && i % 5 == 5 then throw (IO.userError msg)
    let acc ← r.get
    r.set (((((if true then acc else (#[(⟨(2 : UInt64), (Float.ofNat 406), (255 : UInt8), true⟩ : Q)] : Array Q))).swapIfInBounds ((i) % 8).toNat (((((((#[(64385 : UInt64)] : Array UInt64)).filter (fun (lv : UInt64) => lv % (i ||| 1) != 0)).map (· * i)).foldl (· + ·) 0)) % 8).toNat)).swapIfInBounds (((265429093555411 : UInt64)) % 8).toNat (((256 : UInt64)) % 8).toNat)
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (x : UInt64) (r : IO.Ref (Array Int64)) (cell : IO.Ref UInt64) (msg : String)  : IO (Array Int64) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (if ((43918 : UInt16) == (16325 : UInt16)) then i else (((([(10318122273626255889 : UInt64), (59223 : UInt64), (4294967295 : UInt64)] : List UInt64)).foldl (· + ·) 0))))
    if ((((61103 : USize)).toUInt64 != (if true then i else i))) && i % 5 == 5 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : (UInt64 × Float) := ((((((#[(((38 : UInt64), (Float.ofNat 713)) : UInt64 × Float), (((9221120237041090560 : UInt64), (1.0e10 : Float)) : UInt64 × Float)] : Array (UInt64 × Float)))).push (if false then (((4845873199050653696 : UInt64), (Float.ofNat 909)) : UInt64 × Float) else (((928065307 : UInt64), (Float.ofNat 441)) : UInt64 × Float))))[((((if true then (Float.ofBits 6448061714712630) else (Float.ofBits 31872158347610344))).toBits) % 8).toNat]!)
    let v1 : USize := (((((⟨(1 : UInt64), (Float.ofNat 160), (81 : UInt8), (726 : Nat)⟩ : Pt)).b)).toUSize ^^^ (((Float32.ofBits 4294967295)).toUSize ||| ((9223372036854775808 : USize) ||| (15384578 : USize))))
    r.set acc
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (x : UInt64) (r : IO.Ref UInt32) (cell : IO.Ref UInt64) (msg : String)  : IO UInt32 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + i)
    if (true) && i % 5 == 3 then throw (IO.userError msg)
    let acc ← r.get
    r.set (if (((if true then (1180591620717411303424 + 271 : Nat) else (1180591620717411303424 + 981 : Nat)) == (698 : Nat))) then acc else acc)
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f3 (a0 : Int32) (a1 : UInt32) (a2 : UInt64) : Q :=
  let v0 : Float32 := (if (if (if true then false else false) then (if false then true else true) else ((("k\n\"" : String) == ("héllo" : String)))) then (Float32.ofNat 716) else (Float32.sqrt ((63943 : USize)).toFloat32))
  let v1 : (Array Float) := (((((((#[] : Array Float)).set! (((6363776758463469773 : UInt64)) % 8).toNat (Float.ofBits 10609223344408733608))).set! ((a2) % 8).toNat ((((((FloatArray.emptyWithCapacity 4).push (Float.ofNat 371)).push (Float.ofBits 9221120237041090560)).push (3.0e-2 : Float)))[((a2) % 8).toNat]!))).push ((hAppF (hMix (if false then (1 : UInt8) else (23 : UInt8)) (((((#[] : Array UInt64)).map (· + (11241011 : UInt64))).foldl (fun (lc : Nat) (lv : UInt64) => if lv % 2 == 0 then lc + 1 else lc) 0))) (((#[] : Array Float))[((a2) % 8).toNat]!))))
  let v2 : UInt16 := (if false then (((0 : UInt16) >>> (58645 : UInt16)) ||| (if false then (4802 : UInt16) else (2 : UInt16))) else (((3 : UInt64) ||| a2)).toUInt16)
  let v3 : Int16 := ((((#[(2.5 : Float32), (Float32.ofBits 4294967295), (Float32.ofBits 759719077)] : Array Float32))[(((((((#[] : Array UInt64)).filter (fun (lv : UInt64) => lv % (a2 ||| 1) != 0)).map (· * a2)).foldl (· + ·) 0)) % 8).toNat]!)).toInt16
  (if ((v3).toInt8 != (if true then ((138 : UInt8)).toInt8 else ((255 : UInt8)).toInt8)) then (((((#[(⟨(492730196336 : UInt64), (Float.ofBits 13830554455654793216), (255 : UInt8), false⟩ : Q)] : Array Q) ++ (#[(⟨(1096473585742 : UInt64), (Float.ofNat 573), (7 : UInt8), true⟩ : Q), (⟨(255 : UInt64), (1.0e10 : Float), (0 : UInt8), true⟩ : Q), (⟨(13830554455654793216 : UInt64), (Float.ofNat 130), (196 : UInt8), true⟩ : Q)] : Array Q))))[(((((("" : String)).utf8ByteSize.toUInt64))) % 8).toNat]!) else (if (a0 < ((0 : UInt32)).toInt32) then ((⟨a2, (Float.ofNat 577), (0 : UInt8), true⟩ : Q)) else (((#[] : Array Q))[((a2) % 8).toNat]!)))

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef (#[(⟨((862456300709514699 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q), (⟨((66282560884941102 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q)
  let c ← IO.mkRef ((18171413296180845984 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((5690027104652 : UInt64) ^^^ z) r c "boom" ).toList.map Q.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Q.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨((69319858679138487 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((142 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((6298723 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 205)).toBits ^^^ z)), ((119 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q)
  let c ← IO.mkRef ((3667198153 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((1 : UInt64) ^^^ z) r c "boom" ).toList.map Q.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Q.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨((9218868437227405312 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((253 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q), (⟨((1970856752 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q), (⟨((59347635197917995 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 5073565)).toBits ^^^ z)), ((3 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q)
  let c ← IO.mkRef ((383870406 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" ).toList.map Q.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Q.show)} cell {← c.get}"
  let r ← IO.mkRef (#[] : Array Q)
  let c ← IO.mkRef ((3 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((7 : UInt64) ^^^ z) r c "boom" ).toList.map Q.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Q.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨((516504545075 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 693)).toBits ^^^ z)), ((136 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q), (⟨((7913106 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 53075945397779)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q)
  let c ← IO.mkRef ((9223372036854775808 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((255 : UInt64) ^^^ z) r c "boom" ).toList.map Q.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Q.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨((58 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 321)).toBits ^^^ z)), ((125 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((67399198 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((253 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((1632049276 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((117 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q)
  let c ← IO.mkRef ((255 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((3 : UInt64) ^^^ z) r c "boom" ).toList.map Q.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Q.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨((9218868437227405312 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 2324664079223)).toBits ^^^ z)), ((21 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((3360186350 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 8769236282188747124)).toBits ^^^ z)), ((142 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q)
  let c ← IO.mkRef ((15004746 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((43871 : UInt64) ^^^ z) r c "boom" ).toList.map Q.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Q.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨((56128 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 879)).toBits ^^^ z)), ((18 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((513824232483 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 0)).toBits ^^^ z)), ((160 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((47859738110775670 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((248 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q)
  let c ← IO.mkRef ((9218868437227405312 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" ).toList.map Q.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Q.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(((2 : UInt64) ^^^ z)).toInt64] : Array Int64)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((63209561291262413 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (#[(((226 : UInt64) ^^^ z)).toInt64, (((18446744073709551615 : UInt64) ^^^ z)).toInt64, (((9986115361920573365 : UInt64) ^^^ z)).toInt64] : Array Int64)
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((20660384050714 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (#[] : Array Int64)
  let c ← IO.mkRef ((980098 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((836616138 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (#[(((917713311243 : UInt64) ^^^ z)).toInt64] : Array Int64)
  let c ← IO.mkRef ((4294967295 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((162 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (#[(((4845873199050653696 : UInt64) ^^^ z)).toInt64, (((3682 : UInt64) ^^^ z)).toInt64, (((123083694 : UInt64) ^^^ z)).toInt64] : Array Int64)
  let c ← IO.mkRef ((178801354973872 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((4294967295 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (#[(((9223372036854775808 : UInt64) ^^^ z)).toInt64, (((70024372767592837 : UInt64) ^^^ z)).toInt64, (((255 : UInt64) ^^^ z)).toInt64] : Array Int64)
  let c ← IO.mkRef ((25165614606590852 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (#[(((97511464616268 : UInt64) ^^^ z)).toInt64, (((244 : UInt64) ^^^ z)).toInt64] : Array Int64)
  let c ← IO.mkRef ((244 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((255 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (#[(((194 : UInt64) ^^^ z)).toInt64, (((16264033 : UInt64) ^^^ z)).toInt64] : Array Int64)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((152 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((3950498306 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((3413651834 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((2885194380 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((879315022 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((361004543066 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((224 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((36816 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((14597801519049 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((2588692609 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((12383404 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((28048 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((51074655216894314 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((3684986 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((4160458520 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((416107350881 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((892023 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((23496 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((3 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((5108673 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((2616863206 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((2050898529 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((2825 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  IO.println s!"f3: {(f3 (((1176300843 : UInt32) ^^^ z.toUInt32)).toInt32 ((256 : UInt32) ^^^ z.toUInt32) ((193 : UInt64) ^^^ z)).show}"
  IO.println s!"f3: {(f3 (((12831054 : UInt32) ^^^ z.toUInt32)).toInt32 ((7 : UInt32) ^^^ z.toUInt32) ((12182113135629585128 : UInt64) ^^^ z)).show}"
  IO.println s!"f3: {(f3 (((172997700 : UInt32) ^^^ z.toUInt32)).toInt32 ((76 : UInt32) ^^^ z.toUInt32) ((59802081171351598 : UInt64) ^^^ z)).show}"
  IO.println s!"f3: {(f3 (((327312541 : UInt32) ^^^ z.toUInt32)).toInt32 ((148718274 : UInt32) ^^^ z.toUInt32) ((68989064129758160 : UInt64) ^^^ z)).show}"
  IO.println s!"f3: {(f3 (((3128336994 : UInt32) ^^^ z.toUInt32)).toInt32 ((65535 : UInt32) ^^^ z.toUInt32) ((3 : UInt64) ^^^ z)).show}"
  IO.println s!"f3: {(f3 (((0 : UInt32) ^^^ z.toUInt32)).toInt32 ((3721270597 : UInt32) ^^^ z.toUInt32) ((2 : UInt64) ^^^ z)).show}"
  IO.println s!"f3: {(f3 (((3136927004 : UInt32) ^^^ z.toUInt32)).toInt32 ((4294967295 : UInt32) ^^^ z.toUInt32) ((1274177336 : UInt64) ^^^ z)).show}"
  IO.println s!"f3: {(f3 (((17285 : UInt32) ^^^ z.toUInt32)).toInt32 ((0 : UInt32) ^^^ z.toUInt32) ((7 : UInt64) ^^^ z)).show}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
