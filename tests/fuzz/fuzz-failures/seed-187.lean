-- decls: f0 f1 hApp hAppF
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
@[noinline] def f0 (x : UInt64) (r : IO.Ref (UInt64 × Float)) (cell : IO.Ref UInt64) (msg : String) (a0 : FloatArray) : IO (UInt64 × Float) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (i * (((Array.zipWith (· * ·) (#[] : Array UInt64) (#[(4294967295 : UInt64), (60840 : UInt64), (12725210 : UInt64)] : Array UInt64)).foldl (· ^^^ ·) 7))))
    if ((((4806309427829385637 : UInt64)).toInt64 == (((394374282 : UInt32)).toInt32).toInt64)) && i % 5 == 0 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : (Array Q) := (#[(⟨(4845873199050653696 : UInt64), (Float.ofNat 150), (0 : UInt8), false⟩ : Q), (⟨(43013 : UInt64), (Float.ofNat 364), (63 : UInt8), true⟩ : Q), (⟨(4147271 : UInt64), (Float.ofBits 47255999964286), (0 : UInt8), false⟩ : Q)] : Array Q)
    r.set ((((if ((21549 : UInt16) <= (3 : UInt16)) then acc else acc)).1 + ((if false then (Float32.ofBits 200) else (Float32.ofNat 411))).toUInt64, ((if ((21549 : UInt16) <= (3 : UInt16)) then acc else acc)).2))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

partial def l1 (i : UInt64) (n : UInt64) (acc : (Array Float)) (a0 : (Array (UInt64 × Float))) (a1 : Bool) (a2 : UInt16) : (Array Float) :=
  if i < n then l1 (i + 1) n acc a0 a1 a2 else acc

@[noinline] def f1 (x : UInt64) (acc0 : (Array Float)) (a0 : (Array (UInt64 × Float))) (a1 : Bool) (a2 : UInt16) : (Array Float) := l1 0 (x % 12) acc0 a0 a1 a2

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef ((((476271859668 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((144734316897901 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((65535 : UInt64) ^^^ z) r c "boom" ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 122)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 5)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 232)).toBits ^^^ z)))).1, (← f0 ((65535 : UInt64) ^^^ z) r c "boom" ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 122)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 5)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 232)).toBits ^^^ z)))).2.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((1485575495 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4079385205)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((1970343159 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((3 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 735)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 150)).toBits ^^^ z)))).1, (← f0 ((3 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 735)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 150)).toBits ^^^ z)))).2.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((158893509319 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4484)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((1 : UInt64) ^^^ z) r c "boom" (FloatArray.emptyWithCapacity 4)).1, (← f0 ((1 : UInt64) ^^^ z) r c "boom" (FloatArray.emptyWithCapacity 4)).2.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((28331 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 769)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((622497263341 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((152 : UInt64) ^^^ z) r c "boom" (FloatArray.emptyWithCapacity 4)).1, (← f0 ((152 : UInt64) ^^^ z) r c "boom" (FloatArray.emptyWithCapacity 4)).2.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((178264946793704 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 812735166299)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((16258944786343971 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((13701907 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 893)).toBits ^^^ z)))).1, (← f0 ((13701907 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 893)).toBits ^^^ z)))).2.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((695114278493 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 44421665024369)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((12073419 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((30569 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 733568889594)).toBits ^^^ z))).push (Float.ofBits (((2.5 : Float)).toBits ^^^ z)))).1, (← f0 ((30569 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 733568889594)).toBits ^^^ z))).push (Float.ofBits (((2.5 : Float)).toBits ^^^ z)))).2.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((64782291143013 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((10303316267005197 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((1 : UInt64) ^^^ z) r c "boom" (FloatArray.emptyWithCapacity 4)).1, (← f0 ((1 : UInt64) ^^^ z) r c "boom" (FloatArray.emptyWithCapacity 4)).2.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((12930556 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4607182418800017408)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((19174922641408879 : UInt64) ^^^ z) r c "boom" ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)))).1, (← f0 ((19174922641408879 : UInt64) ^^^ z) r c "boom" ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)))).2.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  IO.println s!"f1: {((f1 ((13287797167070772692 : UInt64) ^^^ z) (#[] : Array Float) (#[((((18442240474082181120 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 140)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) (true != (z == 7)) ((20713 : UInt16) ^^^ z.toUInt16)).toList.map Float.toBits)}"
  IO.println s!"f1: {((f1 ((15959 : UInt64) ^^^ z) (#[] : Array Float) (#[] : Array (UInt64 × Float)) (true != (z == 7)) ((1 : UInt16) ^^^ z.toUInt16)).toList.map Float.toBits)}"
  IO.println s!"f1: {((f1 ((111 : UInt64) ^^^ z) (#[(Float.ofBits (((0.0 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 1515992692311762093)).toBits ^^^ z)), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))] : Array Float) (#[] : Array (UInt64 × Float)) (false != (z == 7)) ((3 : UInt16) ^^^ z.toUInt16)).toList.map Float.toBits)}"
  IO.println s!"f1: {((f1 ((65535 : UInt64) ^^^ z) (#[(Float.ofBits (((Float.ofNat 221)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 44)).toBits ^^^ z))] : Array Float) (#[((((926464941247 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4294967295)).toBits ^^^ z))) : UInt64 × Float), ((((5678471 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((773878838609 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 107)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) (false != (z == 7)) ((47142 : UInt16) ^^^ z.toUInt16)).toList.map Float.toBits)}"
  IO.println s!"f1: {((f1 ((65535 : UInt64) ^^^ z) (#[] : Array Float) (#[] : Array (UInt64 × Float)) (false != (z == 7)) ((34393 : UInt16) ^^^ z.toUInt16)).toList.map Float.toBits)}"
  IO.println s!"f1: {((f1 ((2489034854 : UInt64) ^^^ z) (#[(Float.ofBits (((Float.ofNat 958)).toBits ^^^ z))] : Array Float) (#[] : Array (UInt64 × Float)) (true != (z == 7)) ((31013 : UInt16) ^^^ z.toUInt16)).toList.map Float.toBits)}"
  IO.println s!"f1: {((f1 ((28 : UInt64) ^^^ z) (#[(Float.ofBits (((Float.ofNat 714)).toBits ^^^ z))] : Array Float) (#[((((9959787 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 13830554455654793216)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) (true != (z == 7)) ((42505 : UInt16) ^^^ z.toUInt16)).toList.map Float.toBits)}"
  IO.println s!"f1: {((f1 ((18127951215508837742 : UInt64) ^^^ z) (#[(Float.ofBits (((Float.ofNat 312)).toBits ^^^ z)), (Float.ofBits (((7.125 : Float)).toBits ^^^ z))] : Array Float) (#[((((3232 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 967)).toBits ^^^ z))) : UInt64 × Float), ((((4607182418800017408 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 1634940853)).toBits ^^^ z))) : UInt64 × Float), ((((15868532804831309825 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 2483610289)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) (false != (z == 7)) ((255 : UInt16) ^^^ z.toUInt16)).toList.map Float.toBits)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
