-- decls: f0 f1 f2 f3 f4
import Std.Data.HashMap
structure Pt where
  a : UInt64
  b : Float
  c : UInt8
  n : Nat
inductive Shape where
  | circle (r : Float) | rect (w h : UInt32) (tag : Nat) | empty
def Pt.show (p : Pt) : String := s!"Pt {p.a} {p.b.toBits} {p.c} {p.n}"
def Shape.show : Shape → String
  | .circle r => s!"circle {r.toBits}" | .rect w h t => s!"rect {w} {h} {t}" | .empty => "empty"
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat
set_option linter.unusedVariables false
partial def l0 (i : UInt64) (n : UInt64) (acc : ByteArray) (a0 : Shape) : ByteArray :=
  let v0 : UInt64 := (n ||| n)
  let v1 : UInt32 := (4109725829 : UInt32)
  if i < n then l0 (i + 1) n ((((ByteArray.emptyWithCapacity 4).push (42 : UInt8)).push (176 : UInt8)).push (0 : UInt8)) a0 else acc

@[noinline] def f0 (x : UInt64) (acc0 : ByteArray) (a0 : Shape) : ByteArray := l0 0 (x % 12) acc0 a0

@[noinline] def f1 (a0 : UInt16) (a1 : USize) : UInt16 :=
  let v0 : UInt8 := (if ((Float.sin (Float.ofBits 3878635565)) == (if true then (7.125 : Float) else (Float.ofBits 235))) then (((if false then (⟨(4064654236 : UInt64), (Float.ofBits 256), (2 : UInt8), (1180591620717411303424 + 925 : Nat)⟩ : Pt) else (⟨(38631 : UInt64), (Float.ofBits 7), (114 : UInt8), (414 : Nat)⟩ : Pt))).c) else ((a0).toUInt8 &&& (if false then (0 : UInt8) else (223 : UInt8))))
  let v1 : Pt := (⟨(18442240474082181120 : UInt64), (Float.ofBits 9223372036854775808), (26 : UInt8), (1180591620717411303424 + 921 : Nat)⟩ : Pt)
  let v2 : UInt64 := (if (if (if false then false else false) then ((25548 : UInt16) <= a0) else true) then ((Float.floor (1.0e10 : Float))).toUInt64 else (((256 : UInt64) + (255 : UInt64)) - ((60 : UInt64) <<< (105994455733406 : UInt64))))
  a0

partial def l2 (i : UInt64) (n : UInt64) (acc : UInt16) (a0 : Bool) (a1 : Bool) : UInt16 :=
  let v0 : UInt32 := (((if a1 then (76 : UInt32) else (741824354 : UInt32)) + ((65535 : UInt32) * (4100925788 : UInt32))) + (2002033546 : UInt32))
  let v1 : (Array UInt64) := (((((if a0 then (#[(9753729086836731692 : UInt64), (83 : UInt64), (4845873199050653696 : UInt64)] : Array UInt64) else (#[(53313 : UInt64)] : Array UInt64))).set! (((if a0 then n else (9218868437227405312 : UInt64))) % 8).toNat ((256 : UInt64) / i))).push (if a0 then (acc).toUInt64 else (((([] : List UInt64)).foldl (· + ·) 0))))
  if i < n then l2 (i + 1) n acc a0 a1 else acc

@[noinline] def f2 (x : UInt64) (acc0 : UInt16) (a0 : Bool) (a1 : Bool) : UInt16 := l2 0 (x % 12) acc0 a0 a1

partial def l3 (i : UInt64) (n : UInt64) (acc : (Option UInt64)) (a0 : UInt32) : (Option UInt64) :=
  let v0 : Float := ((((((if false then (((38586 : UInt64), (Float.ofBits 3)) : UInt64 × Float) else (((3 : UInt64), (Float.ofBits 9490)) : UInt64 × Float))).1 + (((⟨(15507238 : UInt64), (Float.ofBits 4727172019815842), (89 : UInt8), (216 : Nat)⟩ : Pt)).a), ((if false then (((38586 : UInt64), (Float.ofBits 3)) : UInt64 × Float) else (((3 : UInt64), (Float.ofBits 9490)) : UInt64 × Float))).2))).2)
  if i < n then l3 (i + 1) n (if (if (v0 == v0) then (a0 != a0) else (n <= i)) then ((none : Option UInt64)) else ((none : Option UInt64))) a0 else acc

@[noinline] def f3 (x : UInt64) (acc0 : (Option UInt64)) (a0 : UInt32) : (Option UInt64) := l3 0 (x % 12) acc0 a0

partial def l4 (i : UInt64) (n : UInt64) (acc : UInt16) (a0 : (UInt64 × Float)) (a1 : Nat) (a2 : Bool) : UInt16 :=
  if i < n then l4 (i + 1) n (if ((if a2 then a2 else a2) || (((915 : Nat) <= a1))) then (acc <<< (if a2 then (0 : UInt16) else acc)) else acc) a0 a1 a2 else acc

@[noinline] def f4 (x : UInt64) (acc0 : UInt16) (a0 : (UInt64 × Float)) (a1 : Nat) (a2 : Bool) : UInt16 := l4 0 (x % 12) acc0 a0 a1 a2

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {(f0 ((875063411648 : UInt64) ^^^ z) ((ByteArray.emptyWithCapacity 4).push ((26 : UInt8) ^^^ z.toUInt8)) (Shape.circle (Float.ofBits (((Float.ofNat 987)).toBits ^^^ z)))).toList}"
  IO.println s!"f0: {(f0 ((56909 : UInt64) ^^^ z) ((((ByteArray.emptyWithCapacity 4).push ((34 : UInt8) ^^^ z.toUInt8)).push ((255 : UInt8) ^^^ z.toUInt8)).push ((57 : UInt8) ^^^ z.toUInt8)) (Shape.rect ((523759479 : UInt32) ^^^ z.toUInt32) ((2802433790 : UInt32) ^^^ z.toUInt32) (1180591620717411303424 + 799 + z.toNat : Nat))).toList}"
  IO.println s!"f0: {(f0 ((13830554455654793216 : UInt64) ^^^ z) ((((ByteArray.emptyWithCapacity 4).push ((1 : UInt8) ^^^ z.toUInt8)).push ((5 : UInt8) ^^^ z.toUInt8)).push ((117 : UInt8) ^^^ z.toUInt8)) Shape.empty).toList}"
  IO.println s!"f0: {(f0 ((13830554455654793216 : UInt64) ^^^ z) ((((ByteArray.emptyWithCapacity 4).push ((0 : UInt8) ^^^ z.toUInt8)).push ((255 : UInt8) ^^^ z.toUInt8)).push ((49 : UInt8) ^^^ z.toUInt8)) Shape.empty).toList}"
  IO.println s!"f0: {(f0 ((68446 : UInt64) ^^^ z) ((((ByteArray.emptyWithCapacity 4).push ((150 : UInt8) ^^^ z.toUInt8)).push ((0 : UInt8) ^^^ z.toUInt8)).push ((7 : UInt8) ^^^ z.toUInt8)) Shape.empty).toList}"
  IO.println s!"f0: {(f0 ((9898 : UInt64) ^^^ z) ((ByteArray.emptyWithCapacity 4).push ((175 : UInt8) ^^^ z.toUInt8)) Shape.empty).toList}"
  IO.println s!"f0: {(f0 ((13830554455654793216 : UInt64) ^^^ z) (((ByteArray.emptyWithCapacity 4).push ((117 : UInt8) ^^^ z.toUInt8)).push ((0 : UInt8) ^^^ z.toUInt8)) Shape.empty).toList}"
  IO.println s!"f0: {(f0 ((1 : UInt64) ^^^ z) (((ByteArray.emptyWithCapacity 4).push ((210 : UInt8) ^^^ z.toUInt8)).push ((218 : UInt8) ^^^ z.toUInt8)) Shape.empty).toList}"
  IO.println s!"f1: {f1 ((26871 : UInt16) ^^^ z.toUInt16) ((17237382837344979882 : USize) ^^^ z.toUSize)}"
  IO.println s!"f1: {f1 ((0 : UInt16) ^^^ z.toUInt16) ((0 : USize) ^^^ z.toUSize)}"
  IO.println s!"f1: {f1 ((1 : UInt16) ^^^ z.toUInt16) ((4607182418800017408 : USize) ^^^ z.toUSize)}"
  IO.println s!"f1: {f1 ((3 : UInt16) ^^^ z.toUInt16) ((6623667 : USize) ^^^ z.toUSize)}"
  IO.println s!"f1: {f1 ((0 : UInt16) ^^^ z.toUInt16) ((9221120237041090560 : USize) ^^^ z.toUSize)}"
  IO.println s!"f1: {f1 ((29285 : UInt16) ^^^ z.toUInt16) ((2 : USize) ^^^ z.toUSize)}"
  IO.println s!"f1: {f1 ((1 : UInt16) ^^^ z.toUInt16) ((946776061 : USize) ^^^ z.toUSize)}"
  IO.println s!"f1: {f1 ((0 : UInt16) ^^^ z.toUInt16) ((65535 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 ((18446744073709551615 : UInt64) ^^^ z) ((1 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (false != (z == 7))}"
  IO.println s!"f2: {f2 ((98858959151 : UInt64) ^^^ z) ((255 : UInt16) ^^^ z.toUInt16) (true != (z == 7)) (true != (z == 7))}"
  IO.println s!"f2: {f2 ((3455993777 : UInt64) ^^^ z) ((14514 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (false != (z == 7))}"
  IO.println s!"f2: {f2 ((2399406951533641416 : UInt64) ^^^ z) ((1252 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (false != (z == 7))}"
  IO.println s!"f2: {f2 ((1636600 : UInt64) ^^^ z) ((4754 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (false != (z == 7))}"
  IO.println s!"f2: {f2 ((146044481 : UInt64) ^^^ z) ((60841 : UInt16) ^^^ z.toUInt16) (true != (z == 7)) (false != (z == 7))}"
  IO.println s!"f2: {f2 ((153346808087674 : UInt64) ^^^ z) ((9232 : UInt16) ^^^ z.toUInt16) (true != (z == 7)) (false != (z == 7))}"
  IO.println s!"f2: {f2 ((9223372036854775808 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (true != (z == 7))}"
  IO.println s!"f3: {f3 ((0 : UInt64) ^^^ z) (some ((53775 : UInt64) ^^^ z) : Option UInt64) ((7 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f3: {f3 ((10470478 : UInt64) ^^^ z) (none : Option UInt64) ((2579791015 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f3: {f3 ((16194 : UInt64) ^^^ z) (none : Option UInt64) ((32259 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f3: {f3 ((226878827796971 : UInt64) ^^^ z) (some ((1002806492637 : UInt64) ^^^ z) : Option UInt64) ((0 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f3: {f3 ((483780224298 : UInt64) ^^^ z) (some ((11010609945686876 : UInt64) ^^^ z) : Option UInt64) ((0 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f3: {f3 ((172 : UInt64) ^^^ z) (some ((256 : UInt64) ^^^ z) : Option UInt64) ((7307 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f3: {f3 ((1736839816 : UInt64) ^^^ z) (none : Option UInt64) ((330370180 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f3: {f3 ((255 : UInt64) ^^^ z) (some ((9221120237041090560 : UInt64) ^^^ z) : Option UInt64) ((317605491 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f4: {f4 ((431514154587 : UInt64) ^^^ z) ((24751 : UInt16) ^^^ z.toUInt16) ((((255 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 15)).toBits ^^^ z))) : UInt64 × Float) (783 + z.toNat : Nat) (true != (z == 7))}"
  IO.println s!"f4: {f4 ((128 : UInt64) ^^^ z) ((65535 : UInt16) ^^^ z.toUInt16) ((((13908381314057158742 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 3433883)).toBits ^^^ z))) : UInt64 × Float) (1180591620717411303424 + 619 + z.toNat : Nat) (false != (z == 7))}"
  IO.println s!"f4: {f4 ((13830554455654793216 : UInt64) ^^^ z) ((2293 : UInt16) ^^^ z.toUInt16) ((((9221120237041090560 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z))) : UInt64 × Float) (1180591620717411303424 + 688 + z.toNat : Nat) (true != (z == 7))}"
  IO.println s!"f4: {f4 ((29230 : UInt64) ^^^ z) ((29755 : UInt16) ^^^ z.toUInt16) ((((26072 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 3413588417380466417)).toBits ^^^ z))) : UInt64 × Float) (456 + z.toNat : Nat) (false != (z == 7))}"
  IO.println s!"f4: {f4 ((8691175 : UInt64) ^^^ z) ((29724 : UInt16) ^^^ z.toUInt16) ((((950222986576998270 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z))) : UInt64 × Float) (362 + z.toNat : Nat) (false != (z == 7))}"
  IO.println s!"f4: {f4 ((100 : UInt64) ^^^ z) ((22615 : UInt16) ^^^ z.toUInt16) ((((47638028194282205 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 7876810)).toBits ^^^ z))) : UInt64 × Float) (906 + z.toNat : Nat) (false != (z == 7))}"
  IO.println s!"f4: {f4 ((96 : UInt64) ^^^ z) ((1902 : UInt16) ^^^ z.toUInt16) ((((11930562754686978888 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 114)).toBits ^^^ z))) : UInt64 × Float) (1180591620717411303424 + 73 + z.toNat : Nat) (true != (z == 7))}"
  IO.println s!"f4: {f4 ((7802496 : UInt64) ^^^ z) ((6780 : UInt16) ^^^ z.toUInt16) ((((18446744073709551615 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 494451447187)).toBits ^^^ z))) : UInt64 × Float) (736 + z.toNat : Nat) (false != (z == 7))}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
