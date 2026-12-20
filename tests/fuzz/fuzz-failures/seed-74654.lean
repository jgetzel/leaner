-- decls: f0 f1 hApp hAppF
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
@[noinline] def f0 (a0 : Shape) : ByteArray :=
  let v0 : UInt16 := (((if false then (29380 : UInt16) else (61593 : UInt16)) >>> ((1 : UInt32)).toUInt16) / (if ((46434 : UInt16) != (0 : UInt16)) then (if true then (22032 : UInt16) else (6860 : UInt16)) else ((74 : UInt16) ||| (39123 : UInt16))))
  let v1 : (List UInt64) := (((((if false then (11047425026255814511 : UInt64) else (4607182418800017408 : UInt64)) :: ([] : List UInt64))) ++ (if (if false then false else false) then (([] : List UInt64)) else (if true then ([] : List UInt64) else ([(6242751922155877381 : UInt64), (167160540244976 : UInt64)] : List UInt64)))))
  ((((((ByteArray.emptyWithCapacity 4).push (138 : UInt8))).set! (((if false then (2603486902250097847 : UInt64) else (140770431881858 : UInt64))) % 8).toNat ((Float.ofBits 100)).toUInt8)).set! ((((hApp (hAdd3 (((((#[(1038410269150 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => ((#[] : Array UInt64))[lv.toNat % (((#[] : Array UInt64)).size + 1)]!)).foldl (· + ·) 0)) ((hRun (hMkFn (3 : UInt64) ("??/" : String)) (4598667 : UInt64)))) (((((#[(53 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => ((#[] : Array UInt64))[lv.toNat % (((#[] : Array UInt64)).size + 1)]!)).foldl (· + ·) 0))))) % 8).toNat ((v0 % v0)).toUInt8)

partial def l1 (i : UInt64) (n : UInt64) (acc : USize) (a0 : Nat) : USize :=
  let v0 : Float := (((List.range (((((a0 * a0)) - (((1180591620717411303424 + 317 : Nat) + (57 : Nat))))) % 40)).foldl (fun (la : FloatArray) (lv : Nat) => la.push (lv.toFloat * (Float.ofBits 1776812677))) (FloatArray.emptyWithCapacity 4)).foldl (· + ·) 0)
  let v1 : Nat := (((((if (if false then false else false) then (if true then (#[] : Array UInt64) else (#[(18442240474082181120 : UInt64), (5300 : UInt64), (87986870 : UInt64)] : Array UInt64)) else ((((#[(1954928387 : UInt64), (4379244328290661793 : UInt64), (119926034937526 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => lv ^^^ i))))).map (· + n)).foldl (fun (lc : Nat) (lv : UInt64) => if lv % 2 == 0 then lc + 1 else lc) 0))
  if i < n then l1 (i + 1) n ((((if false then (⟨(7.125 : Float32), ((15155657 : UInt32)).toInt32, ((0 : UInt8)).toInt8, (0 : UInt16)⟩ : V) else (⟨(Float32.ofBits 2553334110), ((3 : UInt32)).toInt32, ((0 : UInt8)).toInt8, (0 : UInt16)⟩ : V))).w)).toUSize a0 else acc

@[noinline] def f1 (x : UInt64) (acc0 : USize) (a0 : Nat) : USize := l1 0 (x % 12) acc0 a0

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {(f0 (Shape.rect ((1 : UInt32) ^^^ z.toUInt32) ((3323192629 : UInt32) ^^^ z.toUInt32) (419 + z.toNat : Nat))).toList}"
  IO.println s!"f0: {(f0 Shape.empty).toList}"
  IO.println s!"f0: {(f0 Shape.empty).toList}"
  IO.println s!"f0: {(f0 (Shape.circle (Float.ofBits (((Float.ofNat 957)).toBits ^^^ z)))).toList}"
  IO.println s!"f0: {(f0 (Shape.circle (Float.ofBits (((Float.ofNat 508)).toBits ^^^ z)))).toList}"
  IO.println s!"f0: {(f0 (Shape.circle (Float.ofBits (((0.0 : Float)).toBits ^^^ z)))).toList}"
  IO.println s!"f0: {(f0 Shape.empty).toList}"
  IO.println s!"f0: {(f0 (Shape.circle (Float.ofBits (((2.5 : Float)).toBits ^^^ z)))).toList}"
  IO.println s!"f1: {f1 ((3 : UInt64) ^^^ z) ((35867 : USize) ^^^ z.toUSize) (937 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ((27864647875875374 : UInt64) ^^^ z) ((927518606799 : USize) ^^^ z.toUSize) (697 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ((20809 : UInt64) ^^^ z) ((9218868437227405312 : USize) ^^^ z.toUSize) (792 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ((4019163944 : UInt64) ^^^ z) ((142 : USize) ^^^ z.toUSize) (984 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ((139 : UInt64) ^^^ z) ((3 : USize) ^^^ z.toUSize) (888 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ((3 : UInt64) ^^^ z) ((17505167514641082 : USize) ^^^ z.toUSize) (772 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ((1097406348988 : UInt64) ^^^ z) ((1723150 : USize) ^^^ z.toUSize) (1180591620717411303424 + 398 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ((780017530134 : UInt64) ^^^ z) ((2 : USize) ^^^ z.toUSize) (1180591620717411303424 + 997 + z.toNat : Nat)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
