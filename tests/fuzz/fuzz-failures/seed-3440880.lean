-- decls: f0 f1 f2 f3 hApp hAppF hFirst hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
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
structure W where
  i : Int
  k : UInt64
  j : Int
deriving Inhabited
structure E where
  a : Nat
  s : String
  c : Nat
deriving Inhabited
def E.show (e : E) : String := s!"E {e.a} {e.s} {e.c}"
structure SO where
  o : Option String
  k : Nat
deriving Inhabited
def SO.show (p : SO) : String := s!"SO {p.o} {p.k}"
inductive Shape where
  | circle (r : Float) | rect (w h : UInt32) (tag : Nat) | empty
def Pt.show (p : Pt) : String := s!"Pt {p.a} {p.b.toBits} {p.c} {p.n}"
def Q.show (q : Q) : String := s!"Q {q.a} {q.b.toBits} {q.c} {q.d}"
def V.show (v : V) : String := s!"V {v.x.toBits} {v.n} {v.s} {v.w}"
def W.show (w : W) : String := s!"W {w.i} {w.k} {w.j}"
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
def hFirst : List (UInt64 → Option UInt64) → UInt64 → UInt64
  | [], x => x
  | f :: fs, x => match f x with
    | some y => y
    | none => hFirst fs x
structure HFn where
  f : UInt64 → UInt64
  s : String
@[noinline] def hMkFn (a : UInt64) (s : String) : HFn := ⟨fun x => x * a + s.length.toUInt64, s⟩
@[noinline] def hRun (h : HFn) (x : UInt64) : UInt64 := h.f (h.f x) + h.s.utf8ByteSize.toUInt64
@[noinline] def hMkFn2 (a : UInt64) (s : String) : HFn := if a % 2 == 0 then ⟨fun x => x + a, s⟩ else ⟨fun x => x ^^^ (a + s.length.toUInt64), s⟩
instance : Inhabited HFn := ⟨⟨id, ""⟩⟩
def hFnTab : Array HFn := #[⟨(· + 7), "t"⟩, ⟨fun x => x * 3 + 1, "uu"⟩]
@[noinline] def hRunAll (hs : List HFn) (x : UInt64) : UInt64 := hs.foldl (fun acc h => h.f acc + h.s.length.toUInt64) x
@[noinline] def hAppI (f : Int → Int) (x : Int) : Int := f (f x)
@[noinline] def hIntLib (a : Int) (n : UInt64) : Int :=
  Int.ofNat (toString a).length + Int.ofNat (hash a).toNat % 1000 + a ^ (n % 4).toNat + Int.ofNat a.toNat + (a >>> (n % 70).toNat)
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
@[noinline] partial def hBump (a : Array (Nat × Nat)) (i x : Nat) : Array (Nat × Nat) :=
  if i < a.size then hBump (a.set! i (a[i]!.1 % 1000 + x, a[i]!.2 / 2)) (i + 1) (x * 65536 + 1) else a
inductive U where
  | nil | txt (s : String) (n : Nat) | pt (q : Pt)
  deriving Inhabited
def U.show : U → String
  | .nil => "z" | .txt s n => s!"s {s} {n}" | .pt q => s!"p {q.show}"
structure HS where
  o : Option UInt64
  e : Except String UInt64
  k : UInt64
  deriving Inhabited
def HS.show (h : HS) : String := s!"HS {h.o} {h.e} {h.k}"
@[noinline] def hvFind (a : Array UInt64) (k : UInt64) : Option UInt64 := Id.run do
  for v in a do
    if v % 5 == k % 5 then return some v
  return none
@[noinline] def hvBest (a : Array UInt64) (k : UInt64) (b0 : Option Nat) : Option Nat := Id.run do
  let mut best := b0
  for v in a do
    if v == k then break
    match best with
    | some b => if v.toNat % 100 > b % 100 then best := some v.toNat
    | none => best := some v.toNat
  return best
@[noinline] def hvFirstS (a : Array (String × Nat)) (n : Nat) : Except String String := do
  let mut acc := ""
  for p in a do
    if p.2 == n then throw s!"hit {p.1}"
    if acc.length > 12 then return acc
    acc := acc ++ p.1
  return acc
@[noinline] def hvClass (x : UInt64) (s : String) (q : Pt) : U :=
  match x % 3 with | 0 => .nil | 1 => .txt s x.toNat | _ => .pt q
@[noinline] def hvULoop (u0 : U) (n : UInt64) : U := Id.run do
  let mut u := u0
  for i in [0:(n % 6).toNat] do
    u := match u with
      | .nil => .txt "" i
      | .txt s k => if k > 3 then .pt ⟨k.toUInt64, 0.5, 1, k⟩ else .txt (s ++ "a") (k + i)
      | .pt q => if q.a % 2 == 0 then .nil else .pt { q with a := q.a + 1, n := q.n + i }
  return u
abbrev HM := StateT (Array UInt64) (Except String)
@[noinline] def hvStep (x : UInt64) : HM UInt64 := do
  let a ← get
  if x % 7 == 3 then throw s!"bad {x}"
  set (a.push x)
  return x + a.size.toUInt64
@[noinline] def hvLoopM (n x : UInt64) : HM UInt64 := do
  let mut s := 0
  for i in [0:(n % 6).toNat] do s := s + (← hvStep (x + i.toUInt64))
  return s
@[noinline] def hvRunM (a : Array UInt64) (n x : UInt64) : Except String (UInt64 × Array UInt64) := (hvLoopM n x).run a
abbrev HMQ := StateT Q (Except String)
@[noinline] def hvStepQ (x : UInt64) : HMQ (Option UInt64) := do
  let q ← get
  if q.a + x == 5 then throw "five"
  set { q with a := q.a + x, d := !q.d }
  return if q.d then some (q.a * x) else none
@[noinline] def hvLoopQ (n x : UInt64) : HMQ (Option UInt64) := do
  let mut r : Option UInt64 := none
  for i in [0:(n % 5).toNat] do
    match ← hvStepQ (x + i.toUInt64) with
    | some v => r := some (v + r.getD 0)
    | none => pure ()
  return r
@[noinline] def hvRunQ (q : Q) (n x : UInt64) : Except String (Option UInt64 × Q) := (hvLoopQ n x).run q
@[noinline] def hlEx (e : Except String UInt64) (x : UInt64) : Except String UInt64 := e.map (· + x)
@[noinline] def hlU (u : U) : U := match u with | .txt s n => .txt (s.push 'u') (n + 1) | u => u
@[noinline] def hlOptS (o : Option String) : Option String := o.map (· ++ "L")
@[noinline] def hlHS (h : HS) (x : UInt64) : HS := { h with o := h.o.map (· + x), k := h.k ^^^ x }
set_option linter.unusedVariables false
partial def l0 (i : UInt64) (n : UInt64) (acc : (Option Q)) (a0 : Float32) (a1 : (Array Int64)) (a2 : UInt8) : (Option Q) :=
  if i < n then l0 (i + 1) n ((let sa := ((let sa := ((((#[(⟨(6253568 : UInt64), (Float.ofBits 2297614), (35 : UInt8), false⟩ : Q), (⟨(1372248 : UInt64), (Float.ofBits 18446744073709551615), (237 : UInt8), true⟩ : Q), (⟨(38 : UInt64), (Float.ofBits 734136390), (71 : UInt8), false⟩ : Q)] : Array Q)).find? (fun (q : Q) => q.a > (174543125615282 : UInt64)))); let sb := (some (⟨(4294967295 : UInt64), (Float.ofNat 139), (0 : UInt8), false⟩ : Q) : Option Q); (#[sa, sb, sa])[((n + i) % 4).toNat]?.getD sb)); let sb := ((((some (⟨(362728 : UInt64), (3.0e-2 : Float), (0 : UInt8), false⟩ : Q) : Option Q))).map (fun (q : Q) => { q with a := q.a + 1 })); (#[sa, sb, sa])[(i % 4).toNat]?.getD sb)) a0 a1 a2 else acc

@[noinline] def f0 (x : UInt64) (acc0 : (Option Q)) (a0 : Float32) (a1 : (Array Int64)) (a2 : UInt8) : (Option Q) := l0 0 (x % 12) acc0 a0 a1 a2

@[noinline] def f1 (a0 : ByteArray) (a1 : UInt16) (a2 : UInt8) : Float :=
  let v0 : UInt8 := (((((ByteArray.emptyWithCapacity 4).push (((147 : UInt8)).toInt8).toUInt8)))[((((a2 >>> a2)).toUInt64) % 8).toNat]!)
  let v1 : USize := (if (((8411138 : UInt64) % (9221120237041090560 : UInt64)) <= ((190 : UInt64) ||| (1011781987130369 : UInt64))) then (if (((255 : UInt64)).toInt64 < ((222279047474827 : UInt64)).toInt64) then ((13830554455654793216 : USize) / (4607182418800017408 : USize)) else (1918998398 : USize)) else (if ((255 : UInt64) < (5346608928006257 : UInt64)) then (if true then (30597050543222 : USize) else (15376397643784185092 : USize)) else ((31396 : UInt32)).toUSize))
  let v2 : U := ((U.txt ("héllo ∀ 😀") (((if false then (#[] : Array Q) else (#[(⟨(7257535 : UInt64), (Float.ofNat 335), (4 : UInt8), false⟩ : Q), (⟨(5438232669980346 : UInt64), (Float.ofNat 287), (11 : UInt8), false⟩ : Q)] : Array Q))).size)))
  let v3 : (Array Q) := (((if (v1 < v1) then (((#[(⟨(12358922716 : UInt64), (Float.ofBits 4607182418800017408), (0 : UInt8), true⟩ : Q), (⟨(3008546 : UInt64), (Float.ofBits 1646279979), (144 : UInt8), false⟩ : Q)] : Array Q) ++ (#[(⟨(237 : UInt64), (Float.ofBits 3915330251), (112 : UInt8), true⟩ : Q)] : Array Q))) else (((#[] : Array Q)).pop))).push ((match hvRunQ (⟨(280192362658554 : UInt64), (3.0e-2 : Float), (255 : UInt8), true⟩ : Q) ((let sh := (Except.ok (4845873199050653696 : UInt64) : Except String UInt64); (match hlEx sh (1 : UInt64) with | .ok v => v | .error s => s.length.toUInt64) + (match sh with | .ok v => v * 3 | .error _ => 1))) (192973954299017 : UInt64) with | .ok (_, q) => q | .error e => ⟨e.length.toUInt64, 0.5, 2, true⟩)))
  (if ((((((#[(1 : UInt64), (13 : UInt64)] : Array UInt64)).filter (fun (lv : UInt64) => lv % ((1748622407 : UInt64) ||| 1) != 0)).toList.foldl (· + ·) (0 : UInt64))) != ((2 : UInt64) * (17815280233875553202 : UInt64))) then ((hAppF (hMix (((⟨(64072841927307823 : UInt64), (1.0e10 : Float), (0 : UInt8), (158 : Nat)⟩ : Pt)).c) (if false then (426 : Nat) else (341 : Nat))) (((FloatArray.emptyWithCapacity 4))[(((370915986937 : UInt64)) % 8).toNat]!))) else ((hAppF (fun (lv : Float) => lv * (((((3783 : UInt64), (Float.ofBits 13830554455654793216)) : UInt64 × Float)).2) + (a2).toFloat) (-(Float.ofBits 267842032885)))))

partial def l2 (i : UInt64) (n : UInt64) (acc : USize) (a0 : USize) : USize :=
  let v0 : (Array (UInt64 × Float)) := (#[(((18442240474082181120 : UInt64), (Float.ofBits 9218868437227405312)) : UInt64 × Float), (((548011160599 : UInt64), (Float.ofNat 890)) : UInt64 × Float), (((18442240474082181120 : UInt64), (Float.ofBits 668883242)) : UInt64 × Float)] : Array (UInt64 × Float))
  if i < n then l2 (i + 1) n acc a0 else acc

@[noinline] def f2 (x : UInt64) (acc0 : USize) (a0 : USize) : USize := l2 0 (x % 12) acc0 a0

@[noinline] def f3 (a0 : W) (a1 : Bool) (a2 : Int8) : Float :=
  let v0 : USize := (f2 (41803776819573801 : UInt64) (if (((3 : UInt64)).toInt64 < ((76 : UInt64)).toInt64) then (if a1 then (65535 : USize) else (11996107121425601 : USize)) else (f2 (307091990606 : UInt64) (4845873199050653696 : USize) (0 : USize))) (if a1 then ((174491543759 : USize) &&& (15170430 : USize)) else ((11548704247479631700 : USize) ||| (1538998993 : USize))))
  let v1 : USize := (f2 ((let sh := (⟨(some (182 : UInt64) : Option UInt64), (Except.ok (4294967295 : UInt64) : Except String UInt64), (10105378317378958944 : UInt64)⟩ : HS); sh.o.getD sh.k + (match sh.e with | .ok v => v | .error s => s.length.toUInt64))) v0 (f2 ((239 : UInt64) % (5852915 : UInt64)) v0 ((220 : UInt8)).toUSize))
  (f1 (((((ByteArray.emptyWithCapacity 4)).push (7 : UInt8))).set! ((((219 : UInt64) / (103801287206 : UInt64))) % 8).toNat ((Float32.ofNat 334)).toUInt8) ((((⟨(2.5 : Float32), ((2 : UInt32)).toInt32, ((114 : UInt8)).toInt8, (3164 : UInt16)⟩ : V)).w) >>> (if a1 then (3 : UInt16) else (190 : UInt16))) ((95 : UInt8) >>> (196 : UInt8)))

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {((f0 ((18446744073709551615 : UInt64) ^^^ z) (some (⟨((1118806842 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 864)).toBits ^^^ z)), ((9 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) : Option Q) (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32)) (#[(((256 : UInt64) ^^^ z)).toInt64, (((255 : UInt64) ^^^ z)).toInt64, (((4845873199050653696 : UInt64) ^^^ z)).toInt64] : Array Int64) ((255 : UInt8) ^^^ z.toUInt8)).map Q.show)}"
  IO.println s!"f0: {((f0 ((74 : UInt64) ^^^ z) (some (⟨((2490335639 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 5861085)).toBits ^^^ z)), ((203 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) : Option Q) (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)) (#[(((405314344658 : UInt64) ^^^ z)).toInt64] : Array Int64) ((94 : UInt8) ^^^ z.toUInt8)).map Q.show)}"
  IO.println s!"f0: {((f0 ((9221120237041090560 : UInt64) ^^^ z) (none : Option Q) (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)) (#[(((256 : UInt64) ^^^ z)).toInt64] : Array Int64) ((244 : UInt8) ^^^ z.toUInt8)).map Q.show)}"
  IO.println s!"f0: {((f0 ((2 : UInt64) ^^^ z) (some (⟨((59974 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 118)).toBits ^^^ z)), ((197 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) : Option Q) (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)) (#[(((130004948569281 : UInt64) ^^^ z)).toInt64] : Array Int64) ((78 : UInt8) ^^^ z.toUInt8)).map Q.show)}"
  IO.println s!"f0: {((f0 ((7 : UInt64) ^^^ z) (none : Option Q) (Float32.ofBits (((Float32.ofNat 409)).toBits ^^^ z.toUInt32)) (#[(((342821 : UInt64) ^^^ z)).toInt64] : Array Int64) ((255 : UInt8) ^^^ z.toUInt8)).map Q.show)}"
  IO.println s!"f0: {((f0 ((512743783121 : UInt64) ^^^ z) (some (⟨((976992467225 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((203 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) : Option Q) (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32)) (#[(((3236484912 : UInt64) ^^^ z)).toInt64, (((9489974736421819968 : UInt64) ^^^ z)).toInt64] : Array Int64) ((0 : UInt8) ^^^ z.toUInt8)).map Q.show)}"
  IO.println s!"f0: {((f0 ((4845873199050653696 : UInt64) ^^^ z) (some (⟨((15976222 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((246 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) : Option Q) (Float32.ofBits (((Float32.ofNat 288)).toBits ^^^ z.toUInt32)) (#[(((3 : UInt64) ^^^ z)).toInt64, (((56769 : UInt64) ^^^ z)).toInt64] : Array Int64) ((199 : UInt8) ^^^ z.toUInt8)).map Q.show)}"
  IO.println s!"f0: {((f0 ((916285860915683 : UInt64) ^^^ z) (some (⟨((3255668592 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 32)).toBits ^^^ z)), ((2 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) : Option Q) (Float32.ofBits (((Float32.ofBits 4258879177)).toBits ^^^ z.toUInt32)) (#[(((223 : UInt64) ^^^ z)).toInt64] : Array Int64) ((230 : UInt8) ^^^ z.toUInt8)).map Q.show)}"
  IO.println s!"f1: {(f1 (ByteArray.emptyWithCapacity 4) ((14047 : UInt16) ^^^ z.toUInt16) ((255 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f1: {(f1 (ByteArray.emptyWithCapacity 4) ((0 : UInt16) ^^^ z.toUInt16) ((186 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f1: {(f1 ((((ByteArray.emptyWithCapacity 4).push ((171 : UInt8) ^^^ z.toUInt8)).push ((51 : UInt8) ^^^ z.toUInt8)).push ((224 : UInt8) ^^^ z.toUInt8)) ((65535 : UInt16) ^^^ z.toUInt16) ((43 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f1: {(f1 (ByteArray.emptyWithCapacity 4) ((2 : UInt16) ^^^ z.toUInt16) ((18 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f1: {(f1 (((ByteArray.emptyWithCapacity 4).push ((16 : UInt8) ^^^ z.toUInt8)).push ((146 : UInt8) ^^^ z.toUInt8)) ((0 : UInt16) ^^^ z.toUInt16) ((195 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f1: {(f1 (((ByteArray.emptyWithCapacity 4).push ((125 : UInt8) ^^^ z.toUInt8)).push ((241 : UInt8) ^^^ z.toUInt8)) ((0 : UInt16) ^^^ z.toUInt16) ((3 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f1: {(f1 (((ByteArray.emptyWithCapacity 4).push ((58 : UInt8) ^^^ z.toUInt8)).push ((49 : UInt8) ^^^ z.toUInt8)) ((48687 : UInt16) ^^^ z.toUInt16) ((203 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f1: {(f1 ((((ByteArray.emptyWithCapacity 4).push ((43 : UInt8) ^^^ z.toUInt8)).push ((126 : UInt8) ^^^ z.toUInt8)).push ((4 : UInt8) ^^^ z.toUInt8)) ((33919 : UInt16) ^^^ z.toUInt16) ((197 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f2: {f2 ((2674004963461827912 : UInt64) ^^^ z) ((10456583379588980 : USize) ^^^ z.toUSize) ((9218868437227405312 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 ((215 : UInt64) ^^^ z) ((13830554455654793216 : USize) ^^^ z.toUSize) ((4294967295 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 ((256 : UInt64) ^^^ z) ((183 : USize) ^^^ z.toUSize) ((47120 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 ((243451363850413 : UInt64) ^^^ z) ((4294967295 : USize) ^^^ z.toUSize) ((56807772545206 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 ((4607182418800017408 : UInt64) ^^^ z) ((3722 : USize) ^^^ z.toUSize) ((844055421316 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 ((256 : UInt64) ^^^ z) ((65535 : USize) ^^^ z.toUSize) ((2 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 ((62484 : UInt64) ^^^ z) ((54402991630683690 : USize) ^^^ z.toUSize) ((15586524 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 ((209485554491871 : UInt64) ^^^ z) ((21354685017422608 : USize) ^^^ z.toUSize) ((13193 : USize) ^^^ z.toUSize)}"
  IO.println s!"f3: {(f3 (⟨((1000000007 : Int) + Int.ofNat (((77 : UInt8) ^^^ z.toUInt8)).toNat), ((68653138849619151 : UInt64) ^^^ z), (9223372036854775807 : Int)⟩ : W) (false != (z == 7)) (((0 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f3: {(f3 (⟨((7 : Int) + Int.ofNat (((226 : UInt8) ^^^ z.toUInt8)).toNat), ((13830554455654793216 : UInt64) ^^^ z), (-4611686018427387904 : Int)⟩ : W) (true != (z == 7)) (((231 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f3: {(f3 (⟨((18446744073709551616 : Int) + Int.ofNat (((13 : UInt8) ^^^ z.toUInt8)).toNat), ((46138 : UInt64) ^^^ z), (-4611686018427387903 : Int)⟩ : W) (true != (z == 7)) (((0 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f3: {(f3 (⟨(-9223372036854775807 : Int), ((101 : UInt64) ^^^ z), (9223372036854775807 : Int)⟩ : W) (false != (z == 7)) (((24 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f3: {(f3 (⟨(2147483648 : Int), ((65535 : UInt64) ^^^ z), (-9223372036854775808 : Int)⟩ : W) (false != (z == 7)) (((136 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f3: {(f3 (⟨(18446744073709551616 : Int), ((9221120237041090560 : UInt64) ^^^ z), (-2147483648 : Int)⟩ : W) (true != (z == 7)) (((110 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f3: {(f3 (⟨(4611686018427387904 : Int), ((2024477 : UInt64) ^^^ z), (4611686018427387904 : Int)⟩ : W) (true != (z == 7)) (((0 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f3: {(f3 (⟨(3000000000 : Int), ((270438213698732 : UInt64) ^^^ z), ((18446744073709551616 : Int) + Int.ofNat (((255 : UInt8) ^^^ z.toUInt8)).toNat)⟩ : W) (true != (z == 7)) (((1 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
