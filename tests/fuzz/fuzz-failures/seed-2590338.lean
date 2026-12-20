-- decls: f0 f1 f2 f3 f4 hApp hAppF hFirst hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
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
@[noinline] def f0 (a0 : (Option (Array UInt64))) (a1 : Float32) : W :=
  let v0 : HS := (⟨(some (152434920150142 : UInt64) : Option UInt64), (Except.ok (579054256 : UInt64) : Except String UInt64), (1017161766902 : UInt64)⟩ : HS)
  let v1 : UInt8 := ((((213 : UInt8) <<< (118 : UInt8)) ^^^ ((238 : UInt8) &&& (100 : UInt8))) - (27 : UInt8))
  let v2 : (Array Int) := (#[(-0 : Int), ((-4611686018427387904 : Int) + Int.ofNat ((69 : UInt8)).toNat), ((-0 : Int) + Int.ofNat ((53 : UInt8)).toNat)] : Array Int)
  ({ ({ (⟨(-9223372036854775807 : Int), (250 : UInt64), (0 : Int)⟩ : W) with j := (⟨(-9223372036854775807 : Int), (250 : UInt64), (0 : Int)⟩ : W).j * (((-4611686018427387904 : Int) + Int.ofNat ((167 : UInt8)).toNat).sign) + (⟨(-9223372036854775807 : Int), (250 : UInt64), (0 : Int)⟩ : W).i }) with i := ((if false then (-3000000000 : Int) else (7 : Int)) * (((⟨((-0 : Int) + Int.ofNat ((111 : UInt8)).toNat), (3154462608 : UInt64), ((9223372036854775807 : Int) + Int.ofNat ((237 : UInt8)).toNat)⟩ : W)).i)) })

@[noinline] def f1 (a0 : (Array Float32)) (a1 : (Option String)) (a2 : UInt8) : (UInt64 × Float) :=
  let v0 : (Array UInt64) := (#[] : Array UInt64)
  let v1 : UInt8 := a2
  let v2 : (Array (Nat × Nat)) := (((((#[(((139 : Nat), (457 : Nat)) : Nat × Nat), (((464 : Nat), (633 : Nat)) : Nat × Nat), (((1180591620717411303424 + 575 : Nat), (899 : Nat)) : Nat × Nat)] : Array (Nat × Nat))).pop)).push (((if false then (#[] : Array (Nat × Nat)) else (#[(((1180591620717411303424 + 124 : Nat), (1180591620717411303424 + 654 : Nat)) : Nat × Nat)] : Array (Nat × Nat))))[(((((match Shape.empty with | .circle r => r.toUInt64 + (9218868437227405312 : UInt64) | .rect w h t => (w + h).toUInt64 + t.toUInt64 | .empty => (9218868437227405312 : UInt64)) : UInt64))) % 8).toNat]!))
  let v3 : W := (if (((if false then (⟨(2460 : UInt64), (Float.ofBits 0), (0 : UInt8), true⟩ : Q) else (⟨(0 : UInt64), (1.0e10 : Float), (1 : UInt8), true⟩ : Q))).d) then (f0 (if false then (some (#[(18442240474082181120 : UInt64)] : Array UInt64) : Option (Array UInt64)) else (none : Option (Array UInt64))) (Float32.ofNat 883)) else ({ ({ (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W) with j := (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W).j * ((9223372036854775808 : Int) + Int.ofNat ((250 : UInt8)).toNat) + (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W).i }) with j := ({ (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W) with j := (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W).j * ((9223372036854775808 : Int) + Int.ofNat ((250 : UInt8)).toNat) + (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W).i }).j * (Int.fmod ((18446744073709551616 : Int) + Int.ofNat ((176 : UInt8)).toNat) (-3000000000 : Int)) + ({ (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W) with j := (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W).j * ((9223372036854775808 : Int) + Int.ofNat ((250 : UInt8)).toNat) + (⟨(-9223372036854775808 : Int), (3473678649077654744 : UInt64), ((4611686018427387904 : Int) + Int.ofNat ((7 : UInt8)).toNat)⟩ : W).i }).i }))
  (((#[] : Array (UInt64 × Float)))[(((10294457 : UInt64)) % 8).toNat]!)

@[noinline] def f2 (a0 : (Option String)) (a1 : USize) : Bool :=
  let v0 : Float32 := (if ((((⟨(3821423816 : UInt64), (Float.ofNat 493), (57 : UInt8), true⟩ : Q))).d) then (Float32.ofNat 709) else (if (!true) then (if false then (Float32.ofBits 256) else (Float32.ofBits 2782919836)) else (((37 : UInt8)).toInt8).toFloat32))
  let v1 : UInt32 := (((((156 : UInt32)).toInt32 ^^^ ((4294967295 : UInt32)).toInt32) ||| ((12871748 : UInt32)).toInt32)).toUInt32
  (((hSumF (((FloatArray.emptyWithCapacity 4)).set! (((59386583182582 : UInt64)) % 8).toNat (Float.ofBits 0)) (1180591620717411303424 + 350 : Nat) 0.0)) == (((if false then (#[(Float.ofBits 9116978), (0.0 : Float)] : Array Float) else (#[(Float.ofNat 788), (Float.ofBits 0)] : Array Float)))[(((3 : UInt64)) % 8).toNat]!))

@[noinline] def f3 (x : UInt64) (r : IO.Ref Float) (cell : IO.Ref UInt64) (msg : String) (a0 : (Option String)) (a1 : (Array SO)) : IO Float := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : UInt32 := ((((255 : UInt32)).toInt32).abs).toUInt32
    r.set (((List.range ((1180591620717411303424 + 191 : Nat) % 40)).foldl (fun (la : FloatArray) (lv : Nat) => la.push (lv.toFloat * (if (f2 a0 (7960022963562320012 : USize)) then (((((#[(2.5 : Float), (Float.ofNat 46)] : Array Float)).map (· * acc)).filter (· < 1000)).foldl (· + ·) 0) else (Float.floor (Float.ofNat 296))))) (FloatArray.emptyWithCapacity 4)).foldl (· + ·) 0)
    if (false) && i % 5 == 0 then throw (IO.userError msg)
    cell.modify (· + ((((if false then (#[(525454235223 : UInt64), (9218868437227405312 : UInt64)] : Array UInt64) else (#[(4845873199050653696 : UInt64), (18442240474082181120 : UInt64)] : Array UInt64))).foldl (· + ·) 0)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f4 (x : UInt64) (r : IO.Ref Float32) (cell : IO.Ref UInt64) (msg : String) (a0 : Float32) : IO Float32 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    r.modify fun acc => (if (f2 ((hlOptS (some ("😀 x" : String) : Option String))) ((3.0e-2 : Float)).toUSize) then acc else (a0 - (a0 - a0)))
    if (((2694667361 : USize) <= (a0).toUSize)) && i % 5 == 5 then throw (IO.userError msg)
    cell.modify (· + (i + (((match (none : Option UInt64) with | some v => v * (3 : UInt64) + (131712457415295 : UInt64) | none => (131712457415295 : UInt64)) : UInt64))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {(f0 (some (#[((17989241140504072 : UInt64) ^^^ z), ((255 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64)) (Float32.ofBits (((Float32.ofBits 2829598)).toBits ^^^ z.toUInt32))).show}"
  IO.println s!"f0: {(f0 (some (#[] : Array UInt64) : Option (Array UInt64)) (Float32.ofBits (((Float32.ofNat 158)).toBits ^^^ z.toUInt32))).show}"
  IO.println s!"f0: {(f0 (some (#[] : Array UInt64) : Option (Array UInt64)) (Float32.ofBits (((Float32.ofNat 201)).toBits ^^^ z.toUInt32))).show}"
  IO.println s!"f0: {(f0 (some (#[] : Array UInt64) : Option (Array UInt64)) (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))).show}"
  IO.println s!"f0: {(f0 (none : Option (Array UInt64)) (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))).show}"
  IO.println s!"f0: {(f0 (some (#[((65535 : UInt64) ^^^ z), ((44 : UInt64) ^^^ z), ((12348 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64)) (Float32.ofBits (((Float32.ofBits 484414722)).toBits ^^^ z.toUInt32))).show}"
  IO.println s!"f0: {(f0 (some (#[] : Array UInt64) : Option (Array UInt64)) (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))).show}"
  IO.println s!"f0: {(f0 (some (#[((23045 : UInt64) ^^^ z), ((0 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64)) (Float32.ofBits (((Float32.ofNat 713)).toBits ^^^ z.toUInt32))).show}"
  IO.println s!"f1: {((f1 (#[(Float32.ofBits (((Float32.ofNat 726)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32))] : Array Float32) (some ("" : String) : Option String) ((82 : UInt8) ^^^ z.toUInt8)).1, (f1 (#[(Float32.ofBits (((Float32.ofNat 726)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32))] : Array Float32) (some ("" : String) : Option String) ((82 : UInt8) ^^^ z.toUInt8)).2.toBits)}"
  IO.println s!"f1: {((f1 (#[(Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (some ("??/" : String) : Option String) ((50 : UInt8) ^^^ z.toUInt8)).1, (f1 (#[(Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (some ("??/" : String) : Option String) ((50 : UInt8) ^^^ z.toUInt8)).2.toBits)}"
  IO.println s!"f1: {((f1 (#[(Float32.ofBits (((Float32.ofNat 363)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 157638860)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 2)).toBits ^^^ z.toUInt32))] : Array Float32) (some ("" : String) : Option String) ((146 : UInt8) ^^^ z.toUInt8)).1, (f1 (#[(Float32.ofBits (((Float32.ofNat 363)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 157638860)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 2)).toBits ^^^ z.toUInt32))] : Array Float32) (some ("" : String) : Option String) ((146 : UInt8) ^^^ z.toUInt8)).2.toBits)}"
  IO.println s!"f1: {((f1 (#[] : Array Float32) (some ("k\n\"" : String) : Option String) ((145 : UInt8) ^^^ z.toUInt8)).1, (f1 (#[] : Array Float32) (some ("k\n\"" : String) : Option String) ((145 : UInt8) ^^^ z.toUInt8)).2.toBits)}"
  IO.println s!"f1: {((f1 (#[(Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 217)).toBits ^^^ z.toUInt32))] : Array Float32) (none : Option String) ((82 : UInt8) ^^^ z.toUInt8)).1, (f1 (#[(Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 217)).toBits ^^^ z.toUInt32))] : Array Float32) (none : Option String) ((82 : UInt8) ^^^ z.toUInt8)).2.toBits)}"
  IO.println s!"f1: {((f1 (#[] : Array Float32) (some ("😀 x" : String) : Option String) ((7 : UInt8) ^^^ z.toUInt8)).1, (f1 (#[] : Array Float32) (some ("😀 x" : String) : Option String) ((7 : UInt8) ^^^ z.toUInt8)).2.toBits)}"
  IO.println s!"f1: {((f1 (#[(Float32.ofBits (((Float32.ofNat 512)).toBits ^^^ z.toUInt32))] : Array Float32) (none : Option String) ((0 : UInt8) ^^^ z.toUInt8)).1, (f1 (#[(Float32.ofBits (((Float32.ofNat 512)).toBits ^^^ z.toUInt32))] : Array Float32) (none : Option String) ((0 : UInt8) ^^^ z.toUInt8)).2.toBits)}"
  IO.println s!"f1: {((f1 (#[] : Array Float32) (some ("k\n\"" : String) : Option String) ((196 : UInt8) ^^^ z.toUInt8)).1, (f1 (#[] : Array Float32) (some ("k\n\"" : String) : Option String) ((196 : UInt8) ^^^ z.toUInt8)).2.toBits)}"
  IO.println s!"f2: {f2 (some ("??/" : String) : Option String) ((255 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 (none : Option String) ((13830554455654793216 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 (some ("k\n\"" : String) : Option String) ((9221120237041090560 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 (some ("a" : String) : Option String) ((9223372036854775808 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 (some ("héllo" : String) : Option String) ((13275924 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 (some ("k\n\"" : String) : Option String) ((3476560129 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 (some ("k\n\"" : String) : Option String) ((18446744073709551615 : USize) ^^^ z.toUSize)}"
  IO.println s!"f2: {f2 (some ("😀 x" : String) : Option String) ((41539 : USize) ^^^ z.toUSize)}"
  let r ← IO.mkRef (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((9218868437227405312 : UInt64) ^^^ z) r c "boom" (some ("a" : String) : Option String) (#[] : Array SO)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 82)).toBits ^^^ z))
  let c ← IO.mkRef ((5152 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((18446744073709551615 : UInt64) ^^^ z) r c "boom" (some ("k\n\"" : String) : Option String) (#[(⟨some (toString (849 + z.toNat : Nat)), (671 + z.toNat : Nat)⟩ : SO), (⟨none, (1180591620717411303424 + 566 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 3609184994)).toBits ^^^ z))
  let c ← IO.mkRef ((69680166528491 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((187 : UInt64) ^^^ z) r c "boom" (none : Option String) (#[(⟨none, (128 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))
  let c ← IO.mkRef ((15392469794066199195 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((56418 : UInt64) ^^^ z) r c "boom" (none : Option String) (#[(⟨none, (141 + z.toNat : Nat)⟩ : SO), (⟨some (toString (1180591620717411303424 + 935 + z.toNat : Nat)), (919 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 768327804054)).toBits ^^^ z))
  let c ← IO.mkRef ((145792462287835 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((3 : UInt64) ^^^ z) r c "boom" (some ("k\n\"" : String) : Option String) (#[] : Array SO)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 4607182418800017408)).toBits ^^^ z))
  let c ← IO.mkRef ((157 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((1487882729 : UInt64) ^^^ z) r c "boom" (some ("??/" : String) : Option String) (#[] : Array SO)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 478)).toBits ^^^ z))
  let c ← IO.mkRef ((72740847840857 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((13974183579537745165 : UInt64) ^^^ z) r c "boom" (some ("k\n\"" : String) : Option String) (#[(⟨some (toString (865 + z.toNat : Nat)), (667 + z.toNat : Nat)⟩ : SO), (⟨some (toString (120 + z.toNat : Nat)), (210 + z.toNat : Nat)⟩ : SO), (⟨none, (637 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 793)).toBits ^^^ z))
  let c ← IO.mkRef ((11796630 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((13786 : UInt64) ^^^ z) r c "boom" (some ("😀 x" : String) : Option String) (#[(⟨some (toString (866 + z.toNat : Nat)), (364 + z.toNat : Nat)⟩ : SO), (⟨none, (47 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((196929484423 : UInt64) ^^^ z)
  try IO.println s!"f4: {(← f4 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((Float32.ofNat 389)).toBits ^^^ z.toUInt32))).toBits}"
  catch e => IO.println s!"f4: caught {e}"
  IO.println s!"f4: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofBits 3203046742)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((122978150677231 : UInt64) ^^^ z)
  try IO.println s!"f4: {(← f4 ((255 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))).toBits}"
  catch e => IO.println s!"f4: caught {e}"
  IO.println s!"f4: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofNat 139)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((256 : UInt64) ^^^ z)
  try IO.println s!"f4: {(← f4 ((12538825607745852209 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((Float32.ofNat 630)).toBits ^^^ z.toUInt32))).toBits}"
  catch e => IO.println s!"f4: caught {e}"
  IO.println s!"f4: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofBits 727923969)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((18580433067173177 : UInt64) ^^^ z)
  try IO.println s!"f4: {(← f4 ((18446744073709551615 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))).toBits}"
  catch e => IO.println s!"f4: caught {e}"
  IO.println s!"f4: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofBits 65535)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((16646573569630 : UInt64) ^^^ z)
  try IO.println s!"f4: {(← f4 ((221289667638155 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))).toBits}"
  catch e => IO.println s!"f4: caught {e}"
  IO.println s!"f4: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((145825398903098 : UInt64) ^^^ z)
  try IO.println s!"f4: {(← f4 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32))).toBits}"
  catch e => IO.println s!"f4: caught {e}"
  IO.println s!"f4: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((1 : UInt64) ^^^ z)
  try IO.println s!"f4: {(← f4 ((11606056011315 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32))).toBits}"
  catch e => IO.println s!"f4: caught {e}"
  IO.println s!"f4: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofNat 587)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((1262072341 : UInt64) ^^^ z)
  try IO.println s!"f4: {(← f4 ((35450044301 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32))).toBits}"
  catch e => IO.println s!"f4: caught {e}"
  IO.println s!"f4: ref {(← r.get).toBits} cell {← c.get}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
