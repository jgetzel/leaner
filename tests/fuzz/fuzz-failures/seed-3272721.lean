-- decls: f0 f1 hApp hAppF hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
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
@[noinline] def f0 (a0 : Int16) (a1 : USize) (a2 : UInt64) : (Except String (Option UInt64)) :=
  let v0 : (Array Int64) := (#[((4845873199050653696 : UInt64)).toInt64, ((222 : UInt64)).toInt64, ((245 : UInt64)).toInt64] : Array Int64)
  ((match ((let sa := (if true then (Except.error ("a" : String) : Except String UInt64) else (Except.error ("a" : String) : Except String UInt64)); (#[sa, (if false then (Except.ok (190686546926971 : UInt64) : Except String UInt64) else (Except.ok (13830554455654793216 : UInt64) : Except String UInt64)), sa])[(a2 % 4).toNat]?.getD sa)) with | .ok v => .ok (if v % 2 == 0 then some v else none) | .error s => .error s : Except String (Option UInt64)))

partial def l1 (i : UInt64) (n : UInt64) (acc : UInt64) (a0 : String) (a1 : USize) (a2 : (Option Int)) : UInt64 :=
  let v0 : Float32 := (Float32.ofBits ((if false then (0 : UInt32) else (0 : UInt32)) >>> (if true then (14486209 : UInt32) else (255 : UInt32))))
  let v1 : Int16 := (((((223 : UInt16)).toInt16).abs >>> (if true then ((41971 : UInt16)).toInt16 else ((57556 : UInt16)).toInt16)) ^^^ (((34163 : UInt16)).toInt16).abs)
  if i < n then l1 (i + 1) n (((hApp (fun (lv : UInt64) => lv * ((match hvRunM (#[] : Array UInt64) acc n with | .ok (s, a) => s + (a.push 1).size.toUInt64 | .error e => e.length.toUInt64)) + (((hIdN 1 hApp) (hAdd3 acc 2) (0 : UInt64) + hIdN 2 (hAdd3 i) 4 (0 : UInt64)))) n)) / (684786928 : UInt64)) a0 a1 a2 else acc

@[noinline] def f1 (x : UInt64) (acc0 : UInt64) (a0 : String) (a1 : USize) (a2 : (Option Int)) : UInt64 := l1 0 (x % 12) acc0 a0 a1 a2

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {f0 (((1 : UInt16) ^^^ z.toUInt16)).toInt16 ((9218868437227405312 : USize) ^^^ z.toUSize) ((13830554455654793216 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (((58164 : UInt16) ^^^ z.toUInt16)).toInt16 ((15774802009596718479 : USize) ^^^ z.toUSize) ((0 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (((28734 : UInt16) ^^^ z.toUInt16)).toInt16 ((154972965573638 : USize) ^^^ z.toUSize) ((91 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (((15549 : UInt16) ^^^ z.toUInt16)).toInt16 ((2 : USize) ^^^ z.toUSize) ((333842173678 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (((44739 : UInt16) ^^^ z.toUInt16)).toInt16 ((4607182418800017408 : USize) ^^^ z.toUSize) ((6857669 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (((7 : UInt16) ^^^ z.toUInt16)).toInt16 ((1050231614417 : USize) ^^^ z.toUSize) ((281809493947 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (((40312 : UInt16) ^^^ z.toUInt16)).toInt16 ((18442240474082181120 : USize) ^^^ z.toUSize) ((12525551393087715933 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (((65426 : UInt16) ^^^ z.toUInt16)).toInt16 ((152402515870382 : USize) ^^^ z.toUSize) ((45339 : UInt64) ^^^ z)}"
  IO.println s!"f1: {f1 ((866825 : UInt64) ^^^ z) ((4294967295 : UInt64) ^^^ z) ("??/" : String) ((42 : USize) ^^^ z.toUSize) (some (-9223372036854775808 : Int) : Option Int)}"
  IO.println s!"f1: {f1 ((48649 : UInt64) ^^^ z) ((158344 : UInt64) ^^^ z) ("" : String) ((5247863 : USize) ^^^ z.toUSize) (some (0 : Int) : Option Int)}"
  IO.println s!"f1: {f1 ((818089084192 : UInt64) ^^^ z) ((314450189757 : UInt64) ^^^ z) ("😀 x" : String) ((65535 : USize) ^^^ z.toUSize) (some (-2147483647 : Int) : Option Int)}"
  IO.println s!"f1: {f1 ((9041796755351685339 : UInt64) ^^^ z) ((256 : UInt64) ^^^ z) ("😀 x" : String) ((2 : USize) ^^^ z.toUSize) (some (7 : Int) : Option Int)}"
  IO.println s!"f1: {f1 ((144 : UInt64) ^^^ z) ((273642044370659 : UInt64) ^^^ z) ("a" : String) ((4845873199050653696 : USize) ^^^ z.toUSize) (some ((-4611686018427387903 : Int) + Int.ofNat (((174 : UInt8) ^^^ z.toUInt8)).toNat) : Option Int)}"
  IO.println s!"f1: {f1 ((26879340427771 : UInt64) ^^^ z) ((176416388972 : UInt64) ^^^ z) ("héllo" : String) ((4607182418800017408 : USize) ^^^ z.toUSize) (none : Option Int)}"
  IO.println s!"f1: {f1 ((9221120237041090560 : UInt64) ^^^ z) ((4607182418800017408 : UInt64) ^^^ z) ("" : String) ((4294967295 : USize) ^^^ z.toUSize) (none : Option Int)}"
  IO.println s!"f1: {f1 ((0 : UInt64) ^^^ z) ((7 : UInt64) ^^^ z) ("k\n\"" : String) ((81 : USize) ^^^ z.toUSize) (some (9223372036854775807 : Int) : Option Int)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
