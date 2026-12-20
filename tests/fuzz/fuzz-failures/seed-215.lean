-- decls: f0 f1 f2 f3 hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN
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
inductive HNode where
  | ch (c : UInt64) | back (n : HNode) | seq (a b : HNode)
abbrev HCaps := Array (Option (Nat × Nat))
mutual
partial def hGo (s : Array UInt64) (n : HNode) (i : Nat) (acc : HCaps) (k : Nat → HCaps → Option (Nat × HCaps)) : Option (Nat × HCaps) :=
  match n with
  | .ch c => match s[i]? with
    | some x => if x % 4 == c % 4 then k (i + 1) (acc.push (some (i, x.toNat % 16))) else none
    | none => none
  | .back b =>
    match (List.range (i + 1)).findSome? fun d => hGo s b (i - d) acc fun j c => if j == i then some (j, c) else none with
    | some (_, c) => k i c
    | none => none
  | .seq a b => hGo2 s a b i acc k
partial def hGo2 (s : Array UInt64) (a b : HNode) (i : Nat) (acc : HCaps) (k : Nat → HCaps → Option (Nat × HCaps)) : Option (Nat × HCaps) :=
  hGo s a i acc fun j c => hGo s b j c k
end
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
def hlBumpN : List Nat → List Nat
  | [] => []
  | x :: xs => (if x % 7 == 3 then x else x + 1) :: hlBumpN xs
def hlInsN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: hlInsN x ys
@[noinline] def hlHS (h : HS) (x : UInt64) : HS := { h with o := h.o.map (· + x), k := h.k ^^^ x }
set_option linter.unusedVariables false
@[noinline] def f0 (a0 : (Option Int)) (a1 : (Array (String × Nat))) : V :=
  let v0 : (Array (String × Nat)) := a1
  let v1 : UInt16 := (12257 : UInt16)
  let v2 : UInt64 := (((Array.zipWith (· * ·) ((#[] : Array UInt64)) (#[] : Array UInt64)).foldl (· ^^^ ·) 7))
  let v3 : (UInt64 × Float) := (((((#[] : Array (UInt64 × Float))).push (((54297 : UInt64), (Float.ofBits 27405858235148)) : UInt64 × Float)))[(((((let lys := (([(29068 : UInt64), (1979812 : UInt64), (191 : UInt64)] : List UInt64)).map (fun (lv : UInt64) => lv.toNat % 1000 + (v2).toNat % 7); (lys.length + lys.foldl (· + ·) 0).toUInt64)) >>> v2)) % 8).toNat]!)
  (if (((hAppI (fun (lv : Int) => lv * (-4611686018427387903 : Int) + ((-1000000007 : Int) + Int.ofNat ((0 : UInt8)).toNat)) ((1000000007 : Int) + Int.ofNat ((0 : UInt8)).toNat))) == (-1 : Int)) then ((⟨(Float32.ofBits 4294967295), (((42758 : UInt32)).toInt32 ||| ((1900032000 : UInt32)).toInt32), (if true then ((88 : UInt8)).toInt8 else ((76 : UInt8)).toInt8), (v1 / (54414 : UInt16))⟩ : V)) else ({ ({ (⟨(Float32.ofBits 2835150022), ((4294967295 : UInt32)).toInt32, ((176 : UInt8)).toInt8, (178 : UInt16)⟩ : V) with x := (0.0 : Float32) }) with x := (Float32.ofNat 12) }))

@[noinline] def f1 (a0 : UInt16) (a1 : Bool) (a2 : Float32) : UInt8 :=
  let v0 : Shape := ((Shape.rect (a0).toUInt32 (if (((none : Option Q)).isSome) then ((1 : UInt32) % (163 : UInt32)) else (0 : UInt32)) ((((#[(((9674 : UInt64), (7.125 : Float)) : UInt64 × Float), (((1 : UInt64), (0.0 : Float)) : UInt64 × Float)] : Array (UInt64 × Float)))).size)))
  let v1 : (Array Float32) := (#[(7.125 : Float32), (Float32.ofBits 1101356447)] : Array Float32)
  (((((ByteArray.emptyWithCapacity 4).push (if a1 then (188 : UInt8) else (229 : UInt8)))))[((((match ((let sh := (Except.ok (some (111 : UInt64) : Option UInt64) : Except String (Option UInt64)); match sh with | .ok none => (Except.error ("héllo" : String) : Except String (Option UInt64)) | _ => sh)) with | .ok (some v) => v + (9199648 : UInt64) | .ok none => (9199648 : UInt64) | .error s => s.length.toUInt64))) % 8).toNat]!)

@[noinline] def f2 (a0 : FloatArray) (a1 : USize) (a2 : (Option UInt64)) : Float32 :=
  let v0 : Float := (Float.ofBits 255301455350093)
  let v1 : Bool := (if (((255 : UInt16)).toInt16 < (((20058 : UInt16)).toInt16 % ((81 : UInt16)).toInt16)) then ((if false then (Float.ofBits 9223372036854775808) else v0) == v0) else (if (((1489407663 : UInt32)).toInt32 == ((0 : UInt32)).toInt32) then (((255 : UInt8)).toInt8 <= ((0 : UInt8)).toInt8) else (((61 : Nat) == (807 : Nat)))))
  ((((hApp (hAdd3 (1027612738 : UInt64) (18376607534254422 : UInt64)) (96 : UInt64)))).toFloat32 - (((44985 : UInt16) - (0 : UInt16))).toFloat32)

@[noinline] def f3 (a0 : (Option UInt64)) (a1 : UInt32) (a2 : UInt64) : UInt8 :=
  let v0 : U := ((hlU ((hvClass a2 ("a" : String) (⟨(14151830473345327066 : UInt64), (Float.ofNat 122), (96 : UInt8), (1180591620717411303424 + 366 : Nat)⟩ : Pt)))))
  (f1 (37607 : UInt16) ((4845873199050653696 : USize) == ((18442240474082181120 : UInt64)).toUSize) ((if false then (7.125 : Float32) else (Float32.ofNat 841)) / (if true then (Float32.ofNat 998) else (Float32.ofBits 99))))

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {(f0 (some (-0 : Int) : Option Int) (#[] : Array (String × Nat))).show}"
  IO.println s!"f0: {(f0 (none : Option Int) (#[] : Array (String × Nat))).show}"
  IO.println s!"f0: {(f0 (some (-18446744073709551616 : Int) : Option Int) (#[((("😀 x" : String), (1180591620717411303424 + 183 + z.toNat : Nat)) : String × Nat), ((("😀 x" : String), (1180591620717411303424 + 703 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).show}"
  IO.println s!"f0: {(f0 (none : Option Int) (#[((("" : String), (325 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).show}"
  IO.println s!"f0: {(f0 (some (3000000000 : Int) : Option Int) (#[((("héllo" : String), (399 + z.toNat : Nat)) : String × Nat), ((("" : String), (1180591620717411303424 + 501 + z.toNat : Nat)) : String × Nat), ((("k\n\"" : String), (53 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).show}"
  IO.println s!"f0: {(f0 (some (2147483647 : Int) : Option Int) (#[] : Array (String × Nat))).show}"
  IO.println s!"f0: {(f0 (some ((-9223372036854775807 : Int) + Int.ofNat (((86 : UInt8) ^^^ z.toUInt8)).toNat) : Option Int) (#[((("😀 x" : String), (1180591620717411303424 + 625 + z.toNat : Nat)) : String × Nat), ((("a" : String), (970 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).show}"
  IO.println s!"f0: {(f0 (some ((7 : Int) + Int.ofNat (((114 : UInt8) ^^^ z.toUInt8)).toNat) : Option Int) (#[((("k\n\"" : String), (1180591620717411303424 + 901 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).show}"
  IO.println s!"f1: {f1 ((0 : UInt16) ^^^ z.toUInt16) (true != (z == 7)) (Float32.ofBits (((Float32.ofNat 695)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f1: {f1 ((65535 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f1: {f1 ((63274 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (Float32.ofBits (((Float32.ofBits 3477707215)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f1: {f1 ((65535 : UInt16) ^^^ z.toUInt16) (true != (z == 7)) (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f1: {f1 ((65535 : UInt16) ^^^ z.toUInt16) (true != (z == 7)) (Float32.ofBits (((Float32.ofBits 1)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f1: {f1 ((9646 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (Float32.ofBits (((Float32.ofNat 15)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f1: {f1 ((0 : UInt16) ^^^ z.toUInt16) (true != (z == 7)) (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f1: {f1 ((0 : UInt16) ^^^ z.toUInt16) (false != (z == 7)) (Float32.ofBits (((Float32.ofBits 15670592)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f2: {(f2 (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 557649402411)).toBits ^^^ z))).push (Float.ofBits (((7.125 : Float)).toBits ^^^ z))) ((28956380957091 : USize) ^^^ z.toUSize) (some ((9221120237041090560 : UInt64) ^^^ z) : Option UInt64)).toBits}"
  IO.println s!"f2: {(f2 (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 810)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 178213935838900)).toBits ^^^ z))) ((232 : USize) ^^^ z.toUSize) (some ((1000688691906 : UInt64) ^^^ z) : Option UInt64)).toBits}"
  IO.println s!"f2: {(f2 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 39469630426426)).toBits ^^^ z))).push (Float.ofBits (((0.0 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 637)).toBits ^^^ z))) ((6523370 : USize) ^^^ z.toUSize) (some ((18442240474082181120 : UInt64) ^^^ z) : Option UInt64)).toBits}"
  IO.println s!"f2: {(f2 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))) ((14834800923941921808 : USize) ^^^ z.toUSize) (none : Option UInt64)).toBits}"
  IO.println s!"f2: {(f2 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 2)).toBits ^^^ z))) ((3014661830 : USize) ^^^ z.toUSize) (some ((4876322 : UInt64) ^^^ z) : Option UInt64)).toBits}"
  IO.println s!"f2: {(f2 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 843)).toBits ^^^ z))).push (Float.ofBits (((0.0 : Float)).toBits ^^^ z))).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) ((2006417170 : USize) ^^^ z.toUSize) (some ((34023174040050402 : UInt64) ^^^ z) : Option UInt64)).toBits}"
  IO.println s!"f2: {(f2 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((7.125 : Float)).toBits ^^^ z))) ((356017770443 : USize) ^^^ z.toUSize) (some ((3 : UInt64) ^^^ z) : Option UInt64)).toBits}"
  IO.println s!"f2: {(f2 (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 331)).toBits ^^^ z))).push (Float.ofBits (((7.125 : Float)).toBits ^^^ z))) ((55297380929965308 : USize) ^^^ z.toUSize) (none : Option UInt64)).toBits}"
  IO.println s!"f3: {f3 (some ((11941921 : UInt64) ^^^ z) : Option UInt64) ((21186 : UInt32) ^^^ z.toUInt32) ((53405 : UInt64) ^^^ z)}"
  IO.println s!"f3: {f3 (some ((2671002312 : UInt64) ^^^ z) : Option UInt64) ((3 : UInt32) ^^^ z.toUInt32) ((22668 : UInt64) ^^^ z)}"
  IO.println s!"f3: {f3 (none : Option UInt64) ((85 : UInt32) ^^^ z.toUInt32) ((255 : UInt64) ^^^ z)}"
  IO.println s!"f3: {f3 (some ((2 : UInt64) ^^^ z) : Option UInt64) ((62383 : UInt32) ^^^ z.toUInt32) ((255 : UInt64) ^^^ z)}"
  IO.println s!"f3: {f3 (none : Option UInt64) ((3 : UInt32) ^^^ z.toUInt32) ((18442240474082181120 : UInt64) ^^^ z)}"
  IO.println s!"f3: {f3 (none : Option UInt64) ((1500046315 : UInt32) ^^^ z.toUInt32) ((605378924 : UInt64) ^^^ z)}"
  IO.println s!"f3: {f3 (some ((13830554455654793216 : UInt64) ^^^ z) : Option UInt64) ((4237604222 : UInt32) ^^^ z.toUInt32) ((1828872734503143 : UInt64) ^^^ z)}"
  IO.println s!"f3: {f3 (some ((95559724898270 : UInt64) ^^^ z) : Option UInt64) ((7083217 : UInt32) ^^^ z.toUInt32) ((256 : UInt64) ^^^ z)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
