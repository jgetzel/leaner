-- decls: f0 f1 f2 hApp hAppF hFirst hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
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
@[noinline] def f0 (a0 : UInt64) (a1 : (Std.HashMap UInt64 UInt64)) (a2 : Shape) : HS :=
  let v0 : ByteArray := ((ByteArray.emptyWithCapacity 4).push (227 : UInt8))
  let v1 : UInt32 := ((((9221120237041090560 : USize) + (4845873199050653696 : USize)) % (if false then (8698768041589187217 : USize) else (46721204720866852 : USize)))).toUInt32
  let v2 : UInt8 := (179 : UInt8)
  let v3 : (UInt64 × Float) := (if (if (if true then false else true) then ((a1).contains a0) else (false ^^ true)) then (((((#[] : Array (UInt64 × Float))).push (((18446744073709551615 : UInt64), (3.0e-2 : Float)) : UInt64 × Float)))[((((4223 : UInt64) <<< a0)) % 8).toNat]!) else ((((((a0, (0.0 : Float)) : UInt64 × Float))).1 + (if true then (475764997486 : UInt64) else (12 : UInt64)), ((((a0, (0.0 : Float)) : UInt64 × Float))).2)))
  ((⟨(((a1).get? ((13391465326215586 : USize)).toUInt64)), (Except.ok (44 : UInt64) : Except String UInt64), a0⟩ : HS))

partial def l1 (i : UInt64) (n : UInt64) (acc : UInt16) (a0 : Int16) (a1 : Bool) (a2 : (Array (UInt64 × Float))) : UInt16 :=
  let v0 : Float := (((⟨(9223372036854775808 : UInt64), (1.0e10 : Float), (219 : UInt8), (1180591620717411303424 + 687 : Nat)⟩ : Pt)).b)
  let v1 : Pt := ((⟨(((((a2).push (((1 : UInt64), (Float.ofNat 288)) : UInt64 × Float))).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0)), (Float.sin (((⟨(2957644487 : UInt64), (Float.ofBits 10), (58 : UInt8), true⟩ : Q)).b)), ((i).toUSize).toUInt8, (((((#[(-4611686018427387904 : Int)] : Array Int)).foldl (· + ·) 0)).toNat)⟩ : Pt))
  if i < n then l1 (i + 1) n ((acc + acc) ^^^ acc) a0 a1 a2 else acc

@[noinline] def f1 (x : UInt64) (acc0 : UInt16) (a0 : Int16) (a1 : Bool) (a2 : (Array (UInt64 × Float))) : UInt16 := l1 0 (x % 12) acc0 a0 a1 a2

@[noinline] def f2 (a0 : UInt16) (a1 : USize) (a2 : Int16) : UInt64 :=
  let v0 : (Std.HashMap UInt64 UInt64) := (((if (((255 : UInt8)).toInt8 == ((0 : UInt8)).toInt8) then (if false then ((({} : Std.HashMap UInt64 UInt64).insert (30028 : UInt64) (11347219 : UInt64)).insert (9218868437227405312 : UInt64) (214528748994968 : UInt64)) else (((({} : Std.HashMap UInt64 UInt64).insert (27806946215287654 : UInt64) (144187563475488 : UInt64)).insert (1 : UInt64) (9218868437227405312 : UInt64)).insert (255 : UInt64) (11279382290391436162 : UInt64))) else ((({} : Std.HashMap UInt64 UInt64)).erase (1075434258147 : UInt64)))).insert (32 : UInt64) ((Float.ofNat 159)).toUInt64)
  let v1 : UInt16 := (56140 : UInt16)
  let v2 : (Option UInt64) := (((((match hvRunM (((#[(2 : UInt64), (9221120237041090560 : UInt64), (6146 : UInt64)] : Array UInt64)).pop) ((((#[(((69394522283028873 : UInt64), (Float.ofNat 451)) : UInt64 × Float), (((466427125366 : UInt64), (Float.ofBits 2)) : UInt64 × Float), (((131289 : UInt64), (7.125 : Float)) : UInt64 × Float)] : Array (UInt64 × Float))).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0)) ((4294967295 : UInt64) + (1870657446182 : UInt64)) with | .ok (s, a) => a.push s | .error _ => #[]))).toList.find? (· > ((hSumA ((#[] : Array UInt64)) (((((8 : Nat), (1180591620717411303424 + 587 : Nat)) : Nat × Nat)).1) 0)))))
  (((((if (if false then true else false) then (if true then (#[(18446744073709551615 : UInt64)] : Array UInt64) else (#[(4845873199050653696 : UInt64), (9223372036854775808 : UInt64), (8277465165069756943 : UInt64)] : Array UInt64)) else ((((#[(243658377787622 : UInt64), (4410680 : UInt64), (37137013206558319 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => lv ^^^ (2802480 : UInt64)))))).filter (fun (lv : UInt64) => lv % (((if false then (15814243982378920 : UInt64) else (7 : UInt64)) % ((((#[] : Array (UInt64 × Float))).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0))) ||| 1) != 0)).map (· * ((if false then (15814243982378920 : UInt64) else (7 : UInt64)) % ((((#[] : Array (UInt64 × Float))).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0))))).foldl (· + ·) (0 : UInt64))

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {(f0 ((7 : UInt64) ^^^ z) (({} : Std.HashMap UInt64 UInt64).insert ((8511068465681150389 : UInt64) ^^^ z) ((64024180490120574 : UInt64) ^^^ z)) (Shape.circle (Float.ofBits (((Float.ofNat 371)).toBits ^^^ z)))).show}"
  IO.println s!"f0: {(f0 ((2285554623 : UInt64) ^^^ z) ((({} : Std.HashMap UInt64 UInt64).insert ((1132009377 : UInt64) ^^^ z) ((2 : UInt64) ^^^ z)).insert ((155732906495 : UInt64) ^^^ z) ((985183 : UInt64) ^^^ z)) Shape.empty).show}"
  IO.println s!"f0: {(f0 ((421900796 : UInt64) ^^^ z) ({} : Std.HashMap UInt64 UInt64) (Shape.circle (Float.ofBits (((Float.ofBits 4294967295)).toBits ^^^ z)))).show}"
  IO.println s!"f0: {(f0 ((33445 : UInt64) ^^^ z) ((({} : Std.HashMap UInt64 UInt64).insert ((606938061 : UInt64) ^^^ z) ((9221120237041090560 : UInt64) ^^^ z)).insert ((143828497719 : UInt64) ^^^ z) ((18446744073709551615 : UInt64) ^^^ z)) (Shape.rect ((65535 : UInt32) ^^^ z.toUInt32) ((5458 : UInt32) ^^^ z.toUInt32) (733 + z.toNat : Nat))).show}"
  IO.println s!"f0: {(f0 ((2 : UInt64) ^^^ z) ((({} : Std.HashMap UInt64 UInt64).insert ((65535 : UInt64) ^^^ z) ((13830554455654793216 : UInt64) ^^^ z)).insert ((34068 : UInt64) ^^^ z) ((13282521142714615 : UInt64) ^^^ z)) (Shape.rect ((65535 : UInt32) ^^^ z.toUInt32) ((16194143 : UInt32) ^^^ z.toUInt32) (754 + z.toNat : Nat))).show}"
  IO.println s!"f0: {(f0 ((18442240474082181120 : UInt64) ^^^ z) (((({} : Std.HashMap UInt64 UInt64).insert ((0 : UInt64) ^^^ z) ((65535 : UInt64) ^^^ z)).insert ((9218868437227405312 : UInt64) ^^^ z) ((323879942307 : UInt64) ^^^ z)).insert ((6336018954435186263 : UInt64) ^^^ z) ((4440762 : UInt64) ^^^ z)) (Shape.rect ((2098220875 : UInt32) ^^^ z.toUInt32) ((0 : UInt32) ^^^ z.toUInt32) (714 + z.toNat : Nat))).show}"
  IO.println s!"f0: {(f0 ((9221120237041090560 : UInt64) ^^^ z) (((({} : Std.HashMap UInt64 UInt64).insert ((8571709 : UInt64) ^^^ z) ((13181898 : UInt64) ^^^ z)).insert ((59805 : UInt64) ^^^ z) ((65535 : UInt64) ^^^ z)).insert ((12610188194286602616 : UInt64) ^^^ z) ((8478205 : UInt64) ^^^ z)) Shape.empty).show}"
  IO.println s!"f0: {(f0 ((13684618 : UInt64) ^^^ z) (({} : Std.HashMap UInt64 UInt64).insert ((9221120237041090560 : UInt64) ^^^ z) ((9218868437227405312 : UInt64) ^^^ z)) (Shape.rect ((2481166980 : UInt32) ^^^ z.toUInt32) ((0 : UInt32) ^^^ z.toUInt32) (245 + z.toNat : Nat))).show}"
  IO.println s!"f1: {f1 ((255 : UInt64) ^^^ z) ((1 : UInt16) ^^^ z.toUInt16) (((48804 : UInt16) ^^^ z.toUInt16)).toInt16 (false != (z == 7)) (#[((((42157172292206756 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((22091 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 1095843109)).toBits ^^^ z))) : UInt64 × Float), ((((698 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 820)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"f1: {f1 ((266889151088504 : UInt64) ^^^ z) ((37759 : UInt16) ^^^ z.toUInt16) (((256 : UInt16) ^^^ z.toUInt16)).toInt16 (true != (z == 7)) (#[((((14043987891866224874 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((65535 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 1116996)).toBits ^^^ z))) : UInt64 × Float), ((((9221120237041090560 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 10801198882415200)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"f1: {f1 ((9223372036854775808 : UInt64) ^^^ z) ((31217 : UInt16) ^^^ z.toUInt16) (((13 : UInt16) ^^^ z.toUInt16)).toInt16 (false != (z == 7)) (#[((((379247384 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((18442240474082181120 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"f1: {f1 ((187 : UInt64) ^^^ z) ((57734 : UInt16) ^^^ z.toUInt16) (((6282 : UInt16) ^^^ z.toUInt16)).toInt16 (false != (z == 7)) (#[((((46591 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 6721961521179040716)).toBits ^^^ z))) : UInt64 × Float), ((((251313762534096 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 18446744073709551615)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"f1: {f1 ((76634602644367 : UInt64) ^^^ z) ((37399 : UInt16) ^^^ z.toUInt16) (((1769 : UInt16) ^^^ z.toUInt16)).toInt16 (true != (z == 7)) (#[((((7776047883311988482 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 255)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"f1: {f1 ((3 : UInt64) ^^^ z) ((180 : UInt16) ^^^ z.toUInt16) (((65535 : UInt16) ^^^ z.toUInt16)).toInt16 (false != (z == 7)) (#[((((13636875 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 18442240474082181120)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"f1: {f1 ((9218868437227405312 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) (((0 : UInt16) ^^^ z.toUInt16)).toInt16 (false != (z == 7)) (#[((((1 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"f1: {f1 ((0 : UInt64) ^^^ z) ((36235 : UInt16) ^^^ z.toUInt16) (((5470 : UInt16) ^^^ z.toUInt16)).toInt16 (true != (z == 7)) (#[] : Array (UInt64 × Float))}"
  IO.println s!"f2: {f2 ((41435 : UInt16) ^^^ z.toUInt16) ((1032740535347 : USize) ^^^ z.toUSize) (((3706 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f2: {f2 ((8780 : UInt16) ^^^ z.toUInt16) ((0 : USize) ^^^ z.toUSize) (((0 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f2: {f2 ((173 : UInt16) ^^^ z.toUInt16) ((2648943463 : USize) ^^^ z.toUSize) (((60995 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f2: {f2 ((0 : UInt16) ^^^ z.toUInt16) ((1017562880 : USize) ^^^ z.toUSize) (((54979 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f2: {f2 ((25393 : UInt16) ^^^ z.toUInt16) ((12061156764840629076 : USize) ^^^ z.toUSize) (((0 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f2: {f2 ((44597 : UInt16) ^^^ z.toUInt16) ((66227426718130483 : USize) ^^^ z.toUSize) (((54544 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f2: {f2 ((4671 : UInt16) ^^^ z.toUInt16) ((15832971 : USize) ^^^ z.toUSize) (((7067 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f2: {f2 ((3 : UInt16) ^^^ z.toUInt16) ((18446744073709551615 : USize) ^^^ z.toUSize) (((65535 : UInt16) ^^^ z.toUInt16)).toInt16}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
