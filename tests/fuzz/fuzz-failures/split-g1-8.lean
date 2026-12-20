-- decls: s8f0 s8f1 s8f2 hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN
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
@[noinline] def s8f0 (a0 : UInt8) (a1 : USize) : FloatArray :=
  let v0 : UInt8 := a0
  (((FloatArray.emptyWithCapacity 4).push (if (if true then true else true) then (Float.sin (2.5 : Float)) else (1.0e10 : Float))))

@[noinline] def s8f1 (a0 : (Array E)) : Float :=
  let v0 : UInt8 := (((4928865854983808659 : UInt64)).toUInt16).toUInt8
  let v1 : UInt32 := (((Float32.floor (Float32.ofNat 454))).toBits + (if (((2 : UInt16)).toInt16 == ((33751 : UInt16)).toInt16) then ((50758 : UInt32) >>> (2358866925 : UInt32)) else (if true then (3634836064 : UInt32) else (0 : UInt32))))
  let v2 : USize := (43301667132787954 : USize)
  let v3 : (List UInt64) := (([] : List UInt64))
  (((((7 : UInt64), (Float.ofNat 631)) : UInt64 × Float)).2)

-- user
import FuzzLib
set_option linter.unusedVariables false
@[noinline] def s8f2 (a0 : ByteArray) (a1 : E) (a2 : (Array (Nat × Nat))) : Q :=
  let v0 : (Std.HashMap UInt64 UInt64) := (({} : Std.HashMap UInt64 UInt64))
  let v1 : (Array Int64) := ((#[((((2676615207 : UInt64)).toInt64 <<< ((2919058050 : UInt64)).toInt64) ^^^ (((1 : UInt64)).toInt64 % ((1557260958 : UInt64)).toInt64)), ((((20491 : UInt16)).toInt16).toInt64 &&& ((6564487682411630327 : UInt64)).toInt64)] : Array Int64))
  ((((let sa := ((((#[] : Array Q)).find? (fun (q : Q) => q.a > (1005404357794 : UInt64)))); let sb := ((none : Option Q)); (#[sa, sb, sa])[(((3117 : UInt16)).toUInt64 % 4).toNat]?.getD sb))).getD (⟨(11990038 : UInt64), (Float.ofBits 305953094207), (255 : UInt8), false⟩ : Q))

def run8 (z : UInt64) : IO Unit := do
  IO.println s!"s8f0: {((s8f0 ((4 : UInt8) ^^^ z.toUInt8) ((1078056110358 : USize) ^^^ z.toUSize)).data.map Float.toBits)}"
  IO.println s!"s8f0: {((s8f0 ((0 : UInt8) ^^^ z.toUInt8) ((14860541993702861267 : USize) ^^^ z.toUSize)).data.map Float.toBits)}"
  IO.println s!"s8f0: {((s8f0 ((156 : UInt8) ^^^ z.toUInt8) ((9221120237041090560 : USize) ^^^ z.toUSize)).data.map Float.toBits)}"
  IO.println s!"s8f0: {((s8f0 ((82 : UInt8) ^^^ z.toUInt8) ((2310983136 : USize) ^^^ z.toUSize)).data.map Float.toBits)}"
  IO.println s!"s8f0: {((s8f0 ((212 : UInt8) ^^^ z.toUInt8) ((119220991586155 : USize) ^^^ z.toUSize)).data.map Float.toBits)}"
  IO.println s!"s8f0: {((s8f0 ((255 : UInt8) ^^^ z.toUInt8) ((13830554455654793216 : USize) ^^^ z.toUSize)).data.map Float.toBits)}"
  IO.println s!"s8f0: {((s8f0 ((0 : UInt8) ^^^ z.toUInt8) ((1059384 : USize) ^^^ z.toUSize)).data.map Float.toBits)}"
  IO.println s!"s8f0: {((s8f0 ((119 : UInt8) ^^^ z.toUInt8) ((148 : USize) ^^^ z.toUSize)).data.map Float.toBits)}"
  IO.println s!"s8f1: {(s8f1 (#[(⟨(1180591620717411303424 + 167 + z.toNat : Nat), ("😀 x" : String), (501 + z.toNat : Nat)⟩ : E)] : Array E)).toBits}"
  IO.println s!"s8f1: {(s8f1 (#[(⟨(1180591620717411303424 + 758 + z.toNat : Nat), ("??/" : String), (1180591620717411303424 + 642 + z.toNat : Nat)⟩ : E)] : Array E)).toBits}"
  IO.println s!"s8f1: {(s8f1 (#[(⟨(821 + z.toNat : Nat), ("a" : String), (581 + z.toNat : Nat)⟩ : E)] : Array E)).toBits}"
  IO.println s!"s8f1: {(s8f1 (#[] : Array E)).toBits}"
  IO.println s!"s8f1: {(s8f1 (#[(⟨(333 + z.toNat : Nat), ("" : String), (955 + z.toNat : Nat)⟩ : E), (⟨(1180591620717411303424 + 274 + z.toNat : Nat), ("" : String), (936 + z.toNat : Nat)⟩ : E)] : Array E)).toBits}"
  IO.println s!"s8f1: {(s8f1 (#[(⟨(45 + z.toNat : Nat), ("😀 x" : String), (623 + z.toNat : Nat)⟩ : E), (⟨(629 + z.toNat : Nat), ("??/" : String), (1180591620717411303424 + 98 + z.toNat : Nat)⟩ : E), (⟨(386 + z.toNat : Nat), ("" : String), (1180591620717411303424 + 597 + z.toNat : Nat)⟩ : E)] : Array E)).toBits}"
  IO.println s!"s8f1: {(s8f1 (#[(⟨(71 + z.toNat : Nat), ("" : String), (489 + z.toNat : Nat)⟩ : E)] : Array E)).toBits}"
  IO.println s!"s8f1: {(s8f1 (#[(⟨(1180591620717411303424 + 868 + z.toNat : Nat), ("a" : String), (184 + z.toNat : Nat)⟩ : E), (⟨(148 + z.toNat : Nat), ("" : String), (559 + z.toNat : Nat)⟩ : E)] : Array E)).toBits}"
  IO.println s!"s8f2: {(s8f2 (ByteArray.emptyWithCapacity 4) (⟨(511 + z.toNat : Nat), ("k\n\"" : String), (437 + z.toNat : Nat)⟩ : E) (#[(((1180591620717411303424 + 571 + z.toNat : Nat), (217 + z.toNat : Nat)) : Nat × Nat), (((452 + z.toNat : Nat), (1180591620717411303424 + 853 + z.toNat : Nat)) : Nat × Nat)] : Array (Nat × Nat))).show}"
  IO.println s!"s8f2: {(s8f2 (((ByteArray.emptyWithCapacity 4).push ((7 : UInt8) ^^^ z.toUInt8)).push ((36 : UInt8) ^^^ z.toUInt8)) (⟨(1180591620717411303424 + 292 + z.toNat : Nat), ("k\n\"" : String), (1180591620717411303424 + 698 + z.toNat : Nat)⟩ : E) (#[] : Array (Nat × Nat))).show}"
  IO.println s!"s8f2: {(s8f2 ((((ByteArray.emptyWithCapacity 4).push ((69 : UInt8) ^^^ z.toUInt8)).push ((234 : UInt8) ^^^ z.toUInt8)).push ((94 : UInt8) ^^^ z.toUInt8)) (⟨(127 + z.toNat : Nat), ("a" : String), (77 + z.toNat : Nat)⟩ : E) (#[(((121 + z.toNat : Nat), (1180591620717411303424 + 84 + z.toNat : Nat)) : Nat × Nat)] : Array (Nat × Nat))).show}"
  IO.println s!"s8f2: {(s8f2 ((((ByteArray.emptyWithCapacity 4).push ((0 : UInt8) ^^^ z.toUInt8)).push ((0 : UInt8) ^^^ z.toUInt8)).push ((255 : UInt8) ^^^ z.toUInt8)) (⟨(685 + z.toNat : Nat), ("" : String), (1180591620717411303424 + 740 + z.toNat : Nat)⟩ : E) (#[] : Array (Nat × Nat))).show}"
  IO.println s!"s8f2: {(s8f2 (((ByteArray.emptyWithCapacity 4).push ((52 : UInt8) ^^^ z.toUInt8)).push ((0 : UInt8) ^^^ z.toUInt8)) (⟨(919 + z.toNat : Nat), ("héllo" : String), (315 + z.toNat : Nat)⟩ : E) (#[(((744 + z.toNat : Nat), (408 + z.toNat : Nat)) : Nat × Nat), (((364 + z.toNat : Nat), (1180591620717411303424 + 916 + z.toNat : Nat)) : Nat × Nat), (((1180591620717411303424 + 269 + z.toNat : Nat), (678 + z.toNat : Nat)) : Nat × Nat)] : Array (Nat × Nat))).show}"
  IO.println s!"s8f2: {(s8f2 ((ByteArray.emptyWithCapacity 4).push ((0 : UInt8) ^^^ z.toUInt8)) (⟨(971 + z.toNat : Nat), ("😀 x" : String), (1180591620717411303424 + 532 + z.toNat : Nat)⟩ : E) (#[] : Array (Nat × Nat))).show}"
  IO.println s!"s8f2: {(s8f2 ((((ByteArray.emptyWithCapacity 4).push ((226 : UInt8) ^^^ z.toUInt8)).push ((193 : UInt8) ^^^ z.toUInt8)).push ((7 : UInt8) ^^^ z.toUInt8)) (⟨(9 + z.toNat : Nat), ("héllo" : String), (1180591620717411303424 + 674 + z.toNat : Nat)⟩ : E) (#[(((102 + z.toNat : Nat), (1180591620717411303424 + 933 + z.toNat : Nat)) : Nat × Nat)] : Array (Nat × Nat))).show}"
  IO.println s!"s8f2: {(s8f2 ((((ByteArray.emptyWithCapacity 4).push ((92 : UInt8) ^^^ z.toUInt8)).push ((117 : UInt8) ^^^ z.toUInt8)).push ((129 : UInt8) ^^^ z.toUInt8)) (⟨(222 + z.toNat : Nat), ("héllo" : String), (1180591620717411303424 + 589 + z.toNat : Nat)⟩ : E) (#[] : Array (Nat × Nat))).show}"

def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run8 z
  let a ← liveBlocks
  run8 z
  let b ← liveBlocks
  IO.println s!"s8 leak {(b : Int) - a}"
