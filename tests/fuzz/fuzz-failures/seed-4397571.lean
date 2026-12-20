-- decls: f0 f1 f2 f3 f4 hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN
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
partial def l0 (i : UInt64) (n : UInt64) (acc : FloatArray) (a0 : Int) (a1 : (Except String (Option UInt64))) (a2 : (Except String (Option UInt64))) : FloatArray :=
  if i < n then l0 (i + 1) n (((((FloatArray.emptyWithCapacity 4).push (7.125 : Float)).push (Float.ofNat 11))).push (if (((33408 : UInt32)).toInt32 <= ((3729354779 : UInt32)).toInt32) then (Float.ofBits 65535) else (if true then (1.0e10 : Float) else (Float.ofBits 0)))) a0 a1 a2 else acc

@[noinline] def f0 (x : UInt64) (acc0 : FloatArray) (a0 : Int) (a1 : (Except String (Option UInt64))) (a2 : (Except String (Option UInt64))) : FloatArray := l0 0 (x % 12) acc0 a0 a1 a2

@[noinline] def f1 (a0 : E) (a1 : USize) (a2 : ByteArray) : UInt8 :=
  let v0 : Nat := ((sPN 0 (959 : Nat) (((((((#[((("héllo" : String), (349 : Nat)) : String × Nat), ((("" : String), (412 : Nat)) : String × Nat)] : Array (String × Nat))).modify (((4970803709010409449 : UInt64)) % 8).toNat (fun p => (p.1 ++ "x", p.2 * 3)))).foldl (fun (s : Nat) (p : (String × Nat)) => s + p.1.length + p.2) 0)), 1)))
  (0 : UInt8)

@[noinline] def f2 (x : UInt64) (r : IO.Ref USize) (cell : IO.Ref UInt64) (msg : String)  : IO USize := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : Float32 := (((⟨(Float32.ofBits 525179582), ((6533 : UInt32)).toInt32, ((0 : UInt8)).toInt8, (6309 : UInt16)⟩ : V)).x)
    let v1 : Nat := ((sPN 0 (1180591620717411303424 + 258 : Nat) (((Id.run (forIn (((#[] : Array (String × Nat))).modify ((i) % 8).toNat (fun p => (p.1 ++ "x", p.2 * 3))) (0 : Nat) fun (p : (String × Nat)) (s : Nat) => pure (ForInStep.yield (s * 3 + p.1.length + p.2))))), 1)))
    r.set ((((1155136090 : UInt32)).toUSize ||| ((2.5 : Float)).toUSize) + (if (((255 : UInt8)).toInt8 < ((87 : UInt8)).toInt8) then (acc - acc) else (0 : USize)))
    if (((((let sh := (none : Option (Array UInt64)); ((match sh with | some p => p.size | none => 3) : Nat) + ((match (sh <|> (none : Option (Array UInt64))) with | some p => p.size | none => 4) : Nat))) <= (((780 : Nat) / (585 : Nat)))))) && i % 5 == 1 then throw (IO.userError msg)
    cell.modify (· + (((hIdN 1 hApp) (hAdd3 ((sPts ((#[] : Array Pt).push (⟨(13334034 : UInt64), (7.125 : Float), (207 : UInt8), (256 : Nat)⟩ : Pt)) 0 0)) 2) ((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match (some (#[(207 : UInt64), (4739899 : UInt64), (2075143 : UInt64)] : Array UInt64) : Option (Array UInt64)) with | some p => p.size | none => 5) : Nat)) i)) + hIdN 2 (hAdd3 (((some (614813733738 : UInt64) : Option UInt64)).getD i)) 4 ((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match (some (#[(207 : UInt64), (4739899 : UInt64), (2075143 : UInt64)] : Array UInt64) : Option (Array UInt64)) with | some p => p.size | none => 5) : Nat)) i)))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f3 (a0 : Int16) (a1 : FloatArray) : USize :=
  let v0 : Float32 := (if ((((7847292 : UInt64)).toInt64).toInt32 != (if false then ((182 : UInt32)).toInt32 else ((52558 : UInt32)).toInt32)) then (if false then (Float32.abs (3.0e-2 : Float32)) else (if false then (2.5 : Float32) else (Float32.ofNat 235))) else (Float32.ofBits 253276392))
  let v1 : UInt64 := ((hNear ((#[((let sa := (some (#[] : Array UInt64) : Option (Array UInt64)); let sb := (some (#[(3239344228 : UInt64)] : Array UInt64) : Option (Array UInt64)); (#[sa, sb, sa])[((264827710136076 : UInt64) % 4).toNat]?.getD sb)), ((none : Option (Array UInt64)))].foldl (fun (s : Nat) (o : Option (Array UInt64)) => s * 3 + ((match o with | some p => p.size | none => 1) : Nat)) 0)) (((1 : Int) + Int.ofNat ((39 : UInt8)).toNat).toNat)))
  (35613 : USize)

@[noinline] def f4 (a0 : (Option Int)) (a1 : Int64) : (List UInt64) :=
  let v0 : Nat := ((sPN 0 (830 : Nat) ((if (a1 != a1) then ((((((#[] : Array Pt).push (⟨(34458392849510624 : UInt64), (Float.ofNat 562), (0 : UInt8), (998 : Nat)⟩ : Pt)).push (⟨(13830554455654793216 : UInt64), (Float.ofNat 340), (61 : UInt8), (858 : Nat)⟩ : Pt)).push (⟨(54202 : UInt64), (Float.ofNat 631), (35 : UInt8), (13 : Nat)⟩ : Pt))).size) else (((66056647127187 : UInt64)).toNat)), 1)))
  let v1 : UInt8 := ((if (if true then true else true) then (f1 (⟨(508 : Nat), ("" : String), (102 : Nat)⟩ : E) (255373725584 : USize) ((((ByteArray.emptyWithCapacity 4).push (7 : UInt8)).push (255 : UInt8)).push (142 : UInt8))) else ((127 : UInt16)).toUInt8) / (if true then ((hRangeB (ByteArray.emptyWithCapacity 4) v0)) else (if true then (254 : UInt8) else (173 : UInt8))))
  let v2 : UInt64 := (if false then (if (((228 : UInt8)).toInt8 != ((37 : UInt8)).toInt8) then (((⟨(4294967295 : UInt64), (1.0e10 : Float), (239 : UInt8), (1180591620717411303424 + 746 : Nat)⟩ : Pt)).a) else (if true then (4845873199050653696 : UInt64) else (10624539 : UInt64))) else ((hNear ((let pr := hIdN 1 ((some ("héllo" : String) : Option String), v0); ((match pr.1 with | some p => p.length | none => 2) : Nat) + pr.2)) v0)))
  ((((((v2 :: ([(256 : UInt64)] : List UInt64)))).reverse)).reverse)

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {((f0 ((4607182418800017408 : UInt64) ^^^ z) (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 954677557818)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 307)).toBits ^^^ z))) (-7 : Int) (Except.ok (some ((256 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.error ("" : String) : Except String (Option UInt64))).data.map Float.toBits)}"
  IO.println s!"f0: {((f0 ((416400991 : UInt64) ^^^ z) (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 54189486672834622)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 282)).toBits ^^^ z))) ((3000000000 : Int) + Int.ofNat (((212 : UInt8) ^^^ z.toUInt8)).toNat) (Except.ok (some ((13939841 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.ok (some ((13442616540119512839 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))).data.map Float.toBits)}"
  IO.println s!"f0: {((f0 ((224 : UInt64) ^^^ z) ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 150)).toBits ^^^ z))) ((-9223372036854775807 : Int) + Int.ofNat (((127 : UInt8) ^^^ z.toUInt8)).toNat) (Except.ok (none : Option UInt64) : Except String (Option UInt64)) (Except.ok (none : Option UInt64) : Except String (Option UInt64))).data.map Float.toBits)}"
  IO.println s!"f0: {((f0 ((9223372036854775808 : UInt64) ^^^ z) (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 14795343877408351858)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 4294967295)).toBits ^^^ z))) (4611686018427387903 : Int) (Except.ok (some ((13830554455654793216 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.ok (none : Option UInt64) : Except String (Option UInt64))).data.map Float.toBits)}"
  IO.println s!"f0: {((f0 ((60084978486414664 : UInt64) ^^^ z) ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) (1 : Int) (Except.ok (some ((65535 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.ok (some ((69322393569829981 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))).data.map Float.toBits)}"
  IO.println s!"f0: {((f0 ((0 : UInt64) ^^^ z) (FloatArray.emptyWithCapacity 4) ((-0 : Int) + Int.ofNat (((255 : UInt8) ^^^ z.toUInt8)).toNat) (Except.ok (none : Option UInt64) : Except String (Option UInt64)) (Except.error ("a" : String) : Except String (Option UInt64))).data.map Float.toBits)}"
  IO.println s!"f0: {((f0 ((9223372036854775808 : UInt64) ^^^ z) (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 65535)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 256)).toBits ^^^ z))) ((1000000007 : Int) + Int.ofNat (((145 : UInt8) ^^^ z.toUInt8)).toNat) (Except.ok (some ((309857073 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.ok (none : Option UInt64) : Except String (Option UInt64))).data.map Float.toBits)}"
  IO.println s!"f0: {((f0 ((27082603271777754 : UInt64) ^^^ z) ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 702)).toBits ^^^ z))) (-4611686018427387903 : Int) (Except.error ("??/" : String) : Except String (Option UInt64)) (Except.ok (some ((1 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))).data.map Float.toBits)}"
  IO.println s!"f1: {f1 (⟨(406 + z.toNat : Nat), ("k\n\"" : String), (1180591620717411303424 + 644 + z.toNat : Nat)⟩ : E) ((47862237922 : USize) ^^^ z.toUSize) ((ByteArray.emptyWithCapacity 4).push ((102 : UInt8) ^^^ z.toUInt8))}"
  IO.println s!"f1: {f1 (⟨(167 + z.toNat : Nat), ("??/" : String), (410 + z.toNat : Nat)⟩ : E) ((3 : USize) ^^^ z.toUSize) (ByteArray.emptyWithCapacity 4)}"
  IO.println s!"f1: {f1 (⟨(1180591620717411303424 + 323 + z.toNat : Nat), ("héllo" : String), (698 + z.toNat : Nat)⟩ : E) ((15410382517932833481 : USize) ^^^ z.toUSize) (ByteArray.emptyWithCapacity 4)}"
  IO.println s!"f1: {f1 (⟨(683 + z.toNat : Nat), ("k\n\"" : String), (1180591620717411303424 + 993 + z.toNat : Nat)⟩ : E) ((207 : USize) ^^^ z.toUSize) ((((ByteArray.emptyWithCapacity 4).push ((227 : UInt8) ^^^ z.toUInt8)).push ((2 : UInt8) ^^^ z.toUInt8)).push ((64 : UInt8) ^^^ z.toUInt8))}"
  IO.println s!"f1: {f1 (⟨(837 + z.toNat : Nat), ("a" : String), (47 + z.toNat : Nat)⟩ : E) ((70536246851498919 : USize) ^^^ z.toUSize) (((ByteArray.emptyWithCapacity 4).push ((0 : UInt8) ^^^ z.toUInt8)).push ((255 : UInt8) ^^^ z.toUInt8))}"
  IO.println s!"f1: {f1 (⟨(608 + z.toNat : Nat), ("??/" : String), (175 + z.toNat : Nat)⟩ : E) ((4294967295 : USize) ^^^ z.toUSize) (((ByteArray.emptyWithCapacity 4).push ((107 : UInt8) ^^^ z.toUInt8)).push ((0 : UInt8) ^^^ z.toUInt8))}"
  IO.println s!"f1: {f1 (⟨(302 + z.toNat : Nat), ("a" : String), (786 + z.toNat : Nat)⟩ : E) ((5584391363615228565 : USize) ^^^ z.toUSize) ((ByteArray.emptyWithCapacity 4).push ((0 : UInt8) ^^^ z.toUInt8))}"
  IO.println s!"f1: {f1 (⟨(1180591620717411303424 + 817 + z.toNat : Nat), ("a" : String), (432 + z.toNat : Nat)⟩ : E) ((15422885 : USize) ^^^ z.toUSize) (((ByteArray.emptyWithCapacity 4).push ((25 : UInt8) ^^^ z.toUInt8)).push ((0 : UInt8) ^^^ z.toUInt8))}"
  let r ← IO.mkRef ((15943685 : USize) ^^^ z.toUSize)
  let c ← IO.mkRef ((96 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((3244256235 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((7 : USize) ^^^ z.toUSize)
  let c ← IO.mkRef ((8804928 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((14591254323165791081 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((80512602291 : USize) ^^^ z.toUSize)
  let c ← IO.mkRef ((2268097380 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((3064793815 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((3 : USize) ^^^ z.toUSize)
  let c ← IO.mkRef ((12 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((7 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((18344512643309897 : USize) ^^^ z.toUSize)
  let c ← IO.mkRef ((3752082328686 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((54749903667706280 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((13525034793506333882 : USize) ^^^ z.toUSize)
  let c ← IO.mkRef ((2518026935 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((226916077299730 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((245310549385401566 : USize) ^^^ z.toUSize)
  let c ← IO.mkRef ((255 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((856499660385 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((232 : USize) ^^^ z.toUSize)
  let c ← IO.mkRef ((587944942 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((5963515024762550447 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  IO.println s!"f3: {f3 (((256 : UInt16) ^^^ z.toUInt16)).toInt16 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 5020101)).toBits ^^^ z)))}"
  IO.println s!"f3: {f3 (((64680 : UInt16) ^^^ z.toUInt16)).toInt16 (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 677)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 973)).toBits ^^^ z)))}"
  IO.println s!"f3: {f3 (((7 : UInt16) ^^^ z.toUInt16)).toInt16 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 740)).toBits ^^^ z))).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 145628861103444)).toBits ^^^ z)))}"
  IO.println s!"f3: {f3 (((0 : UInt16) ^^^ z.toUInt16)).toInt16 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 141)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 495)).toBits ^^^ z)))}"
  IO.println s!"f3: {f3 (((171 : UInt16) ^^^ z.toUInt16)).toInt16 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((0.0 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 891)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 618)).toBits ^^^ z)))}"
  IO.println s!"f3: {f3 (((13779 : UInt16) ^^^ z.toUInt16)).toInt16 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)))}"
  IO.println s!"f3: {f3 (((23861 : UInt16) ^^^ z.toUInt16)).toInt16 (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 56139)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 121848666079386)).toBits ^^^ z)))}"
  IO.println s!"f3: {f3 (((38215 : UInt16) ^^^ z.toUInt16)).toInt16 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 986)).toBits ^^^ z)))}"
  IO.println s!"f4: {f4 (some ((7 : Int) + Int.ofNat (((102 : UInt8) ^^^ z.toUInt8)).toNat) : Option Int) (((9769877449406954750 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 (some (4611686018427387904 : Int) : Option Int) (((22637893619283 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 (none : Option Int) (((0 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 (some (0 : Int) : Option Int) (((123 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 (none : Option Int) (((18446744073709551615 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 (none : Option Int) (((2018927714 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 (some ((9223372036854775808 : Int) + Int.ofNat (((95 : UInt8) ^^^ z.toUInt8)).toNat) : Option Int) (((57411843163210285 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 (some ((1 : Int) + Int.ofNat (((49 : UInt8) ^^^ z.toUInt8)).toNat) : Option Int) (((9007778904394644863 : UInt64) ^^^ z)).toInt64}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
