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
@[noinline] def f0 (a0 : Pt) (a1 : UInt64) : Bool :=
  let v0 : (Array Float) := (#[(Float.ofNat 352), (Float.ofNat 721), (Float.ofNat 455)] : Array Float)
  let v1 : HS := ((⟨((hvFind ((((#[(369113038948 : UInt64), (256 : UInt64), (3 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => lv ^^^ a1))) a1)), ((Except.ok a1 : Except String UInt64)), (((hIdN 1 hApp) (hAdd3 (a1 ||| a1) 2) a1 + hIdN 2 (hAdd3 a1) 4 a1))⟩ : HS))
  (((((0 : UInt32)).toInt32 ^^^ ((3467952137 : UInt32)).toInt32)).toInt64 < ((if true then ((77 : UInt8)).toInt8 else ((33 : UInt8)).toInt8)).toInt64)

@[noinline] def f1 (x : UInt64) (r : IO.Ref UInt32) (cell : IO.Ref UInt64) (msg : String)  : IO UInt32 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    r.modify fun acc => ((((hApp (fun (lv : UInt64) => match (U.txt ("a" : String) (92 : Nat)) with | .nil => lv | .txt s _ => lv + s.length.toUInt64 | .pt q => lv ^^^ q.a) i))).toUInt32 >>> (if true then (acc / acc) else acc))
    if ((if (if true then true else true) then (f0 (⟨(15250593183109 : UInt64), (1.0e10 : Float), (255 : UInt8), (949 : Nat)⟩ : Pt) i) else (f0 (⟨(7 : UInt64), (1.0e10 : Float), (222 : UInt8), (1180591620717411303424 + 474 : Nat)⟩ : Pt) i))) && i % 5 == 2 then throw (IO.userError msg)
    cell.modify (· + i)
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (a0 : (Array Int64)) (a1 : USize) (a2 : (Nat × Nat)) : U :=
  let v0 : UInt8 := ((62425 : UInt32)).toUInt8
  let v1 : Int16 := (if (f0 ({ (⟨(14020288 : UInt64), (3.0e-2 : Float), (122 : UInt8), (719 : Nat)⟩ : Pt) with n := (942 : Nat) }) (2619936818 : UInt64)) then (((15607 : UInt16)).toInt16 <<< (-((19058 : UInt16)).toInt16)) else ((((0 : UInt8)).toInt8 / ((249 : UInt8)).toInt8)).toInt16)
  let v2 : UInt8 := (if ((((4607182418800017408 : UInt64)).toInt64 + ((4845873199050653696 : UInt64)).toInt64) <= ((1 : UInt64)).toInt64) then ((v0 - v0) * (v0 >>> v0)) else (v0 * (((65 : UInt8)).toInt8).toUInt8))
  (if (f0 ({ (⟨(64161 : UInt64), (2.5 : Float), (17 : UInt8), (231 : Nat)⟩ : Pt) with n := (774 : Nat) }) ((((([(3 : UInt64)] : List UInt64)).map (· + (3 : UInt64))).foldl (fun (lc lv : UInt64) => lc + ((#[(65535 : UInt64), (226169777973695 : UInt64)] : Array UInt64))[lv.toNat % (((#[(65535 : UInt64), (226169777973695 : UInt64)] : Array UInt64)).size + 1)]!) (0 : UInt64)))) then (U.txt ("??/" : String) (1180591620717411303424 + 773 : Nat)) else (if true then (U.txt ("k\n\"" : String) (752 : Nat)) else (if false then (U.txt ("" : String) (527 : Nat)) else (U.pt (⟨(9223372036854775808 : UInt64), (2.5 : Float), (102 : UInt8), (820 : Nat)⟩ : Pt)))))

@[noinline] def f3 (x : UInt64) (r : IO.Ref Shape) (cell : IO.Ref UInt64) (msg : String)  : IO Shape := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (i &&& i))
    if ((if ((18442240474082181120 : USize) < (12849451 : USize)) then (f0 (⟨(140894374650970 : UInt64), (Float.ofBits 821814366812), (75 : UInt8), (1180591620717411303424 + 931 : Nat)⟩ : Pt) i) else false)) && i % 5 == 1 then throw (IO.userError msg)
    r.modify fun acc => ((Shape.circle (((((#[(0.0 : Float)] : Array Float)).push (Float.ofBits 91)))[((((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match (none : Option Nat) with | some p => p | none => 5) : Nat)) i))) % 8).toNat]!)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f4 (a0 : U) (a1 : USize) (a2 : UInt32) : Int16 :=
  let v0 : Bool := (f0 ((⟨((64089593959914 : UInt64) >>> (7468804795051255154 : UInt64)), ((hSumF (((FloatArray.emptyWithCapacity 4).push (Float.ofBits 5863485205952)).push (0.0 : Float)) (886 : Nat) 0.0)), ((Float32.ofNat 776)).toUInt8, (((11561955 : UInt64)).toNat)⟩ : Pt)) ((((((if true then ([(9221120237041090560 : UInt64)] : List UInt64) else ([(143 : UInt64)] : List UInt64))).map (· * (18442240474082181120 : UInt64))).find? (fun (lv : UInt64) => lv % 5 == 0)).getD 9)))
  ((((Float.ofNat 830) * (Float.ofBits 18442240474082181120))).toInt8).toInt16

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {f0 (⟨((6480 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 253)).toBits ^^^ z)), ((32 : UInt8) ^^^ z.toUInt8), (898 + z.toNat : Nat)⟩ : Pt) ((9223372036854775808 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (⟨((161383590251785 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 206086831680796)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (721 + z.toNat : Nat)⟩ : Pt) ((1614701872090119702 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (⟨((192012342754 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4845873199050653696)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 172 + z.toNat : Nat)⟩ : Pt) ((1 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (⟨((3164629494627854596 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 247)).toBits ^^^ z)), ((252 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 578 + z.toNat : Nat)⟩ : Pt) ((1069924771366 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (⟨((2513751565 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((2 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 649 + z.toNat : Nat)⟩ : Pt) ((25637984508 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (⟨((1094669938441 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 209)).toBits ^^^ z)), ((3 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 773 + z.toNat : Nat)⟩ : Pt) ((9218868437227405312 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (⟨((0 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (973 + z.toNat : Nat)⟩ : Pt) ((10419 : UInt64) ^^^ z)}"
  IO.println s!"f0: {f0 (⟨((3982990125 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 3)).toBits ^^^ z)), ((148 : UInt8) ^^^ z.toUInt8), (372 + z.toNat : Nat)⟩ : Pt) ((6353563 : UInt64) ^^^ z)}"
  let r ← IO.mkRef ((2945159043 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((2150892 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((8849 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((0 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((267872641124147 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((4081514813 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((9223372036854775808 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((1969102894 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((1605590253 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((5950846 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((16509644820313869926 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((2353 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((13830554455654793216 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((9221120237041090560 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((2903827892 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((255 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((27525 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((61199269047501731 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((1297887900 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((2053562384 : UInt32) ^^^ z.toUInt32)
  let c ← IO.mkRef ((13156729244776595 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((203 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  IO.println s!"f2: {(f2 (#[(((158 : UInt64) ^^^ z)).toInt64] : Array Int64) ((243248591858794 : USize) ^^^ z.toUSize) (((395 + z.toNat : Nat), (1180591620717411303424 + 822 + z.toNat : Nat)) : Nat × Nat)).show}"
  IO.println s!"f2: {(f2 (#[] : Array Int64) ((80 : USize) ^^^ z.toUSize) (((810 + z.toNat : Nat), (1180591620717411303424 + 645 + z.toNat : Nat)) : Nat × Nat)).show}"
  IO.println s!"f2: {(f2 (#[(((13830554455654793216 : UInt64) ^^^ z)).toInt64, (((9218868437227405312 : UInt64) ^^^ z)).toInt64] : Array Int64) ((804241558 : USize) ^^^ z.toUSize) (((1180591620717411303424 + 837 + z.toNat : Nat), (584 + z.toNat : Nat)) : Nat × Nat)).show}"
  IO.println s!"f2: {(f2 (#[(((3 : UInt64) ^^^ z)).toInt64, (((934772629712 : UInt64) ^^^ z)).toInt64, (((12517451732508068156 : UInt64) ^^^ z)).toInt64] : Array Int64) ((20864 : USize) ^^^ z.toUSize) (((599 + z.toNat : Nat), (123 + z.toNat : Nat)) : Nat × Nat)).show}"
  IO.println s!"f2: {(f2 (#[] : Array Int64) ((999768162155 : USize) ^^^ z.toUSize) (((426 + z.toNat : Nat), (1180591620717411303424 + 493 + z.toNat : Nat)) : Nat × Nat)).show}"
  IO.println s!"f2: {(f2 (#[] : Array Int64) ((1980861769 : USize) ^^^ z.toUSize) (((943 + z.toNat : Nat), (107 + z.toNat : Nat)) : Nat × Nat)).show}"
  IO.println s!"f2: {(f2 (#[(((883823231 : UInt64) ^^^ z)).toInt64, (((256 : UInt64) ^^^ z)).toInt64] : Array Int64) ((3005384281 : USize) ^^^ z.toUSize) (((367 + z.toNat : Nat), (1180591620717411303424 + 941 + z.toNat : Nat)) : Nat × Nat)).show}"
  IO.println s!"f2: {(f2 (#[(((3 : UInt64) ^^^ z)).toInt64, (((10787 : UInt64) ^^^ z)).toInt64, (((48417493590052116 : UInt64) ^^^ z)).toInt64] : Array Int64) ((338823491213 : USize) ^^^ z.toUSize) (((491 + z.toNat : Nat), (1180591620717411303424 + 104 + z.toNat : Nat)) : Nat × Nat)).show}"
  let r ← IO.mkRef Shape.empty
  let c ← IO.mkRef ((91595018 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((10066270475210464 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef Shape.empty
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((4294967295 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (Shape.circle (Float.ofBits (((Float.ofNat 535)).toBits ^^^ z)))
  let c ← IO.mkRef ((7 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((6948912 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef Shape.empty
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((400099177695 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (Shape.rect ((112024144 : UInt32) ^^^ z.toUInt32) ((236411484 : UInt32) ^^^ z.toUInt32) (523 + z.toNat : Nat))
  let c ← IO.mkRef ((46 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((18446744073709551615 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef Shape.empty
  let c ← IO.mkRef ((9218868437227405312 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((256 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (Shape.circle (Float.ofBits (((Float.ofNat 930)).toBits ^^^ z)))
  let c ← IO.mkRef ((1 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((4769958800485786377 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (Shape.rect ((3 : UInt32) ^^^ z.toUInt32) ((6419219 : UInt32) ^^^ z.toUInt32) (128 + z.toNat : Nat))
  let c ← IO.mkRef ((696785809 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((9221120237041090560 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).show} cell {← c.get}"
  IO.println s!"f4: {f4 (U.pt (⟨((1051433825268 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 304)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 163 + z.toNat : Nat)⟩ : Pt)) ((44475 : USize) ^^^ z.toUSize) ((2138941756 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f4: {f4 U.nil ((157004619142 : USize) ^^^ z.toUSize) ((2396275731 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f4: {f4 U.nil ((4294967295 : USize) ^^^ z.toUSize) ((1 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f4: {f4 (U.txt ("a" : String) (1180591620717411303424 + 920 + z.toNat : Nat)) ((4607182418800017408 : USize) ^^^ z.toUSize) ((2968400077 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f4: {f4 U.nil ((49137 : USize) ^^^ z.toUSize) ((3917952429 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f4: {f4 U.nil ((2508061332 : USize) ^^^ z.toUSize) ((43218 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f4: {f4 U.nil ((4755 : USize) ^^^ z.toUSize) ((3188568631 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f4: {f4 (U.txt ("" : String) (722 + z.toNat : Nat)) ((1364223549 : USize) ^^^ z.toUSize) ((874975738 : UInt32) ^^^ z.toUInt32)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
