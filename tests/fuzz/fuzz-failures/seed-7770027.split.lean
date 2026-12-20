-- decls: s7770027f0 s7770027f1 s7770027f2 s7770027f3 s7770027f4 s7770027polyS s7770027polyQ s7770027polyA s7770027polyP s7770027polyC s7770027polyAll s7770027cpfa s7770027cpfb s7770027cpba s7770027cpap s7770027cpas s7770027cpaw s7770027cpao s7770027cpac s7770027cpak s7770027cpsp s7770027cpsa s7770027cpUse hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN hjMk hjSum hjPick hjSkip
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
def hIdM {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdM n f
def hIdK {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdK n f
def hIdJ {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdJ n f
def hIdX {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdX n f
def hSel {α : Type} (b : Bool) (x y : α) : α := if b then x else y
@[noinline] def hCons (a : Array UInt64) (x : UInt64) : Array UInt64 := (a.push x).set! 0 x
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
def U.key : U → UInt64
  | .nil => 0 | .txt _ n => n.toUInt64 | .pt q => q.a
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
@[noinline] def hjMk (x : UInt64) : HNode :=
  if x % 3 == 0 then .back (.seq (.ch x) (.ch 1)) else if x % 3 == 1 then .seq (.ch x) (.back (.ch (x + 1))) else .ch x
def hjSum : HNode → UInt64
  | .ch c => c | .back n => hjSum n * 3 + 1 | .seq a b => hjSum a * 5 + hjSum b
@[noinline] def hjLeaf : HNode := .ch 7
@[noinline] def hjPick (e : @& HNode) (n : Nat) : HNode × Nat :=
  match e with | .back f => (f, n + 1) | .seq _ g => (g, n + 2) | _ => (hjLeaf, n)
@[noinline] def hjSkip (e : @& HNode) (n : Nat) : Nat := (hjPick e n).2 * 2
set_option linter.unusedVariables false
@[noinline] def s7770027polyS (z : UInt64) : UInt64 :=
  let s := hIdM 1 (z + 28)
  s + (hIdM 1 hApp) (hAdd3 z 3) z
@[noinline] def s7770027polyQ (z : UInt64) : UInt64 :=
  let q := hIdK 1 (Q.mk z 1.5 3 true)
  q.a + q.c.toUInt64 + q.b.toUInt64 + (hIdK 1 hApp) (hAdd3 z 28) z
@[noinline] def s7770027polyA (z : UInt64) : UInt64 :=
  let ar := hSel (z % 2 == 0) (hIdJ 1 #[z, z + 1, z * 3]) #[z]
  ar.size.toUInt64 + (hIdJ 1 hApp) (hAdd3 z 3) z
@[noinline] def s7770027polyP (z : UInt64) : UInt64 :=
  let pr := hIdN 1 ((some "k" : Option String), z.toNat % 7)
  (match pr.1 with | some p => p.length | none => 2).toUInt64 + pr.2.toUInt64 + (hIdN 1 hApp) (hAdd3 z 28) z
@[noinline] def s7770027polyC (z : UInt64) : UInt64 := (hIdN 2 hApp) (hAdd3 z 28) z + (hSel (z % 3 == 0) hApp hApp) (hAdd3 z 1) z
@[noinline] def s7770027cpfa (z : UInt64) : FloatArray := (FloatArray.emptyWithCapacity 4).push (Float.sin 2.5 + z.toFloat)
@[noinline] def s7770027cpfb (z : UInt64) : FloatArray := ((FloatArray.emptyWithCapacity 4).push 1.5).push (z.toFloat)
@[noinline] def s7770027cpba (z : UInt64) : ByteArray := (ByteArray.emptyWithCapacity 4).push z.toUInt8
@[noinline] def s7770027cpap (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).push z
@[noinline] def s7770027cpas (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).set! (z.toNat % 3) z
@[noinline] def s7770027cpaw (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).swapIfInBounds 0 (z.toNat % 4)
@[noinline] def s7770027cpao (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).pop
-- user
import FuzzLib
set_option linter.unusedVariables false
@[noinline] def s7770027cpac (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64) ++ #[z]
@[noinline] def s7770027cpak (z : UInt64) : Array UInt64 := hCons (#[1, 2, 3, 4] : Array UInt64) z
@[noinline] def s7770027cpsp (z : UInt64) : String := "abc".push (Char.ofNat (97 + z.toNat % 20))
@[noinline] def s7770027cpsa (z : UInt64) : String := "abc" ++ toString z
@[noinline] def s7770027f0 (a0 : (Option Nat)) (a1 : HNode) (bp : @& HNode) : UInt64 :=
  let bv : UInt64 := (hjSkip bp 3).toUInt64
  let v0 : W := ({ (⟨(-4611686018427387904 : Int), (49889 : UInt64), (1000000007 : Int)⟩ : W) with i := (((((11 : UInt8)).toInt8).abs).toInt) })
  let v1 : Int8 := ((246 : UInt8)).toInt8
  let v2 : UInt8 := ((if (((({} : Std.HashMap UInt64 UInt64).insert (2693292600 : UInt64) (4607182418800017408 : UInt64))).contains bv) then (139 : UInt8) else ((0 : UInt8) >>> (255 : UInt8))) + (236 : UInt8))
  let v3 : (UInt64 × Float) := (((bv, (if ((3.0e-2 : Float32) == (Float32.ofBits 0)) then (((#[] : Array Float))[((bv) % 8).toNat]!) else (if true then (Float.ofNat 162) else (Float.ofBits 2617721259301139610)))) : UInt64 × Float))
  ((let lys := (((((((([(13225173 : UInt64)] : List UInt64)).flatMap fun (lv : UInt64) => ((List.range (lv % 5).toNat).filter (· % 2 == 0)).map (fun (lw : Nat) => lw.toUInt64 + bv)))).mergeSort (fun (lv lw : UInt64) => let m : UInt64 := ((match hvRunM (#[(901000843288 : UInt64), (3545434236 : UInt64)] : Array UInt64) (75390805751132 : UInt64) bv with | .ok (s, a) => s + (a.push 1).size.toUInt64 | .error e => e.length.toUInt64)) + 1; lv % m ≤ lw % m)))).flatMap (fun (lv : UInt64) => ((List.range (lv % 5).toNat).filter (· % 2 == 0)).map (· + (bv).toNat % 9)); (lys.length * 3 + lys.foldl (· + ·) 0).toUInt64))

@[noinline] def s7770027f1 (a0 : UInt32) (a1 : UInt64) (a2 : (Array (UInt64 × Float))) : Int16 :=
  let v0 : Float := (((13597086 : UInt32)).toInt32).toFloat
  let v1 : USize := ((((190049604267413 : USize) <<< (31 : USize)) &&& (if true then (255 : USize) else (13830554455654793216 : USize))) + ((4845873199050653696 : USize) <<< (945206432543 : USize)))
  let v2 : USize := (((v1 + (256 : USize)) + ((3162 : UInt16)).toUSize) >>> (((46745470020674557 : USize) / (18446744073709551615 : USize)) * (v1 * (9223372036854775808 : USize))))
  let v3 : Int := (-4611686018427387903 : Int)
  (((63841 : UInt16)).toInt16 - (((51117 : UInt16)).toInt16 - ((31896 : UInt16)).toInt16))

@[noinline] def s7770027f2 (a0 : (Array Float)) (a1 : (Array Float32)) (a2 : HNode) : UInt64 :=
  let v0 : (Array UInt64) := ((((match (((some (#[] : Array UInt64) : Option (Array UInt64)) <|> (some (#[(390070797 : UInt64), (42067444826324172 : UInt64)] : Array UInt64) : Option (Array UInt64)))) with | some a => a.push (20 : UInt64) | none => #[(20 : UInt64)]))).push (s7770027f0 (((none : Option Nat)).map (fun (p : Nat) => p + 1)) ((HNode.seq a2 a2)) ((hjMk (1224725337 : UInt64)))))
  let v1 : UInt8 := (0 : UInt8)
  let v2 : UInt32 := (if (((([] : List UInt64)).headD (3861743585 : UInt64)) <= (((("a" : String)).utf8ByteSize.toUInt64))) then (((65535 : UInt32) / (1228948679 : UInt32)) ^^^ (if false then (2484952328 : UInt32) else (2012523138 : UInt32))) else (((Float32.ofBits 7)).toBits / (if false then (3302481106 : UInt32) else (4294967295 : UInt32))))
  let v3 : String := ((match hvFirstS (((#[] : Array (String × Nat))).pop) (((if true then (#[] : Array (UInt64 × Float)) else (#[] : Array (UInt64 × Float)))).size) with | .ok s => s | .error e => e ++ "!"))
  (s7770027f0 ((((((some (#[(18831 : UInt64)] : Array UInt64) : Option (Array UInt64))).getD v0)).findIdx? (· == ((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match (some ("??/" : String) : Option String) with | some p => p.length | none => 5) : Nat)) (391636638 : UInt64)))))) ((HNode.back a2)) ((HNode.seq ((hjMk (4294967295 : UInt64))) ((hjMk (7 : UInt64))))))

@[noinline] def s7770027f3 (a0 : Float32) (a1 : (Option Nat)) (a2 : HS) : (Array E) :=
  let v0 : SO := ({ ((((#[(⟨some (toString (3 : Nat)), (509 : Nat)⟩ : SO), (⟨some (toString (510 : Nat)), (7 : Nat)⟩ : SO)] : Array SO)))[(((if true then (4845873199050653696 : UInt64) else (2 : UInt64))) % 8).toNat]!) with k := (if ((3488886528 : UInt32) < (0 : UInt32)) then ((((#[(((605 : Nat), (1180591620717411303424 + 104 : Nat)) : Nat × Nat)] : Array (Nat × Nat))).foldl (fun (s : Nat) (p : Nat × Nat) => (s + p.1 % 1000 + p.2 / 3) % 1000003) 0)) else (((match (none : Option Q) with | some p => p.a.toNat | none => 7) : Nat))) })
  let v1 : UInt32 := (26150883 : UInt32)
  let v2 : Float := (((if false then (if false then (⟨(43530495829900 : UInt64), (Float.ofNat 423), (255 : UInt8), true⟩ : Q) else (⟨(3139983023 : UInt64), (Float.ofNat 644), (0 : UInt8), true⟩ : Q)) else (((#[(⟨(23102847184912100 : UInt64), (Float.ofNat 158), (65 : UInt8), true⟩ : Q), (⟨(686472855 : UInt64), (7.125 : Float), (13 : UInt8), false⟩ : Q)] : Array Q))[(((60711201174059 : UInt64)) % 8).toNat]!))).b)
  (((#[] : Array E)).reverse)

@[noinline] def s7770027f4 (x : UInt64) (r : IO.Ref (List UInt64)) (cell : IO.Ref UInt64) (msg : String)  : IO (List UInt64) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match (some ("😀 x" : String) : Option String) with | some p => p.length | none => 5) : Nat)) (171 : UInt64))) ^^^ (((("a" : String)).utf8ByteSize.toUInt64))))
    if (((s7770027f1 (3472893341 : UInt32) (7 : UInt64) (#[(((6924765 : UInt64), (Float.ofNat 779)) : UInt64 × Float), (((7444893 : UInt64), (0.0 : Float)) : UInt64 × Float), (((93 : UInt64), (1.0e10 : Float)) : UInt64 × Float)] : Array (UInt64 × Float))) == (((0 : UInt16)).toInt16 <<< ((256 : UInt16)).toInt16))) && i % 5 == 2 then throw (IO.userError msg)
    r.modify fun acc => acc
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def s7770027polyAll (z : UInt64) : UInt64 := s7770027polyS z + s7770027polyQ z + s7770027polyA z + s7770027polyP z + s7770027polyC z + s7770027polyS (z + 1) + s7770027polyP (z + 1) + (hIdX 1 z) + (hIdX 1 (Q.mk z 2.5 1 false)).a + (hIdX 1 #[z]).size.toUInt64 + (hIdX 1 hApp) (hAdd3 z 3) z + (hIdX 1 (some "k", z.toNat % 5)).2.toUInt64
@[noinline] def s7770027cpUse (z : UInt64) : String :=
  let r := ""
  let afa := s7770027cpfa z
  let bfa := s7770027cpfa (z + 1)
  let r := r ++ s!"fa {(afa).data.map Float.toBits} {(bfa).data.map Float.toBits}"
  let afb := s7770027cpfb z
  let bfb := s7770027cpfb (z + 1)
  let r := r ++ s!"fb {(afb).data.map Float.toBits} {(bfb).data.map Float.toBits}"
  let aba := s7770027cpba z
  let bba := s7770027cpba (z + 1)
  let r := r ++ s!"ba {(aba).toList} {(bba).toList}"
  let aap := s7770027cpap z
  let bap := s7770027cpap (z + 1)
  let r := r ++ s!"ap {aap} {bap}"
  let aas := s7770027cpas z
  let bas := s7770027cpas (z + 1)
  let r := r ++ s!"as {aas} {bas}"
  let aaw := s7770027cpaw z
  let baw := s7770027cpaw (z + 1)
  let r := r ++ s!"aw {aaw} {baw}"
  let aao := s7770027cpao z
  let bao := s7770027cpao (z + 1)
  let r := r ++ s!"ao {aao} {bao}"
  let aac := s7770027cpac z
  let bac := s7770027cpac (z + 1)
  let r := r ++ s!"ac {aac} {bac}"
  let aak := s7770027cpak z
  let bak := s7770027cpak (z + 1)
  let r := r ++ s!"ak {aak} {bak}"
  let asp := s7770027cpsp z
  let bsp := s7770027cpsp (z + 1)
  let r := r ++ s!"sp {asp} {bsp}"
  let asa := s7770027cpsa z
  let bsa := s7770027cpsa (z + 1)
  let r := r ++ s!"sa {asa} {bsa}"
  r
def run7770027 (z : UInt64) : IO Unit := do
  IO.println s!"s7770027poly: {s7770027polyAll z} {s7770027polyAll (z + 2)}"
  IO.println s!"s7770027cpUse: {s7770027cpUse z} {s7770027cpUse (z + 1)}"
  IO.println s!"s7770027f0: {s7770027f0 (some (284 + z.toNat : Nat) : Option Nat) (hjMk ((109522407850564 : UInt64) ^^^ z)) (hjMk ((241589114937569 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f0: {s7770027f0 (some (550 + z.toNat : Nat) : Option Nat) (hjMk ((23989 : UInt64) ^^^ z)) (hjMk ((9221120237041090560 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f0: {s7770027f0 (some (1180591620717411303424 + 641 + z.toNat : Nat) : Option Nat) (hjMk ((264798339841760 : UInt64) ^^^ z)) (hjMk ((7 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f0: {s7770027f0 (none : Option Nat) (hjMk ((8203013 : UInt64) ^^^ z)) (hjMk ((3121224999 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f0: {s7770027f0 (none : Option Nat) (hjMk ((17380600035308423883 : UInt64) ^^^ z)) (hjMk ((47184114573952897 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f0: {s7770027f0 (none : Option Nat) (hjMk ((13203569 : UInt64) ^^^ z)) (hjMk ((230008238829 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f0: {s7770027f0 (some (1180591620717411303424 + 352 + z.toNat : Nat) : Option Nat) (hjMk ((88 : UInt64) ^^^ z)) (hjMk ((48324115042391710 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f0: {s7770027f0 (some (136 + z.toNat : Nat) : Option Nat) (hjMk ((1 : UInt64) ^^^ z)) (hjMk ((56951332366743407 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f1: {s7770027f1 ((894395243 : UInt32) ^^^ z.toUInt32) ((22498 : UInt64) ^^^ z) (#[((((25976098239828382 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 472)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"s7770027f1: {s7770027f1 ((290439 : UInt32) ^^^ z.toUInt32) ((7340429 : UInt64) ^^^ z) (#[] : Array (UInt64 × Float))}"
  IO.println s!"s7770027f1: {s7770027f1 ((26820 : UInt32) ^^^ z.toUInt32) ((515387994 : UInt64) ^^^ z) (#[((((42 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 137)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"s7770027f1: {s7770027f1 ((4294967295 : UInt32) ^^^ z.toUInt32) ((1018768281342 : UInt64) ^^^ z) (#[((((67548449742104576 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((2223465616754102110 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 111)).toBits ^^^ z))) : UInt64 × Float), ((((18096906387996969 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 859)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"s7770027f1: {s7770027f1 ((1626446950 : UInt32) ^^^ z.toUInt32) ((915589847547 : UInt64) ^^^ z) (#[((((98 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 915)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"s7770027f1: {s7770027f1 ((2 : UInt32) ^^^ z.toUInt32) ((176643996 : UInt64) ^^^ z) (#[((((0 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 342)).toBits ^^^ z))) : UInt64 × Float), ((((18446744073709551615 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z))) : UInt64 × Float), ((((8296429726419778770 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 741)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"s7770027f1: {s7770027f1 ((3291076474 : UInt32) ^^^ z.toUInt32) ((64997 : UInt64) ^^^ z) (#[((((8228891 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 128)).toBits ^^^ z))) : UInt64 × Float), ((((18446744073709551615 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float))}"
  IO.println s!"s7770027f1: {s7770027f1 ((2968854192 : UInt32) ^^^ z.toUInt32) ((6168959749439553371 : UInt64) ^^^ z) (#[] : Array (UInt64 × Float))}"
  IO.println s!"s7770027f2: {s7770027f2 (#[] : Array Float) (#[(Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (hjMk ((65670028748949016 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f2: {s7770027f2 (#[(Float.ofBits (((2.5 : Float)).toBits ^^^ z))] : Array Float) (#[(Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 788)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 87)).toBits ^^^ z.toUInt32))] : Array Float32) (hjMk ((2 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f2: {s7770027f2 (#[(Float.ofBits (((Float.ofBits 84)).toBits ^^^ z)), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))] : Array Float) (#[(Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 999)).toBits ^^^ z.toUInt32))] : Array Float32) (hjMk ((51866889774845631 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f2: {s7770027f2 (#[(Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 626)).toBits ^^^ z)), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))] : Array Float) (#[(Float32.ofBits (((Float32.ofBits 47907256)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (hjMk ((11859590 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f2: {s7770027f2 (#[(Float.ofBits (((Float.ofBits 4607182418800017408)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 80)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 398)).toBits ^^^ z))] : Array Float) (#[] : Array Float32) (hjMk ((0 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f2: {s7770027f2 (#[] : Array Float) (#[] : Array Float32) (hjMk ((2833351 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f2: {s7770027f2 (#[(Float.ofBits (((7.125 : Float)).toBits ^^^ z))] : Array Float) (#[(Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (hjMk ((13350492 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f2: {s7770027f2 (#[] : Array Float) (#[(Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 702930333)).toBits ^^^ z.toUInt32))] : Array Float32) (hjMk ((27719066558589210 : UInt64) ^^^ z))}"
  IO.println s!"s7770027f3: {((s7770027f3 (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)) (some (94 + z.toNat : Nat) : Option Nat) (⟨(none : Option UInt64), (Except.ok ((132133751972 : UInt64) ^^^ z) : Except String UInt64), ((2893156683 : UInt64) ^^^ z)⟩ : HS)).toList.map E.show)}"
  IO.println s!"s7770027f3: {((s7770027f3 (Float32.ofBits (((Float32.ofBits 256)).toBits ^^^ z.toUInt32)) (none : Option Nat) (⟨(some ((68 : UInt64) ^^^ z) : Option UInt64), (Except.ok ((40088495358251718 : UInt64) ^^^ z) : Except String UInt64), ((1 : UInt64) ^^^ z)⟩ : HS)).toList.map E.show)}"
  IO.println s!"s7770027f3: {((s7770027f3 (Float32.ofBits (((Float32.ofBits 110)).toBits ^^^ z.toUInt32)) (none : Option Nat) (⟨(some ((9223372036854775808 : UInt64) ^^^ z) : Option UInt64), (Except.ok ((9223372036854775808 : UInt64) ^^^ z) : Except String UInt64), ((63796899840630942 : UInt64) ^^^ z)⟩ : HS)).toList.map E.show)}"
  IO.println s!"s7770027f3: {((s7770027f3 (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32)) (some (1180591620717411303424 + 402 + z.toNat : Nat) : Option Nat) (⟨(none : Option UInt64), (Except.error ("??/" : String) : Except String UInt64), ((50530 : UInt64) ^^^ z)⟩ : HS)).toList.map E.show)}"
  IO.println s!"s7770027f3: {((s7770027f3 (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)) (none : Option Nat) (⟨(some ((18442240474082181120 : UInt64) ^^^ z) : Option UInt64), (Except.ok ((4246202776 : UInt64) ^^^ z) : Except String UInt64), ((18442240474082181120 : UInt64) ^^^ z)⟩ : HS)).toList.map E.show)}"
  IO.println s!"s7770027f3: {((s7770027f3 (Float32.ofBits (((Float32.ofNat 680)).toBits ^^^ z.toUInt32)) (some (593 + z.toNat : Nat) : Option Nat) (⟨(none : Option UInt64), (Except.error ("a" : String) : Except String UInt64), ((45913152823550 : UInt64) ^^^ z)⟩ : HS)).toList.map E.show)}"
  IO.println s!"s7770027f3: {((s7770027f3 (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)) (some (28 + z.toNat : Nat) : Option Nat) (⟨(none : Option UInt64), (Except.ok ((1 : UInt64) ^^^ z) : Except String UInt64), ((26222165924161824 : UInt64) ^^^ z)⟩ : HS)).toList.map E.show)}"
  IO.println s!"s7770027f3: {((s7770027f3 (Float32.ofBits (((Float32.ofBits 4294967295)).toBits ^^^ z.toUInt32)) (some (998 + z.toNat : Nat) : Option Nat) (⟨(none : Option UInt64), (Except.error ("😀 x" : String) : Except String UInt64), ((18442240474082181120 : UInt64) ^^^ z)⟩ : HS)).toList.map E.show)}"
  let r ← IO.mkRef ([] : List UInt64)
  let c ← IO.mkRef ((256 : UInt64) ^^^ z)
  try IO.println s!"s7770027f4: {← s7770027f4 ((20831295673727320 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s7770027f4: caught {e}"
  IO.println s!"s7770027f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([] : List UInt64)
  let c ← IO.mkRef ((65535 : UInt64) ^^^ z)
  try IO.println s!"s7770027f4: {← s7770027f4 ((2 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s7770027f4: caught {e}"
  IO.println s!"s7770027f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((4294967295 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"s7770027f4: {← s7770027f4 ((2 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s7770027f4: caught {e}"
  IO.println s!"s7770027f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((4845873199050653696 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((9221120237041090560 : UInt64) ^^^ z)
  try IO.println s!"s7770027f4: {← s7770027f4 ((30571 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s7770027f4: caught {e}"
  IO.println s!"s7770027f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((125077235775815 : UInt64) ^^^ z), ((12396633852484461680 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"s7770027f4: {← s7770027f4 ((13830554455654793216 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s7770027f4: caught {e}"
  IO.println s!"s7770027f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((3565446096 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((1000417218029 : UInt64) ^^^ z)
  try IO.println s!"s7770027f4: {← s7770027f4 ((0 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s7770027f4: caught {e}"
  IO.println s!"s7770027f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((22125358719404185 : UInt64) ^^^ z), ((88519388642605 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((51853787819936 : UInt64) ^^^ z)
  try IO.println s!"s7770027f4: {← s7770027f4 ((175225967088 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s7770027f4: caught {e}"
  IO.println s!"s7770027f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([] : List UInt64)
  let c ← IO.mkRef ((205 : UInt64) ^^^ z)
  try IO.println s!"s7770027f4: {← s7770027f4 ((17192365778582665 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s7770027f4: caught {e}"
  IO.println s!"s7770027f4: ref {← r.get} cell {← c.get}"

def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run7770027 z
  let a ← liveBlocks
  run7770027 z
  let b ← liveBlocks
  IO.println s!"s7770027 leak {(b : Int) - a}"
