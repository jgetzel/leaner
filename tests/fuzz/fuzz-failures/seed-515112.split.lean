-- decls: s515112f0 s515112f1 s515112f2 s515112f3 s515112f4 s515112polyS s515112polyQ s515112polyA s515112polyP s515112polyC s515112polyAll s515112cpfa s515112cpfb s515112cpba s515112cpap s515112cpas s515112cpaw s515112cpao s515112cpac s515112cpak s515112cpsp s515112cpsa s515112cpUse hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN hjMk hjSum hjPick hjSkip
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
@[noinline] def s515112polyS (z : UInt64) : UInt64 :=
  let s := hIdM 1 (z + 32)
  s + (hIdM 1 hApp) (hAdd3 z 5) z
@[noinline] def s515112polyQ (z : UInt64) : UInt64 :=
  let q := hIdK 1 (Q.mk z 1.5 3 true)
  q.a + q.c.toUInt64 + q.b.toUInt64 + (hIdK 1 hApp) (hAdd3 z 32) z
@[noinline] def s515112polyA (z : UInt64) : UInt64 :=
  let ar := hSel (z % 2 == 0) (hIdJ 1 #[z, z + 1, z * 3]) #[z]
  ar.size.toUInt64 + (hIdJ 1 hApp) (hAdd3 z 5) z
@[noinline] def s515112polyP (z : UInt64) : UInt64 :=
  let pr := hIdN 1 ((some "k" : Option String), z.toNat % 7)
  (match pr.1 with | some p => p.length | none => 2).toUInt64 + pr.2.toUInt64 + (hIdN 1 hApp) (hAdd3 z 32) z
@[noinline] def s515112polyC (z : UInt64) : UInt64 := (hIdN 2 hApp) (hAdd3 z 32) z + (hSel (z % 3 == 0) hApp hApp) (hAdd3 z 1) z
@[noinline] def s515112cpfa (z : UInt64) : FloatArray := (FloatArray.emptyWithCapacity 4).push (Float.sin 2.5 + z.toFloat)
@[noinline] def s515112cpfb (z : UInt64) : FloatArray := ((FloatArray.emptyWithCapacity 4).push 1.5).push (z.toFloat)
@[noinline] def s515112cpba (z : UInt64) : ByteArray := (ByteArray.emptyWithCapacity 4).push z.toUInt8
@[noinline] def s515112cpap (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).push z
@[noinline] def s515112cpas (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).set! (z.toNat % 3) z
@[noinline] def s515112cpaw (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).swapIfInBounds 0 (z.toNat % 4)
@[noinline] def s515112cpao (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).pop
-- user
import FuzzLib
set_option linter.unusedVariables false
@[noinline] def s515112cpac (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64) ++ #[z]
@[noinline] def s515112cpak (z : UInt64) : Array UInt64 := hCons (#[1, 2, 3, 4] : Array UInt64) z
@[noinline] def s515112cpsp (z : UInt64) : String := "abc".push (Char.ofNat (97 + z.toNat % 20))
@[noinline] def s515112cpsa (z : UInt64) : String := "abc" ++ toString z
@[noinline] def s515112f0 (a0 : Float) (a1 : HNode) : (Except String (Option UInt64)) :=
  let v0 : UInt8 := ((if (!true) then ((Float32.ofNat 289)).toInt8 else (a0).toInt8)).toUInt8
  let v1 : UInt32 := (if ((if true then ((66 : UInt8)).toInt8 else ((0 : UInt8)).toInt8) < ((174 : UInt8)).toInt8) then ((if false then (2704389219 : UInt32) else (385221416 : UInt32)) >>> (1284642657 : UInt32)) else (1807252752 : UInt32))
  (if (if ((2.5 : Float32) <= (Float32.ofBits 0)) then (if false then false else false) else (if true then false else false)) then ((match (if true then (Except.ok (18442240474082181120 : UInt64) : Except String UInt64) else (Except.error ("a" : String) : Except String UInt64)) with | .ok v => .ok (if v % 2 == 0 then some v else none) | .error s => .error s : Except String (Option UInt64))) else (if (!true) then (Except.ok (some (2109 : UInt64) : Option UInt64) : Except String (Option UInt64)) else ((let sh := (Except.ok (none : Option UInt64) : Except String (Option UInt64)); match sh with | .ok none => (Except.error ("héllo" : String) : Except String (Option UInt64)) | _ => sh))))

partial def s515112l1 (i : UInt64) (n : UInt64) (acc : (Array SO)) (a0 : UInt16) : (Array SO) :=
  let v0 : (Option Q) := (some (⟨(9855695 : UInt64), (7.125 : Float), (225 : UInt8), false⟩ : Q) : Option Q)
  let v1 : USize := (235 : USize)
  if i < n then s515112l1 (i + 1) n ((#[((((let sox := (⟨none, (213 : Nat)⟩ : SO); ((acc).push sox).push sox)))[(((if false then i else i)) % 8).toNat]!), (if ((Float32.ofBits 0) <= (7.125 : Float32)) then (⟨some (toString (461 : Nat)), (862 : Nat)⟩ : SO) else ({ (⟨some (toString (963 : Nat)), (144 : Nat)⟩ : SO) with o := some (("héllo" : String) ++ "o") }))] : Array SO)) a0 else acc

@[noinline] def s515112f1 (x : UInt64) (acc0 : (Array SO)) (a0 : UInt16) : (Array SO) := s515112l1 0 (x % 12) acc0 a0

@[noinline] def s515112f2 (a0 : (Array (UInt64 × Float))) (a1 : FloatArray) (a2 : Shape) (a3 : HNode) : UInt64 :=
  let v0 : (Array UInt64) := (((#[(7 : UInt64), (15619738 : UInt64), (1 : UInt64)] : Array UInt64)).set! (((let r := ((((#[(((#[(⟨(762806548 : UInt64), (Float.ofBits 4294967295), (0 : UInt8), false⟩ : Q)] : Array Q))[(((18442240474082181120 : UInt64)) % 8).toNat]!), ((⟨(20856 : UInt64), (1.0e10 : Float), (181 : UInt8), false⟩ : Q)), (((#[(⟨(762806548 : UInt64), (Float.ofBits 4294967295), (0 : UInt8), false⟩ : Q)] : Array Q))[(((18442240474082181120 : UInt64)) % 8).toNat]!)] : Array Q).extract 0 ((let r := ((((#[(9221120237041090560 : UInt64), (0 : UInt64), (9221120237041090560 : UInt64)] : Array UInt64).extract 0 ((96166578698 : UInt64) % 4).toNat)).mapM (fun (e : UInt64) => (do modify (· + 1); if (let x := e; x) % 5 == (210 : UInt64) % 5 then throw "e" else pure (let x := (let x := e; x) + 1; Float.ofBits x) : StateT UInt64 (Except String) Float))).run (210 : UInt64); let r := r.map (fun (p : Array Float × UInt64) => p.1); ((match r with | .ok ys => ys.foldl (fun (s : UInt64) (y : Float) => s * 3 + (let x := y; x.toBits)) 0 | .error m => m.length.toUInt64) : UInt64)) % 4).toNat)).mapM (fun (e : Q) => (do modify (· + 1); if (let x := e; x.a) % 5 == ((((([] : List UInt64)).map (· + (315753781965 : UInt64))).filter (fun (lv : UInt64) => lv % 3 != 1)).foldl (· ^^^ ·) (5 : UInt64)) % 5 then throw "e" else pure (let x := (let x := e; x.a) + 1; x) : StateT UInt64 (Except String) UInt64))).run ((((([] : List UInt64)).map (· + (315753781965 : UInt64))).filter (fun (lv : UInt64) => lv % 3 != 1)).foldl (· ^^^ ·) (5 : UInt64)); let r := r.map (fun (p : Array UInt64 × UInt64) => p.1); ((match r with | .ok ys => ys.foldl (fun (s : UInt64) (y : UInt64) => s * 3 + (let x := y; x)) 0 | .error m => m.length.toUInt64) : UInt64))) % 8).toNat ((hApp (fun (lv : UInt64) => lv * ((hRunAll [hMkFn (1494 : UInt64) ("a" : String), hMkFn2 (3990741 : UInt64) ("a" : String), hFnTab[((3990741 : UInt64)).toNat % 2]!] (1494 : UInt64))) + (39635 : UInt64)) (523846 : UInt64))))
  let v1 : (String × Nat) := (if (if ((0 : UInt32) != (0 : UInt32)) then (if false then false else false) else ((21601 : USize) == (15724581 : USize))) then ((((if true then ("k\n\"" : String) else ("héllo" : String)), (((#[] : Array (Nat × Nat))).size)) : String × Nat)) else (((((#[((("??/" : String), (1180591620717411303424 + 43 : Nat)) : String × Nat), ((("😀 x" : String), (714 : Nat)) : String × Nat), ((("k\n\"" : String), (1180591620717411303424 + 585 : Nat)) : String × Nat)] : Array (String × Nat))).push ((("" : String), (1 : Nat)) : String × Nat))).back!))
  let v2 : U := (if (((7057 : UInt32)).toUInt16 != (((⟨(1.0e10 : Float32), ((2 : UInt32)).toInt32, ((1 : UInt8)).toInt8, (65535 : UInt16)⟩ : V)).w)) then ((hlU ((hvULoop (U.txt ("héllo" : String) (942 : Nat)) (2736152 : UInt64))))) else ((hvClass (let r := ((((#[("a" : String), ("😀 x" : String), ("a" : String)] : Array String).extract 0 ((10930137 : UInt64) % 4).toNat)).mapM (fun (e : String) => (do modify (· + 1); if (let x := e; x.length.toUInt64) % 5 == (3290259279 : UInt64) % 5 then throw "e" else pure (let x := (let x := e; x.length.toUInt64) + 1; ⟨x, 1.5, x.toUInt8, x % 2 == 0⟩) : StateT UInt64 (Except String) Q))).run (3290259279 : UInt64); let r := r.map (fun (p : Array Q × UInt64) => p.1); ((match r with | .ok ys => ys.foldl (fun (s : UInt64) (y : Q) => s * 3 + (let x := y; x.a)) 0 | .error m => m.length.toUInt64) : UInt64)) ((match hvFirstS (#[((("" : String), (1180591620717411303424 + 268 : Nat)) : String × Nat), ((("a" : String), (49 : Nat)) : String × Nat)] : Array (String × Nat)) (24 : Nat) with | .ok s => s | .error e => e ++ "!")) ({ (⟨(783310023401 : UInt64), (Float.ofBits 18446744073709551615), (115 : UInt8), (1180591620717411303424 + 774 : Nat)⟩ : Pt) with n := (1180591620717411303424 + 28 : Nat) }))))
  ((hRun (hMkFn2 (if (((3560181667 : UInt32)).toInt32 == ((255 : UInt32)).toInt32) then (if false then (568476925239 : UInt64) else (256 : UInt64)) else (((match (some (13254743554154475152 : UInt64) : Option UInt64) with | some v => v * (3 : UInt64) + (59 : UInt64) | none => (59 : UInt64)) : UInt64))) ("q\"\\\n??/")) ((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match ((hvBest v0 (2 : UInt64) (none : Option Nat))) with | some p => p | none => 5) : Nat)) (3769492182 : UInt64)))))

@[noinline] def s515112f3 (a0 : Bool) (a1 : E) : W :=
  let v0 : Int32 := ((195 : UInt32)).toInt32
  let v1 : Shape := (if ((((1001984135087309425 : UInt64)).toInt64 &&& ((4845873199050653696 : UInt64)).toInt64) < (((221 : UInt8)).toInt8).toInt64) then (Shape.empty) else ((Shape.circle (Float.floor (Float.ofNat 646)))))
  (if (if a0 then (((some ("??/" : String) : Option String)).isSome) else ((1115674981 : UInt64) == (65535 : UInt64))) then ({ ((⟨((7 : Int) + Int.ofNat ((0 : UInt8)).toNat), (33289702346638892 : UInt64), ((-0 : Int) + Int.ofNat ((232 : UInt8)).toNat)⟩ : W)) with i := (max (-18446744073709551616 : Int) (7 : Int)) }) else ({ (if a0 then (⟨(18446744073709551616 : Int), (63752942223710302 : UInt64), (9223372036854775808 : Int)⟩ : W) else (⟨((1 : Int) + Int.ofNat ((255 : UInt8)).toNat), (4294967295 : UInt64), (-2147483647 : Int)⟩ : W)) with i := ((hAppI (· + (0 : Int)) (3000000000 : Int))) }))

@[noinline] def s515112f4 (a0 : Bool) (a1 : Bool) (a2 : USize) : (Option String) :=
  let v0 : UInt8 := (131 : UInt8)
  ((some ("héllo" : String) : Option String))

@[noinline] def s515112polyAll (z : UInt64) : UInt64 := s515112polyS z + s515112polyQ z + s515112polyA z + s515112polyP z + s515112polyC z + s515112polyS (z + 1) + s515112polyP (z + 1) + (hIdX 1 z) + (hIdX 1 (Q.mk z 2.5 1 false)).a + (hIdX 1 #[z]).size.toUInt64 + (hIdX 1 hApp) (hAdd3 z 3) z + (hIdX 1 (some "k", z.toNat % 5)).2.toUInt64
@[noinline] def s515112cpUse (z : UInt64) : String :=
  let r := ""
  let afa := s515112cpfa z
  let bfa := s515112cpfa (z + 1)
  let r := r ++ s!"fa {(afa).data.map Float.toBits} {(bfa).data.map Float.toBits}"
  let afb := s515112cpfb z
  let bfb := s515112cpfb (z + 1)
  let r := r ++ s!"fb {(afb).data.map Float.toBits} {(bfb).data.map Float.toBits}"
  let aba := s515112cpba z
  let bba := s515112cpba (z + 1)
  let r := r ++ s!"ba {(aba).toList} {(bba).toList}"
  let aap := s515112cpap z
  let bap := s515112cpap (z + 1)
  let r := r ++ s!"ap {aap} {bap}"
  let aas := s515112cpas z
  let bas := s515112cpas (z + 1)
  let r := r ++ s!"as {aas} {bas}"
  let aaw := s515112cpaw z
  let baw := s515112cpaw (z + 1)
  let r := r ++ s!"aw {aaw} {baw}"
  let aao := s515112cpao z
  let bao := s515112cpao (z + 1)
  let r := r ++ s!"ao {aao} {bao}"
  let aac := s515112cpac z
  let bac := s515112cpac (z + 1)
  let r := r ++ s!"ac {aac} {bac}"
  let aak := s515112cpak z
  let bak := s515112cpak (z + 1)
  let r := r ++ s!"ak {aak} {bak}"
  let asp := s515112cpsp z
  let bsp := s515112cpsp (z + 1)
  let r := r ++ s!"sp {asp} {bsp}"
  let asa := s515112cpsa z
  let bsa := s515112cpsa (z + 1)
  let r := r ++ s!"sa {asa} {bsa}"
  r
def run515112 (z : UInt64) : IO Unit := do
  IO.println s!"s515112poly: {s515112polyAll z} {s515112polyAll (z + 2)}"
  IO.println s!"s515112cpUse: {s515112cpUse z} {s515112cpUse (z + 1)}"
  IO.println s!"s515112f0: {s515112f0 (Float.ofBits (((Float.ofNat 60)).toBits ^^^ z)) (hjMk ((2845 : UInt64) ^^^ z))}"
  IO.println s!"s515112f0: {s515112f0 (Float.ofBits (((Float.ofNat 349)).toBits ^^^ z)) (hjMk ((7 : UInt64) ^^^ z))}"
  IO.println s!"s515112f0: {s515112f0 (Float.ofBits (((Float.ofBits 229467579368829)).toBits ^^^ z)) (hjMk ((256 : UInt64) ^^^ z))}"
  IO.println s!"s515112f0: {s515112f0 (Float.ofBits (((Float.ofNat 947)).toBits ^^^ z)) (hjMk ((10959545782894249747 : UInt64) ^^^ z))}"
  IO.println s!"s515112f0: {s515112f0 (Float.ofBits (((Float.ofNat 237)).toBits ^^^ z)) (hjMk ((12489704959108750254 : UInt64) ^^^ z))}"
  IO.println s!"s515112f0: {s515112f0 (Float.ofBits (((Float.ofNat 118)).toBits ^^^ z)) (hjMk ((9221120237041090560 : UInt64) ^^^ z))}"
  IO.println s!"s515112f0: {s515112f0 (Float.ofBits (((Float.ofNat 931)).toBits ^^^ z)) (hjMk ((13830554455654793216 : UInt64) ^^^ z))}"
  IO.println s!"s515112f0: {s515112f0 (Float.ofBits (((Float.ofNat 8)).toBits ^^^ z)) (hjMk ((3 : UInt64) ^^^ z))}"
  IO.println s!"s515112f1: {((s515112f1 ((18446744073709551615 : UInt64) ^^^ z) (#[(⟨none, (685 + z.toNat : Nat)⟩ : SO), (⟨some (toString (807 + z.toNat : Nat)), (1180591620717411303424 + 795 + z.toNat : Nat)⟩ : SO)] : Array SO) ((7 : UInt16) ^^^ z.toUInt16)).toList.map SO.show)}"
  IO.println s!"s515112f1: {((s515112f1 ((34508274615758967 : UInt64) ^^^ z) (#[(⟨some (toString (559 + z.toNat : Nat)), (484 + z.toNat : Nat)⟩ : SO), (⟨some (toString (1180591620717411303424 + 170 + z.toNat : Nat)), (1180591620717411303424 + 948 + z.toNat : Nat)⟩ : SO)] : Array SO) ((44058 : UInt16) ^^^ z.toUInt16)).toList.map SO.show)}"
  IO.println s!"s515112f1: {((s515112f1 ((52616 : UInt64) ^^^ z) (#[] : Array SO) ((0 : UInt16) ^^^ z.toUInt16)).toList.map SO.show)}"
  IO.println s!"s515112f1: {((s515112f1 ((14957 : UInt64) ^^^ z) (#[] : Array SO) ((4408 : UInt16) ^^^ z.toUInt16)).toList.map SO.show)}"
  IO.println s!"s515112f1: {((s515112f1 ((39100 : UInt64) ^^^ z) (#[(⟨some (toString (714 + z.toNat : Nat)), (651 + z.toNat : Nat)⟩ : SO), (⟨some (toString (1180591620717411303424 + 215 + z.toNat : Nat)), (448 + z.toNat : Nat)⟩ : SO)] : Array SO) ((21792 : UInt16) ^^^ z.toUInt16)).toList.map SO.show)}"
  IO.println s!"s515112f1: {((s515112f1 ((42558 : UInt64) ^^^ z) (#[(⟨some (toString (587 + z.toNat : Nat)), (1180591620717411303424 + 548 + z.toNat : Nat)⟩ : SO), (⟨some (toString (335 + z.toNat : Nat)), (126 + z.toNat : Nat)⟩ : SO), (⟨none, (279 + z.toNat : Nat)⟩ : SO)] : Array SO) ((13770 : UInt16) ^^^ z.toUInt16)).toList.map SO.show)}"
  IO.println s!"s515112f1: {((s515112f1 ((7 : UInt64) ^^^ z) (#[(⟨some (toString (1180591620717411303424 + 897 + z.toNat : Nat)), (911 + z.toNat : Nat)⟩ : SO), (⟨none, (1180591620717411303424 + 136 + z.toNat : Nat)⟩ : SO)] : Array SO) ((0 : UInt16) ^^^ z.toUInt16)).toList.map SO.show)}"
  IO.println s!"s515112f1: {((s515112f1 ((6647374 : UInt64) ^^^ z) (#[(⟨some (toString (302 + z.toNat : Nat)), (210 + z.toNat : Nat)⟩ : SO)] : Array SO) ((638 : UInt16) ^^^ z.toUInt16)).toList.map SO.show)}"
  IO.println s!"s515112f2: {s515112f2 (#[] : Array (UInt64 × Float)) (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 400)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 3112365)).toBits ^^^ z))) (Shape.circle (Float.ofBits (((Float.ofBits 9223372036854775808)).toBits ^^^ z))) (hjMk ((9223372036854775808 : UInt64) ^^^ z))}"
  IO.println s!"s515112f2: {s515112f2 (#[((((346921896 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 575)).toBits ^^^ z))) : UInt64 × Float), ((((2 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((7.125 : Float)).toBits ^^^ z))).push (Float.ofBits (((0.0 : Float)).toBits ^^^ z))) (Shape.rect ((62399 : UInt32) ^^^ z.toUInt32) ((13736440 : UInt32) ^^^ z.toUInt32) (1180591620717411303424 + 749 + z.toNat : Nat)) (hjMk ((41616 : UInt64) ^^^ z))}"
  IO.println s!"s515112f2: {s515112f2 (#[((((176754654840249 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 926)).toBits ^^^ z))) : UInt64 × Float), ((((0 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 15760216170941747)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))).push (Float.ofBits (((0.0 : Float)).toBits ^^^ z))) (Shape.circle (Float.ofBits (((Float.ofNat 849)).toBits ^^^ z))) (hjMk ((9223372036854775808 : UInt64) ^^^ z))}"
  IO.println s!"s515112f2: {s515112f2 (#[((((63880 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 14430626027663771206)).toBits ^^^ z))) : UInt64 × Float), ((((18443732608690054716 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 747)).toBits ^^^ z))).push (Float.ofBits (((2.5 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 846)).toBits ^^^ z))) Shape.empty (hjMk ((41649732787912507 : UInt64) ^^^ z))}"
  IO.println s!"s515112f2: {s515112f2 (#[((((2382617136 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 2637263441)).toBits ^^^ z))) : UInt64 × Float), ((((52293449688530502 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 919)).toBits ^^^ z))) : UInt64 × Float), ((((986628727001 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 11257682)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 301)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 861)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 366)).toBits ^^^ z))) Shape.empty (hjMk ((14629852538454584028 : UInt64) ^^^ z))}"
  IO.println s!"s515112f2: {s515112f2 (#[] : Array (UInt64 × Float)) (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 835)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 457)).toBits ^^^ z))) Shape.empty (hjMk ((9223372036854775808 : UInt64) ^^^ z))}"
  IO.println s!"s515112f2: {s515112f2 (#[((((0 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) (FloatArray.emptyWithCapacity 4) (Shape.rect ((4294967295 : UInt32) ^^^ z.toUInt32) ((994739972 : UInt32) ^^^ z.toUInt32) (454 + z.toNat : Nat)) (hjMk ((1063905076768 : UInt64) ^^^ z))}"
  IO.println s!"s515112f2: {s515112f2 (#[((((1075361747820 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 523)).toBits ^^^ z))) : UInt64 × Float), ((((47756 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) (FloatArray.emptyWithCapacity 4) Shape.empty (hjMk ((3358078970 : UInt64) ^^^ z))}"
  IO.println s!"s515112f3: {(s515112f3 (false != (z == 7)) (⟨(406 + z.toNat : Nat), ("??/" : String), (197 + z.toNat : Nat)⟩ : E)).show}"
  IO.println s!"s515112f3: {(s515112f3 (true != (z == 7)) (⟨(1180591620717411303424 + 961 + z.toNat : Nat), ("😀 x" : String), (135 + z.toNat : Nat)⟩ : E)).show}"
  IO.println s!"s515112f3: {(s515112f3 (false != (z == 7)) (⟨(1180591620717411303424 + 185 + z.toNat : Nat), ("k\n\"" : String), (228 + z.toNat : Nat)⟩ : E)).show}"
  IO.println s!"s515112f3: {(s515112f3 (true != (z == 7)) (⟨(1180591620717411303424 + 459 + z.toNat : Nat), ("" : String), (762 + z.toNat : Nat)⟩ : E)).show}"
  IO.println s!"s515112f3: {(s515112f3 (true != (z == 7)) (⟨(756 + z.toNat : Nat), ("" : String), (442 + z.toNat : Nat)⟩ : E)).show}"
  IO.println s!"s515112f3: {(s515112f3 (true != (z == 7)) (⟨(846 + z.toNat : Nat), ("??/" : String), (826 + z.toNat : Nat)⟩ : E)).show}"
  IO.println s!"s515112f3: {(s515112f3 (true != (z == 7)) (⟨(203 + z.toNat : Nat), ("héllo" : String), (205 + z.toNat : Nat)⟩ : E)).show}"
  IO.println s!"s515112f3: {(s515112f3 (true != (z == 7)) (⟨(573 + z.toNat : Nat), ("??/" : String), (741 + z.toNat : Nat)⟩ : E)).show}"
  IO.println s!"s515112f4: {s515112f4 (true != (z == 7)) (true != (z == 7)) ((65535 : USize) ^^^ z.toUSize)}"
  IO.println s!"s515112f4: {s515112f4 (false != (z == 7)) (true != (z == 7)) ((256 : USize) ^^^ z.toUSize)}"
  IO.println s!"s515112f4: {s515112f4 (false != (z == 7)) (false != (z == 7)) ((4294967295 : USize) ^^^ z.toUSize)}"
  IO.println s!"s515112f4: {s515112f4 (false != (z == 7)) (false != (z == 7)) ((0 : USize) ^^^ z.toUSize)}"
  IO.println s!"s515112f4: {s515112f4 (false != (z == 7)) (false != (z == 7)) ((143 : USize) ^^^ z.toUSize)}"
  IO.println s!"s515112f4: {s515112f4 (false != (z == 7)) (true != (z == 7)) ((14275679 : USize) ^^^ z.toUSize)}"
  IO.println s!"s515112f4: {s515112f4 (false != (z == 7)) (false != (z == 7)) ((9223372036854775808 : USize) ^^^ z.toUSize)}"
  IO.println s!"s515112f4: {s515112f4 (true != (z == 7)) (false != (z == 7)) ((7 : USize) ^^^ z.toUSize)}"

def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run515112 z
  let a ← liveBlocks
  run515112 z
  let b ← liveBlocks
  IO.println s!"s515112 leak {(b : Int) - a}"
