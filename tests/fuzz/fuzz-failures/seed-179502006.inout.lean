-- decls: f0 f1 f2 f3 f4 polyS polyQ polyA polyP polyC polyAll cpfa cpfb cpba cpap cpas cpaw cpao cpac cpak cpsp cpsa cpUse e0 g0 hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN hjMk hjSum hjPick hjSkip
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
@[noinline] def polyS (z : UInt64) : UInt64 :=
  let s := hIdM 1 (z + 47)
  s + (hIdM 1 hApp) (hAdd3 z 1) z
@[noinline] def polyQ (z : UInt64) : UInt64 :=
  let q := hIdK 1 (Q.mk z 1.5 3 true)
  q.a + q.c.toUInt64 + q.b.toUInt64 + (hIdK 1 hApp) (hAdd3 z 47) z
@[noinline] def polyA (z : UInt64) : UInt64 :=
  let ar := hSel (z % 2 == 0) (hIdJ 1 #[z, z + 1, z * 3]) #[z]
  ar.size.toUInt64 + (hIdJ 1 hApp) (hAdd3 z 1) z
@[noinline] def polyP (z : UInt64) : UInt64 :=
  let pr := hIdN 1 ((some "k" : Option String), z.toNat % 7)
  (match pr.1 with | some p => p.length | none => 2).toUInt64 + pr.2.toUInt64 + (hIdN 1 hApp) (hAdd3 z 47) z
@[noinline] def polyC (z : UInt64) : UInt64 := (hIdN 2 hApp) (hAdd3 z 47) z + (hSel (z % 3 == 0) hApp hApp) (hAdd3 z 1) z
@[noinline] def cpfa (z : UInt64) : FloatArray := (FloatArray.emptyWithCapacity 4).push (Float.sin 2.5 + z.toFloat)
@[noinline] def cpfb (z : UInt64) : FloatArray := ((FloatArray.emptyWithCapacity 4).push 1.5).push (z.toFloat)
@[noinline] def cpba (z : UInt64) : ByteArray := (ByteArray.emptyWithCapacity 4).push z.toUInt8
@[noinline] def cpap (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).push z
@[noinline] def cpas (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).set! (z.toNat % 3) z
@[noinline] def cpaw (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).swapIfInBounds 0 (z.toNat % 4)
@[noinline] def cpao (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64).pop
@[noinline] def cpac (z : UInt64) : Array UInt64 := (#[1, 2, 3, 4] : Array UInt64) ++ #[z]
@[noinline] def cpak (z : UInt64) : Array UInt64 := hCons (#[1, 2, 3, 4] : Array UInt64) z
@[noinline] def cpsp (z : UInt64) : String := "abc".push (Char.ofNat (97 + z.toNat % 20))
@[noinline] def cpsa (z : UInt64) : String := "abc" ++ toString z
@[noinline] def f0 (x : UInt64) (r : IO.Ref (Array Float32)) (cell : IO.Ref UInt64) (msg : String) (a0 : USize) (a1 : (Array Int64)) : IO (Array Float32) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    r.modify fun acc => ((acc).pop)
    if (((3032 : UInt16) < (if false then (9183 : UInt16) else (12159 : UInt16)))) && i % 5 == 4 then throw (IO.userError msg)
    cell.modify (· + (if ((2 : UInt32) <= (4294967295 : UInt32)) then (((((#[(1 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => Nat.bitwise (fun ba bb => if ba && !bb && lv % 3 == (i) % 3 then panic! s!"pb {lv}" else ba || bb) lv.toNat ((767 : Nat) % 9))).foldl (fun (c : UInt64) _ => c + 1) 0)) else i))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (x : UInt64) (r : IO.Ref (Nat × Nat)) (cell : IO.Ref UInt64) (msg : String)  : IO (Nat × Nat) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : (Array (Nat × Nat)) := (if ((((20976 : UInt32)).toInt32).toFloat32 == ((((#[(0.0 : Float32)] : Array Float32)).foldl (· + ·) 0))) then (((#[] : Array (Nat × Nat))).pop) else ((((((#[] : Array (Nat × Nat))).push ((908 : Nat) + 9223372036854775808, (908 : Nat) % 3)))).set! ((i) % 8).toNat acc))
    let v1 : Float32 := (Float32.sin (Float32.ofNat 976))
    r.set ((((((1180591620717411303424 + 311 : Nat) * (((some (816 : Nat) : Option Nat)).getD (1180591620717411303424 + 294 : Nat)))), ((hjPick ((HNode.seq (hjMk (255 : UInt64)) (hjMk (1543636 : UInt64)))) (1180591620717411303424 + 715 : Nat)).2)) : Nat × Nat))
    if ((if ((Float.ofNat 316) == (Float.ofNat 555)) then true else true)) && i % 5 == 1 then throw (IO.userError msg)
    cell.modify (· + (((Array.zipWith (fun (lv lw : UInt64) => (if (lv + lw) % 4 == ((if false then i else i)) % 4 then panic! s!"pe {(lv + lw)}" else (lv + lw))) ((((#[(4845873199050653696 : UInt64)] : Array UInt64)).set! ((i) % 8).toNat (46077 : UInt64))) ((((#[(4845873199050653696 : UInt64)] : Array UInt64)).set! ((i) % 8).toNat (46077 : UInt64)))).foldl (fun (c : UInt64) _ => c + 1) 0)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

partial def l2 (i : UInt64) (n : UInt64) (acc : UInt16) (a0 : (String × Nat)) (a1 : Shape) (a2 : (Array (String × Nat))) (a3 : HNode) : UInt16 :=
  let v0 : UInt8 := (if false then (((hSumB (ByteArray.emptyWithCapacity 4) (1180591620717411303424 + 190 : Nat) 0)) <<< ((202 : UInt8) ^^^ (214 : UInt8))) else ((({ (⟨(11742951207135772375 : UInt64), (1.0e10 : Float), (1 : UInt8), true⟩ : Q) with a := i })).c))
  let v1 : (Nat × Nat) := (if (acc < acc) then ((((#[] : Array (Nat × Nat)))).back!) else (((if true then (#[(((908 : Nat), (929 : Nat)) : Nat × Nat), (((922 : Nat), (614 : Nat)) : Nat × Nat)] : Array (Nat × Nat)) else (#[] : Array (Nat × Nat)))).back!))
  if i < n then l2 (i + 1) n acc a0 a1 a2 a3 else acc

@[noinline] def f2 (x : UInt64) (acc0 : UInt16) (a0 : (String × Nat)) (a1 : Shape) (a2 : (Array (String × Nat))) (a3 : HNode) : UInt16 := l2 0 (x % 12) acc0 a0 a1 a2 a3

@[noinline] def f3 (x : UInt64) (r : IO.Ref Float) (cell : IO.Ref UInt64) (msg : String) (a0 : (Array Float32)) : IO Float := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : Bool := (acc < (((((FloatArray.emptyWithCapacity 4)).push acc))[((((hRun (hFnTab[(i).toNat % 2]!) i))) % 8).toNat]!))
    let v1 : Float32 := ((((if v0 then (⟨(1055863321178 : UInt64), (2.5 : Float), (77 : UInt8), (844 : Nat)⟩ : Pt) else (⟨(89969911894 : UInt64), (7.125 : Float), (20 : UInt8), (763 : Nat)⟩ : Pt))).a)).toFloat32
    r.set (if (if (((1000000007 : Int) + Int.ofNat ((193 : UInt8)).toNat) == (4611686018427387903 : Int)) then (((some ("😀 x" : String) : Option String)).isSome) else (((9223372036854775808 : UInt64)).toInt64 < ((65535 : UInt64)).toInt64)) then ((hAppF (fun (lv : Float) => lv * (if true then acc else acc) + ((0 : UInt8)).toFloat) (acc / acc))) else ((if v0 then acc else acc) * (((216 : UInt8)).toInt8).toFloat))
    if (((((112 : UInt8)).toInt8 + ((82 : UInt8)).toInt8) != (((165 : UInt8)).toInt8 + ((248 : UInt8)).toInt8))) && i % 5 == 0 then throw (IO.userError msg)
    cell.modify (· + (((let sh := (Except.ok (64361035782636618 : UInt64) : Except String UInt64); (match hlEx sh (((((#[] : Array UInt64)).map (fun (lv : UInt64) => Nat.bitwise (fun ba bb => if ba && !bb && lv % 3 == (i) % 3 then panic! s!"pb {lv}" else ba || bb) lv.toNat ((1180591620717411303424 + 567 : Nat) % 9))).foldl (fun (c : UInt64) _ => c + 1) 0)) with | .ok v => v | .error s => s.length.toUInt64) + (match sh with | .ok v => v * 3 | .error _ => 1))) : UInt64))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f4 (a0 : SO) (a1 : E) (a2 : (Option String)) (a3 : HNode) : (Array (String × Nat)) :=
  let v0 : (Option Nat) := ((if ((Float32.abs (0.0 : Float32)) <= (((46064 : UInt16)).toInt16).toFloat32) then some (hjPick a3 2).2 else none : Option Nat))
  let v1 : (Array E) := (((((((let sh := (#[] : Array E); if sh.size ≤ 8 then (sh.set! (((32 : UInt64)) % 8).toNat a1).pop ++ sh else sh.pop))).reverse)).set! (((let r := ((((#[((U.txt ("??/" : String) (286 : Nat))), (U.nil), ((U.txt ("??/" : String) (286 : Nat)))] : Array U).extract 0 ((((1592128645 : UInt64)).toInt64).toUInt64 % 4).toNat)).mapM (fun (e : U) => (do modify (· + 1); if (let x := e; U.key x) % 5 == ((1.0e10 : Float)).toBits % 5 then throw "e" else pure (let x := (let x := e; U.key x) + 1; x) : StateT UInt64 (Except String) UInt64))).run ((1.0e10 : Float)).toBits; let r := r.map (fun (p : Array UInt64 × UInt64) => p.1); ((match r with | .ok ys => ys.foldl (fun (s : UInt64) (y : UInt64) => s * 3 + (let x := y; x)) 0 | .error m => m.length.toUInt64) : UInt64))) % 8).toNat ({ (((#[] : Array E)).back!) with c := (869 : Nat) })) : (Array E))
  let v2 : UInt8 := ((124 : UInt8) ^^^ (255 : UInt8))
  ((let ab := ((#[] : Array (String × Nat))); let bb := (#[] : Array (String × Nat)); if ab.size + bb.size ≤ 16 then ab ++ bb else ab))

@[noinline] def polyAll (z : UInt64) : UInt64 := polyS z + polyQ z + polyA z + polyP z + polyC z + polyS (z + 1) + polyP (z + 1) + (hIdX 1 z) + (hIdX 1 (Q.mk z 2.5 1 false)).a + (hIdX 1 #[z]).size.toUInt64 + (hIdX 1 hApp) (hAdd3 z 3) z + (hIdX 1 (some "k", z.toNat % 5)).2.toUInt64
@[noinline] def cpUse (z : UInt64) : String :=
  let r := ""
  let afa := cpfa z
  let bfa := cpfa (z + 1)
  let r := r ++ s!"fa {(afa).data.map Float.toBits} {(bfa).data.map Float.toBits}"
  let afb := cpfb z
  let bfb := cpfb (z + 1)
  let r := r ++ s!"fb {(afb).data.map Float.toBits} {(bfb).data.map Float.toBits}"
  let aba := cpba z
  let bba := cpba (z + 1)
  let r := r ++ s!"ba {(aba).toList} {(bba).toList}"
  let aap := cpap z
  let bap := cpap (z + 1)
  let r := r ++ s!"ap {aap} {bap}"
  let aas := cpas z
  let bas := cpas (z + 1)
  let r := r ++ s!"as {aas} {bas}"
  let aaw := cpaw z
  let baw := cpaw (z + 1)
  let r := r ++ s!"aw {aaw} {baw}"
  let aao := cpao z
  let bao := cpao (z + 1)
  let r := r ++ s!"ao {aao} {bao}"
  let aac := cpac z
  let bac := cpac (z + 1)
  let r := r ++ s!"ac {aac} {bac}"
  let aak := cpak z
  let bak := cpak (z + 1)
  let r := r ++ s!"ak {aak} {bak}"
  let asp := cpsp z
  let bsp := cpsp (z + 1)
  let r := r ++ s!"sp {asp} {bsp}"
  let asa := cpsa z
  let bsa := cpsa (z + 1)
  let r := r ++ s!"sa {asa} {bsa}"
  r
def e0 (acc : Array UInt64) (p : UInt64) (q r : Bool) : Nat → Array UInt64
  | 0 => acc
  | i + 1 => Id.run do
    let mut m : UInt64 := p + i.toUInt64
    let a0 := acc.set! (i % 2) (m * 1)
    m := m * 5
    let a1 := a0.set! (i % 4) (i.toUInt64 * 5)
    return e0 (if p % 2 == 1 then acc else acc.push (m * 2)) p q r i
@[noinline] def g0 (x p : UInt64) (q r : Bool) : UInt64 := (((e0 #[] p q r (x % 20).toNat).map (· * 3 + 1)).foldl (· + ·) 0)

def run (z : UInt64) : IO Unit := do
  IO.println s!"poly: {polyAll z} {polyAll (z + 2)}"
  IO.println s!"cpUse: {cpUse z} {cpUse (z + 1)}"
  let r ← IO.mkRef (#[] : Array Float32)
  let c ← IO.mkRef ((65685392360302001 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((65156712902 : UInt64) ^^^ z) r c "boom" ((18442240474082181120 : USize) ^^^ z.toUSize) (#[(((18446744073709551615 : UInt64) ^^^ z)).toInt64, (((1299688441 : UInt64) ^^^ z)).toInt64] : Array Int64)).toList.map Float32.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Float32.toBits)} cell {← c.get}"
  let r ← IO.mkRef (#[] : Array Float32)
  let c ← IO.mkRef ((3 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((57176 : UInt64) ^^^ z) r c "boom" ((1948300154151109676 : USize) ^^^ z.toUSize) (#[(((2 : UInt64) ^^^ z)).toInt64, (((912073 : UInt64) ^^^ z)).toInt64] : Array Int64)).toList.map Float32.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Float32.toBits)} cell {← c.get}"
  let r ← IO.mkRef (#[] : Array Float32)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((27912109496483566 : UInt64) ^^^ z) r c "boom" ((2 : USize) ^^^ z.toUSize) (#[] : Array Int64)).toList.map Float32.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Float32.toBits)} cell {← c.get}"
  let r ← IO.mkRef (#[(Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 2225781182)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 640)).toBits ^^^ z.toUInt32))] : Array Float32)
  let c ← IO.mkRef ((13830554455654793216 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((12851838136 : UInt64) ^^^ z) r c "boom" ((230915698528 : USize) ^^^ z.toUSize) (#[(((2554147091 : UInt64) ^^^ z)).toInt64, (((0 : UInt64) ^^^ z)).toInt64, (((4607182418800017408 : UInt64) ^^^ z)).toInt64] : Array Int64)).toList.map Float32.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Float32.toBits)} cell {← c.get}"
  let r ← IO.mkRef (#[(Float32.ofBits (((Float32.ofNat 138)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32)
  let c ← IO.mkRef ((212574431667153 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((85 : UInt64) ^^^ z) r c "boom" ((9221120237041090560 : USize) ^^^ z.toUSize) (#[(((33013032763 : UInt64) ^^^ z)).toInt64] : Array Int64)).toList.map Float32.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Float32.toBits)} cell {← c.get}"
  let r ← IO.mkRef (#[(Float32.ofBits (((Float32.ofNat 761)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32))] : Array Float32)
  let c ← IO.mkRef ((658986904 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((6440900 : UInt64) ^^^ z) r c "boom" ((255 : USize) ^^^ z.toUSize) (#[(((18442240474082181120 : UInt64) ^^^ z)).toInt64] : Array Int64)).toList.map Float32.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Float32.toBits)} cell {← c.get}"
  let r ← IO.mkRef (#[] : Array Float32)
  let c ← IO.mkRef ((84892181 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" ((2407714 : USize) ^^^ z.toUSize) (#[] : Array Int64)).toList.map Float32.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Float32.toBits)} cell {← c.get}"
  let r ← IO.mkRef (#[(Float32.ofBits (((Float32.ofBits 10079)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 4162251350)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32)
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((2538593179 : UInt64) ^^^ z) r c "boom" ((13830554455654793216 : USize) ^^^ z.toUSize) (#[(((2937623267 : UInt64) ^^^ z)).toInt64] : Array Int64)).toList.map Float32.toBits)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map Float32.toBits)} cell {← c.get}"
  let r ← IO.mkRef (((450 + z.toNat : Nat), (307 + z.toNat : Nat)) : Nat × Nat)
  let c ← IO.mkRef ((82 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((2 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (((1180591620717411303424 + 993 + z.toNat : Nat), (215 + z.toNat : Nat)) : Nat × Nat)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((17218380134860564 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (((92 + z.toNat : Nat), (82 + z.toNat : Nat)) : Nat × Nat)
  let c ← IO.mkRef ((2145356637859874610 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((2 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (((506 + z.toNat : Nat), (1180591620717411303424 + 625 + z.toNat : Nat)) : Nat × Nat)
  let c ← IO.mkRef ((12834458 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((3 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (((603 + z.toNat : Nat), (1180591620717411303424 + 868 + z.toNat : Nat)) : Nat × Nat)
  let c ← IO.mkRef ((255 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((11619007 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (((1180591620717411303424 + 352 + z.toNat : Nat), (1180591620717411303424 + 421 + z.toNat : Nat)) : Nat × Nat)
  let c ← IO.mkRef ((72 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((57977 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (((101 + z.toNat : Nat), (992 + z.toNat : Nat)) : Nat × Nat)
  let c ← IO.mkRef ((14198916116303424 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((11303591 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (((1180591620717411303424 + 596 + z.toNat : Nat), (791 + z.toNat : Nat)) : Nat × Nat)
  let c ← IO.mkRef ((27388966994470889 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((13830554455654793216 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  IO.println s!"f2: {f2 ((62109250848342652 : UInt64) ^^^ z) ((62853 : UInt16) ^^^ z.toUInt16) ((("k\n\"" : String), (401 + z.toNat : Nat)) : String × Nat) (Shape.rect ((47262 : UInt32) ^^^ z.toUInt32) ((490971720 : UInt32) ^^^ z.toUInt32) (1180591620717411303424 + 660 + z.toNat : Nat)) (#[((("??/" : String), (920 + z.toNat : Nat)) : String × Nat), ((("k\n\"" : String), (1180591620717411303424 + 168 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat)) (hjMk ((14780120 : UInt64) ^^^ z))}"
  IO.println s!"f2: {f2 ((3892185 : UInt64) ^^^ z) ((20041 : UInt16) ^^^ z.toUInt16) ((("??/" : String), (781 + z.toNat : Nat)) : String × Nat) Shape.empty (#[((("😀 x" : String), (944 + z.toNat : Nat)) : String × Nat), ((("k\n\"" : String), (45 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat)) (hjMk ((836318527 : UInt64) ^^^ z))}"
  IO.println s!"f2: {f2 ((16825263065850632147 : UInt64) ^^^ z) ((123 : UInt16) ^^^ z.toUInt16) ((("😀 x" : String), (830 + z.toNat : Nat)) : String × Nat) (Shape.circle (Float.ofBits (((Float.ofNat 723)).toBits ^^^ z))) (#[((("😀 x" : String), (140 + z.toNat : Nat)) : String × Nat), ((("héllo" : String), (788 + z.toNat : Nat)) : String × Nat), ((("" : String), (441 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat)) (hjMk ((2565415556 : UInt64) ^^^ z))}"
  IO.println s!"f2: {f2 ((9114750 : UInt64) ^^^ z) ((7 : UInt16) ^^^ z.toUInt16) ((("a" : String), (1180591620717411303424 + 939 + z.toNat : Nat)) : String × Nat) (Shape.rect ((11545528 : UInt32) ^^^ z.toUInt32) ((1379030195 : UInt32) ^^^ z.toUInt32) (546 + z.toNat : Nat)) (#[((("😀 x" : String), (642 + z.toNat : Nat)) : String × Nat), ((("😀 x" : String), (506 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat)) (hjMk ((49676219436096344 : UInt64) ^^^ z))}"
  IO.println s!"f2: {f2 ((1 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) ((("a" : String), (248 + z.toNat : Nat)) : String × Nat) (Shape.circle (Float.ofBits (((2.5 : Float)).toBits ^^^ z))) (#[((("k\n\"" : String), (358 + z.toNat : Nat)) : String × Nat), ((("a" : String), (1180591620717411303424 + 950 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat)) (hjMk ((256 : UInt64) ^^^ z))}"
  IO.println s!"f2: {f2 ((1826019364295124710 : UInt64) ^^^ z) ((0 : UInt16) ^^^ z.toUInt16) ((("k\n\"" : String), (514 + z.toNat : Nat)) : String × Nat) Shape.empty (#[((("héllo" : String), (1180591620717411303424 + 699 + z.toNat : Nat)) : String × Nat), ((("héllo" : String), (697 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat)) (hjMk ((7 : UInt64) ^^^ z))}"
  IO.println s!"f2: {f2 ((4294967295 : UInt64) ^^^ z) ((26486 : UInt16) ^^^ z.toUInt16) ((("" : String), (905 + z.toNat : Nat)) : String × Nat) (Shape.circle (Float.ofBits (((2.5 : Float)).toBits ^^^ z))) (#[] : Array (String × Nat)) (hjMk ((18442240474082181120 : UInt64) ^^^ z))}"
  IO.println s!"f2: {f2 ((7827542158344775528 : UInt64) ^^^ z) ((17336 : UInt16) ^^^ z.toUInt16) ((("a" : String), (455 + z.toNat : Nat)) : String × Nat) Shape.empty (#[((("??/" : String), (1180591620717411303424 + 863 + z.toNat : Nat)) : String × Nat), ((("k\n\"" : String), (712 + z.toNat : Nat)) : String × Nat), ((("😀 x" : String), (1180591620717411303424 + 698 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat)) (hjMk ((13830554455654793216 : UInt64) ^^^ z))}"
  let r ← IO.mkRef (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((22028998561417364 : UInt64) ^^^ z) r c "boom" (#[(Float32.ofBits (((Float32.ofNat 878)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 309688739)).toBits ^^^ z.toUInt32))] : Array Float32)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 2582619)).toBits ^^^ z))
  let c ← IO.mkRef ((328055337845 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((37 : UInt64) ^^^ z) r c "boom" (#[] : Array Float32)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 398)).toBits ^^^ z))
  let c ← IO.mkRef ((4294967295 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((7 : UInt64) ^^^ z) r c "boom" (#[] : Array Float32)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 18446744073709551615)).toBits ^^^ z))
  let c ← IO.mkRef ((3 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((40917677393499379 : UInt64) ^^^ z) r c "boom" (#[(Float32.ofBits (((Float32.ofBits 65535)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 372)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 632)).toBits ^^^ z.toUInt32))] : Array Float32)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 910235555634311314)).toBits ^^^ z))
  let c ← IO.mkRef ((121755048872838 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((27 : UInt64) ^^^ z) r c "boom" (#[] : Array Float32)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 39104)).toBits ^^^ z))
  let c ← IO.mkRef ((3976450088891866 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((66454764088488 : UInt64) ^^^ z) r c "boom" (#[(Float32.ofBits (((Float32.ofBits 2412751221)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 86)).toBits ^^^ z.toUInt32))] : Array Float32)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 899)).toBits ^^^ z))
  let c ← IO.mkRef ((9043817538537866 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((0 : UInt64) ^^^ z) r c "boom" (#[(Float32.ofBits (((Float32.ofBits 3)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 569)).toBits ^^^ z.toUInt32))] : Array Float32)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 238)).toBits ^^^ z))
  let c ← IO.mkRef ((36217172433005 : UInt64) ^^^ z)
  try IO.println s!"f3: {(← f3 ((23388500430166435 : UInt64) ^^^ z) r c "boom" (#[(Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 596)).toBits ^^^ z.toUInt32))] : Array Float32)).toBits}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {(← r.get).toBits} cell {← c.get}"
  IO.println s!"f4: {f4 (⟨some (toString (452 + z.toNat : Nat)), (600 + z.toNat : Nat)⟩ : SO) (⟨(789 + z.toNat : Nat), ("??/" : String), (1180591620717411303424 + 523 + z.toNat : Nat)⟩ : E) (some ("a" : String) : Option String) (hjMk ((104304085216822 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (⟨some (toString (1180591620717411303424 + 867 + z.toNat : Nat)), (1180591620717411303424 + 476 + z.toNat : Nat)⟩ : SO) (⟨(494 + z.toNat : Nat), ("😀 x" : String), (351 + z.toNat : Nat)⟩ : E) (some ("héllo" : String) : Option String) (hjMk ((718581477496 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (⟨none, (1180591620717411303424 + 756 + z.toNat : Nat)⟩ : SO) (⟨(211 + z.toNat : Nat), ("k\n\"" : String), (791 + z.toNat : Nat)⟩ : E) (none : Option String) (hjMk ((9221120237041090560 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (⟨none, (1180591620717411303424 + 756 + z.toNat : Nat)⟩ : SO) (⟨(1180591620717411303424 + 687 + z.toNat : Nat), ("héllo" : String), (1180591620717411303424 + 600 + z.toNat : Nat)⟩ : E) (some ("" : String) : Option String) (hjMk ((4845873199050653696 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (⟨some (toString (1180591620717411303424 + 215 + z.toNat : Nat)), (501 + z.toNat : Nat)⟩ : SO) (⟨(1180591620717411303424 + 383 + z.toNat : Nat), ("k\n\"" : String), (1180591620717411303424 + 130 + z.toNat : Nat)⟩ : E) (some ("😀 x" : String) : Option String) (hjMk ((244 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (⟨none, (120 + z.toNat : Nat)⟩ : SO) (⟨(683 + z.toNat : Nat), ("a" : String), (1180591620717411303424 + 892 + z.toNat : Nat)⟩ : E) (some ("😀 x" : String) : Option String) (hjMk ((7 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (⟨some (toString (639 + z.toNat : Nat)), (908 + z.toNat : Nat)⟩ : SO) (⟨(550 + z.toNat : Nat), ("k\n\"" : String), (547 + z.toNat : Nat)⟩ : E) (some ("héllo" : String) : Option String) (hjMk ((987949468603 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (⟨some (toString (1180591620717411303424 + 173 + z.toNat : Nat)), (899 + z.toNat : Nat)⟩ : SO) (⟨(1180591620717411303424 + 499 + z.toNat : Nat), ("héllo" : String), (439 + z.toNat : Nat)⟩ : E) (some ("??/" : String) : Option String) (hjMk ((183 : UInt64) ^^^ z))}"
  IO.println s!"g0: {g0 ((65535 : UInt64) ^^^ z) ((147238959 : UInt64) ^^^ z) (true != (z == 7)) (true != (z == 7))}"
  IO.println s!"g0: {g0 ((186121812527201 : UInt64) ^^^ z) ((2 : UInt64) ^^^ z) (true != (z == 7)) (true != (z == 7))}"
  IO.println s!"g0: {g0 ((46 : UInt64) ^^^ z) ((101390 : UInt64) ^^^ z) (true != (z == 7)) (true != (z == 7))}"
  IO.println s!"g0: {g0 ((18179415522934268614 : UInt64) ^^^ z) ((253583477377965 : UInt64) ^^^ z) (false != (z == 7)) (true != (z == 7))}"
  IO.println s!"g0: {g0 ((0 : UInt64) ^^^ z) ((1489942100 : UInt64) ^^^ z) (false != (z == 7)) (false != (z == 7))}"
  IO.println s!"g0: {g0 ((4279929611085771588 : UInt64) ^^^ z) ((18446744073709551615 : UInt64) ^^^ z) (false != (z == 7)) (false != (z == 7))}"
  IO.println s!"g0: {g0 ((4607182418800017408 : UInt64) ^^^ z) ((4996868 : UInt64) ^^^ z) (false != (z == 7)) (true != (z == 7))}"
  IO.println s!"g0: {g0 ((9218868437227405312 : UInt64) ^^^ z) ((10006738309212493835 : UInt64) ^^^ z) (true != (z == 7)) (false != (z == 7))}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
