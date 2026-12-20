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
@[noinline] def f0 (a0 : Float32) (a1 : UInt32) : UInt32 :=
  let v0 : (String × Nat) := ((((let sh := ((#[((("héllo" : String), (450 : Nat)) : String × Nat), ((("k\n\"" : String), (455 : Nat)) : String × Nat)] : Array (String × Nat))); if sh.size ≤ 8 then (sh.swapIfInBounds ((((let lys := (([] : List UInt64)).map (fun (lv : UInt64) => lv.toNat % 1000 + ((333394 : UInt64)).toNat % 7); (lys.length + lys.foldl (· + ·) 0).toUInt64))) % 8).toNat (((765 : UInt64)) % 8).toNat) ++ sh.pop else sh.pop))).back!)
  let v1 : UInt32 := (if true then (a0).toUInt32 else (a1 &&& ((2 : UInt64)).toUInt32))
  let v2 : Float32 := ((((Float.ofBits 31082)).toUSize).toUInt16).toFloat32
  (((if true then ((111 : UInt32)).toInt32 else ((33 : UInt32)).toInt32)).toUInt32 &&& (((0 : UInt32) / a1) / (a1 + a1)))

@[noinline] def f1 (a0 : UInt16) : UInt64 :=
  let v0 : UInt8 := (((1 : UInt32)).toUInt8 * (((if false then (⟨(18446744073709551615 : UInt64), (Float.ofBits 185), (60 : UInt8), (1180591620717411303424 + 323 : Nat)⟩ : Pt) else (⟨(32 : UInt64), (1.0e10 : Float), (255 : UInt8), (991 : Nat)⟩ : Pt))).c))
  let v1 : UInt64 := (((match (if (a0 <= a0) then (((((({} : Std.HashMap UInt64 UInt64).insert (248730615594973 : UInt64) (44898 : UInt64)).insert (65535 : UInt64) (4294967295 : UInt64))).get? (13830554455654793216 : UInt64))) else (if true then (some (1175340870 : UInt64) : Option UInt64) else (some (18108813425957891217 : UInt64) : Option UInt64))) with | some v => v * (3 : UInt64) + ((hRun (hMkFn (18442240474082181120 : UInt64) (((some ("??/" : String) : Option String)).getD ("a" : String))) ((hFirst [fun (lv : UInt64) => if lv > (39302050306504063 : UInt64) then some (lv + (13830554455654793216 : UInt64)) else none, fun (lv : UInt64) => if lv % 3 == 1 then some (lv * (39302050306504063 : UInt64)) else none] (152589496979404 : UInt64))))) | none => ((hRun (hMkFn (18442240474082181120 : UInt64) (((some ("??/" : String) : Option String)).getD ("a" : String))) ((hFirst [fun (lv : UInt64) => if lv > (39302050306504063 : UInt64) then some (lv + (13830554455654793216 : UInt64)) else none, fun (lv : UInt64) => if lv % 3 == 1 then some (lv * (39302050306504063 : UInt64)) else none] (152589496979404 : UInt64)))))) : UInt64))
  ((if (((if (a0 <= a0) then ([(65535 : UInt64)] : List UInt64) else ([] : List UInt64))).map (· + ((let sh := ({ (⟨(none : Option UInt64), (Except.ok (7 : UInt64) : Except String UInt64), (4607182418800017408 : UInt64)⟩ : HS) with o := some ((⟨(none : Option UInt64), (Except.ok (7 : UInt64) : Except String UInt64), (4607182418800017408 : UInt64)⟩ : HS).k + v1) }); sh.o.getD sh.k + (match sh.e with | .ok v => v | .error s => s.length.toUInt64))))).all (fun (lv : UInt64) => lv % 7 != 3) then (1 : UInt64) else 0))

@[noinline] def f2 (a0 : Float) (a1 : (Except String UInt64)) (a2 : Float32) : (Array E) :=
  let v0 : HS := (⟨(none : Option UInt64), (Except.error ("k\n\"" : String) : Except String UInt64), (4294967295 : UInt64)⟩ : HS)
  let v1 : UInt8 := (((if ((("" : String) == ("😀 x" : String))) then ((match (U.pt (⟨(88826477012 : UInt64), (Float.ofBits 9221120237041090560), (255 : UInt8), (479 : Nat)⟩ : Pt)) with | .pt q => q | .txt _ n => ⟨1, 0.5, 2, n⟩ | .nil => ⟨0, 0.0, 0, 0⟩)) else ((match (U.txt ("😀 x" : String) (193 : Nat)) with | .pt q => q | .txt _ n => ⟨1, 0.5, 2, n⟩ | .nil => ⟨0, 0.0, 0, 0⟩)))).c)
  let v2 : (Except String (Option UInt64)) := (Except.ok (none : Option UInt64) : Except String (Option UInt64))
  ((let sh := (if true then (((#[] : Array E)).push (⟨(1180591620717411303424 + 258 : Nat), ("a" : String), (561 : Nat)⟩ : E)) else (((#[(⟨(915 : Nat), ("" : String), (1180591620717411303424 + 611 : Nat)⟩ : E)] : Array E)).pop)); if sh.size ≤ 8 then (sh.push ((⟨(((⟨(1180591620717411303424 + 587 : Nat), ("??/" : String), (74 : Nat)⟩ : E)).a), (if true then ("" : String) else ("??/" : String)), (((((#[] : Array UInt64)).map (· + (3072 : UInt64))).foldl (fun (lc : Nat) (lv : UInt64) => if lv % 2 == 0 then lc + 1 else lc) 0))⟩ : E))) ++ sh else sh.pop))

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {f0 (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)) ((5940 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f0: {f0 (Float32.ofBits (((Float32.ofNat 185)).toBits ^^^ z.toUInt32)) ((65535 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f0: {f0 (Float32.ofBits (((Float32.ofBits 2)).toBits ^^^ z.toUInt32)) ((5032 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f0: {f0 (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)) ((938786246 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f0: {f0 (Float32.ofBits (((Float32.ofNat 578)).toBits ^^^ z.toUInt32)) ((0 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f0: {f0 (Float32.ofBits (((Float32.ofNat 558)).toBits ^^^ z.toUInt32)) ((11699237 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f0: {f0 (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)) ((0 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f0: {f0 (Float32.ofBits (((Float32.ofBits 4082633862)).toBits ^^^ z.toUInt32)) ((0 : UInt32) ^^^ z.toUInt32)}"
  IO.println s!"f1: {f1 ((37328 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f1: {f1 ((45615 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f1: {f1 ((26337 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f1: {f1 ((255 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f1: {f1 ((9494 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f1: {f1 ((13963 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f1: {f1 ((1 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f1: {f1 ((0 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f2: {((f2 (Float.ofBits (((2.5 : Float)).toBits ^^^ z)) (Except.error ("??/" : String) : Except String UInt64) (Float32.ofBits (((Float32.ofNat 149)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f2: {((f2 (Float.ofBits (((Float.ofBits 184570745614)).toBits ^^^ z)) (Except.error ("😀 x" : String) : Except String UInt64) (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f2: {((f2 (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)) (Except.error ("héllo" : String) : Except String UInt64) (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f2: {((f2 (Float.ofBits (((2.5 : Float)).toBits ^^^ z)) (Except.error ("" : String) : Except String UInt64) (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f2: {((f2 (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)) (Except.ok ((3031902334 : UInt64) ^^^ z) : Except String UInt64) (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f2: {((f2 (Float.ofBits (((Float.ofNat 676)).toBits ^^^ z)) (Except.ok ((419933648895 : UInt64) ^^^ z) : Except String UInt64) (Float32.ofBits (((Float32.ofNat 179)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f2: {((f2 (Float.ofBits (((Float.ofBits 22066)).toBits ^^^ z)) (Except.error ("" : String) : Except String UInt64) (Float32.ofBits (((Float32.ofBits 1170969987)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f2: {((f2 (Float.ofBits (((Float.ofBits 16644530336738083449)).toBits ^^^ z)) (Except.ok ((16117930 : UInt64) ^^^ z) : Except String UInt64) (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
