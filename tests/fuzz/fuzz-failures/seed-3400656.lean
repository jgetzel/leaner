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
@[noinline] def f0 (a0 : (List UInt64)) : USize :=
  let v0 : Float := (if (if (if true then false else true) then (true || false) else (((23450 : UInt16)).toInt16 < ((27999 : UInt16)).toInt16)) then (if (if false then true else false) then (((⟨(14570522 : UInt64), (Float.ofNat 212), (213 : UInt8), (732 : Nat)⟩ : Pt)).b) else (((#[(Float.ofBits 230), (Float.ofBits 10089428796989037), (1.0e10 : Float)] : Array Float))[(((6392512519531166389 : UInt64)) % 8).toNat]!)) else (if false then (Float.ofBits 18446744073709551615) else (if true then (Float.ofBits 678132499406) else (Float.ofBits 90167814589800))))
  let v1 : E := (⟨(830 : Nat), ("😀 x" : String), (1180591620717411303424 + 547 : Nat)⟩ : E)
  let v2 : ByteArray := (((if (((54076 : UInt16)).toInt16 < ((7 : UInt16)).toInt16) then (((ByteArray.emptyWithCapacity 4).push (175 : UInt8))) else (if true then (((ByteArray.emptyWithCapacity 4).push (1 : UInt8)).push (0 : UInt8)) else ((ByteArray.emptyWithCapacity 4).push (98 : UInt8))))).push (if (if true then false else false) then ((34749 : UInt16)).toUInt8 else (if false then (1 : UInt8) else (230 : UInt8))))
  let v3 : Int64 := (if true then (((532514796417 : UInt64)).toInt64 &&& ((61350471764592822 : UInt64)).toInt64) else ((((#[((129195463240277 : UInt64)).toInt64, ((2114625681 : UInt64)).toInt64] : Array Int64)))[(((if true then (18996575795177 : UInt64) else (0 : UInt64))) % 8).toNat]!))
  (v0).toUSize

@[noinline] def f1 (x : UInt64) (r : IO.Ref UInt8) (cell : IO.Ref UInt64) (msg : String) (a0 : Float) : IO UInt8 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + ((((((#[] : Array UInt64)).set! ((i) % 8).toNat i)).foldl (· + ·) 0)))
    if (((if true then (20 : UInt8) else (6 : UInt8)) <= ((0 : UInt32)).toUInt8)) && i % 5 == 1 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : UInt16 := (65535 : UInt16)
    r.set (((((9221120237041090560 : UInt64)).toInt64).toInt8 ||| (((45549 : UInt16)).toInt16).toInt8)).toUInt8
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (x : UInt64) (r : IO.Ref Float) (cell : IO.Ref UInt64) (msg : String) (a0 : UInt16) (a1 : (Array SO)) : IO Float := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    r.modify fun acc => (((List.range ((((((((ByteArray.emptyWithCapacity 4).push (150 : UInt8)).push (1 : UInt8))).set! ((i) % 8).toNat (97 : UInt8))).size) % 40)).foldl (fun (la : FloatArray) (lv : Nat) => la.push (lv.toFloat * ((hSumF (FloatArray.emptyWithCapacity 4) (1180591620717411303424 + 33 : Nat) 0.0)))) (FloatArray.emptyWithCapacity 4)).foldl (· + ·) 0)
    if (((if true then ((255 : UInt8)).toInt8 else ((242 : UInt8)).toInt8) == (((4 : UInt8)).toInt8 ^^^ ((46 : UInt8)).toInt8))) && i % 5 == 3 then throw (IO.userError msg)
    cell.modify (· + ((hFirst [fun (lv : UInt64) => if lv > (if false then i else i) then some (lv + ((hApp (hAdd3 i i) i))) else none, fun (lv : UInt64) => if lv % 3 == 1 then some (lv * (if false then i else i)) else none] i)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {f0 ([] : List UInt64)}"
  IO.println s!"f0: {f0 ([] : List UInt64)}"
  IO.println s!"f0: {f0 ([] : List UInt64)}"
  IO.println s!"f0: {f0 ([((27965 : UInt64) ^^^ z), ((13830554455654793216 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ([] : List UInt64)}"
  IO.println s!"f0: {f0 ([((9221120237041090560 : UInt64) ^^^ z), ((16471903154610257936 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ([((4607182418800017408 : UInt64) ^^^ z), ((55618 : UInt64) ^^^ z)] : List UInt64)}"
  IO.println s!"f0: {f0 ([] : List UInt64)}"
  let r ← IO.mkRef ((33 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((14929197 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((45680985250441 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofNat 150)).toBits ^^^ z))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((214 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((42806984760886391 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofBits 55440)).toBits ^^^ z))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((32 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((12745135 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((6091745503979255245 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofNat 834)).toBits ^^^ z))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((178 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((45391 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((2 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofBits 40893)).toBits ^^^ z))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((30 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((629266925268 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((190900514494580 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofBits 372949303785)).toBits ^^^ z))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((0 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((12061242885641906636 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((66346877955789692 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofNat 788)).toBits ^^^ z))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((158 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((994029692703 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((3 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofBits 4845873199050653696)).toBits ^^^ z))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((122 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((57970 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((14541439787581996408 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofNat 137)).toBits ^^^ z))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 3647274)).toBits ^^^ z))
  let c ← IO.mkRef ((808447691137503008 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((1 : UInt64) ^^^ z) r c "boom" ((0 : UInt16) ^^^ z.toUInt16) (#[(⟨some (toString (804 + z.toNat : Nat)), (547 + z.toNat : Nat)⟩ : SO), (⟨some (toString (181 + z.toNat : Nat)), (1180591620717411303424 + 519 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 44594834821017)).toBits ^^^ z))
  let c ← IO.mkRef ((9221120237041090560 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((177507118589942 : UInt64) ^^^ z) r c "boom" ((40903 : UInt16) ^^^ z.toUInt16) (#[] : Array SO)).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((2.5 : Float)).toBits ^^^ z))
  let c ← IO.mkRef ((375057607640004689 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" ((17067 : UInt16) ^^^ z.toUInt16) (#[(⟨some (toString (720 + z.toNat : Nat)), (752 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 543012260463)).toBits ^^^ z))
  let c ← IO.mkRef ((49 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((28919 : UInt64) ^^^ z) r c "boom" ((3 : UInt16) ^^^ z.toUInt16) (#[(⟨some (toString (111 + z.toNat : Nat)), (759 + z.toNat : Nat)⟩ : SO), (⟨some (toString (668 + z.toNat : Nat)), (1180591620717411303424 + 168 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 2636807320)).toBits ^^^ z))
  let c ← IO.mkRef ((61423860004794946 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((3 : UInt64) ^^^ z) r c "boom" ((100 : UInt16) ^^^ z.toUInt16) (#[(⟨none, (550 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 10286734)).toBits ^^^ z))
  let c ← IO.mkRef ((9218868437227405312 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((4294967295 : UInt64) ^^^ z) r c "boom" ((255 : UInt16) ^^^ z.toUInt16) (#[(⟨some (toString (490 + z.toNat : Nat)), (1180591620717411303424 + 510 + z.toNat : Nat)⟩ : SO), (⟨some (toString (218 + z.toNat : Nat)), (337 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 753)).toBits ^^^ z))
  let c ← IO.mkRef ((1 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((3 : UInt64) ^^^ z) r c "boom" ((65535 : UInt16) ^^^ z.toUInt16) (#[(⟨some (toString (371 + z.toNat : Nat)), (371 + z.toNat : Nat)⟩ : SO), (⟨none, (1180591620717411303424 + 994 + z.toNat : Nat)⟩ : SO), (⟨none, (917 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 594548456570)).toBits ^^^ z))
  let c ← IO.mkRef ((1089785621990 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((9767335 : UInt64) ^^^ z) r c "boom" ((27282 : UInt16) ^^^ z.toUInt16) (#[] : Array SO)).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
