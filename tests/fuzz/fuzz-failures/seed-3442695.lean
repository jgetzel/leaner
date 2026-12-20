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
@[noinline] def f0 (x : UInt64) (r : IO.Ref Float) (cell : IO.Ref UInt64) (msg : String) (a0 : Bool) : IO Float := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : UInt64 := ((hApp (hAdd3 ((hRun (hFnTab[(((hRun (hMkFn (265303330147712 : UInt64) ("héllo" : String)) (3 : UInt64)))).toNat % 2]!) ((145 : UInt8)).toUInt64)) i) i))
    r.set (((((((none : Option Q) <|> (some (⟨(256 : UInt64), (Float.ofNat 235), (0 : UInt8), true⟩ : Q) : Option Q)))).getD (if a0 then (⟨(49092587525913826 : UInt64), (Float.ofBits 255), (243 : UInt8), false⟩ : Q) else (⟨(4607182418800017408 : UInt64), (Float.ofNat 941), (0 : UInt8), true⟩ : Q)))).b)
    if ((if true then (if a0 then a0 else true) else a0)) && i % 5 == 4 then throw (IO.userError msg)
    cell.modify (· + i)
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (a0 : (Array Int)) (a1 : (Except String UInt64)) (a2 : Float) : (UInt64 × Float) :=
  let v0 : (Array Float32) := (#[(Float32.ofBits 0), (3.0e-2 : Float32), (Float32.ofNat 878)] : Array Float32)
  let v1 : UInt64 := (((803284501 : UInt32)).toUInt64 ^^^ ((hFirst [fun (lv : UInt64) => if lv > ((((#[(⟨(9221120237041090560 : UInt64), (1.0e10 : Float), (0 : UInt8), true⟩ : Q)] : Array Q)).foldl (fun (s : UInt64) (q : Q) => s + q.a) 0)) then some (lv + (if true then (255 : UInt64) else (65535 : UInt64))) else none, fun (lv : UInt64) => if lv % 3 == 1 then some (lv * ((((#[(⟨(9221120237041090560 : UInt64), (1.0e10 : Float), (0 : UInt8), true⟩ : Q)] : Array Q)).foldl (fun (s : UInt64) (q : Q) => s + q.a) 0))) else none] ((0 : UInt64) + (5574434770895436297 : UInt64)))))
  let v2 : Bool := (((((85 : UInt8)).toInt8 >>> ((237 : UInt8)).toInt8)).toFloat32 == (Float32.ofNat 166))
  (((if (if v2 then v2 else v2) then (#[(((8406561 : UInt64), (2.5 : Float)) : UInt64 × Float), (((3 : UInt64), (Float.ofNat 351)) : UInt64 × Float), (((4607182418800017408 : UInt64), (3.0e-2 : Float)) : UInt64 × Float)] : Array (UInt64 × Float)) else (((#[(((18681 : UInt64), (Float.ofBits 12927517)) : UInt64 × Float)] : Array (UInt64 × Float))).set! ((v1) % 8).toNat (((5992705878542148308 : UInt64), (Float.ofBits 46700561099109)) : UInt64 × Float))))[((((let lys := ((((#[(11779659 : UInt64), (39338319815441475 : UInt64), (3539958593 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => lv.toNat % 100)).filter (· % ((v1).toNat % 4 + 2) != 1)).toList; (lys.length + lys.foldl (· + ·) 0).toUInt64))) % 8).toNat]!)

@[noinline] def f2 (a0 : Bool) : UInt8 :=
  let v0 : HS := ({ ((⟨((hvFind (#[] : Array UInt64) (235 : UInt64))), (Except.ok (40425 : UInt64) : Except String UInt64), ((3892617475 : UInt64) % (859831609454682023 : UInt64))⟩ : HS)) with e := ((Except.ok (4294967295 : UInt64) : Except String UInt64)) })
  let v1 : SO := ((let son := ((#[((hvBest (#[] : Array UInt64) (180284876320 : UInt64) (none : Option Nat))), (none : Option Nat)].foldl (fun (s : Nat) (o : Option Nat) => s * 3 + ((match o with | some p => p | none => 1) : Nat)) 0)); (⟨if son % 2 == 0 then some (("héllo" : String) ++ "s") else none, son⟩ : SO)))
  (139 : UInt8)

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 5850127714413169)).toBits ^^^ z))
  let c ← IO.mkRef ((256 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((29735 : UInt64) ^^^ z) r c "boom" (true != (z == 7))).toBits}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))
  let c ← IO.mkRef ((11692704177680103426 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((613849500005 : UInt64) ^^^ z) r c "boom" (false != (z == 7))).toBits}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 3169236103)).toBits ^^^ z))
  let c ← IO.mkRef ((39839047204013095 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((6420289623056282109 : UInt64) ^^^ z) r c "boom" (false != (z == 7))).toBits}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 13830554455654793216)).toBits ^^^ z))
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((31806 : UInt64) ^^^ z) r c "boom" (false != (z == 7))).toBits}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))
  let c ← IO.mkRef ((58505887384008267 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((9800906839033134736 : UInt64) ^^^ z) r c "boom" (false != (z == 7))).toBits}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 130)).toBits ^^^ z))
  let c ← IO.mkRef ((265393398261512 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" (true != (z == 7))).toBits}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 666977238287)).toBits ^^^ z))
  let c ← IO.mkRef ((97 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((255 : UInt64) ^^^ z) r c "boom" (true != (z == 7))).toBits}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 146)).toBits ^^^ z))
  let c ← IO.mkRef ((13830554455654793216 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((2097382 : UInt64) ^^^ z) r c "boom" (true != (z == 7))).toBits}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toBits} cell {← c.get}"
  IO.println s!"f1: {((f1 (#[((4611686018427387903 : Int) + Int.ofNat (((93 : UInt8) ^^^ z.toUInt8)).toNat)] : Array Int) (Except.error ("" : String) : Except String UInt64) (Float.ofBits (((Float.ofNat 895)).toBits ^^^ z))).1, (f1 (#[((4611686018427387903 : Int) + Int.ofNat (((93 : UInt8) ^^^ z.toUInt8)).toNat)] : Array Int) (Except.error ("" : String) : Except String UInt64) (Float.ofBits (((Float.ofNat 895)).toBits ^^^ z))).2.toBits)}"
  IO.println s!"f1: {((f1 (#[] : Array Int) (Except.ok ((4607182418800017408 : UInt64) ^^^ z) : Except String UInt64) (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))).1, (f1 (#[] : Array Int) (Except.ok ((4607182418800017408 : UInt64) ^^^ z) : Except String UInt64) (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))).2.toBits)}"
  IO.println s!"f1: {((f1 (#[((-18446744073709551616 : Int) + Int.ofNat (((98 : UInt8) ^^^ z.toUInt8)).toNat)] : Array Int) (Except.error ("k\n\"" : String) : Except String UInt64) (Float.ofBits (((Float.ofBits 43)).toBits ^^^ z))).1, (f1 (#[((-18446744073709551616 : Int) + Int.ofNat (((98 : UInt8) ^^^ z.toUInt8)).toNat)] : Array Int) (Except.error ("k\n\"" : String) : Except String UInt64) (Float.ofBits (((Float.ofBits 43)).toBits ^^^ z))).2.toBits)}"
  IO.println s!"f1: {((f1 (#[((-4611686018427387904 : Int) + Int.ofNat (((72 : UInt8) ^^^ z.toUInt8)).toNat), (2147483648 : Int), (-2147483647 : Int)] : Array Int) (Except.ok ((225618146473 : UInt64) ^^^ z) : Except String UInt64) (Float.ofBits (((Float.ofNat 209)).toBits ^^^ z))).1, (f1 (#[((-4611686018427387904 : Int) + Int.ofNat (((72 : UInt8) ^^^ z.toUInt8)).toNat), (2147483648 : Int), (-2147483647 : Int)] : Array Int) (Except.ok ((225618146473 : UInt64) ^^^ z) : Except String UInt64) (Float.ofBits (((Float.ofNat 209)).toBits ^^^ z))).2.toBits)}"
  IO.println s!"f1: {((f1 (#[((-7 : Int) + Int.ofNat (((0 : UInt8) ^^^ z.toUInt8)).toNat)] : Array Int) (Except.ok ((4294705199236828058 : UInt64) ^^^ z) : Except String UInt64) (Float.ofBits (((Float.ofNat 117)).toBits ^^^ z))).1, (f1 (#[((-7 : Int) + Int.ofNat (((0 : UInt8) ^^^ z.toUInt8)).toNat)] : Array Int) (Except.ok ((4294705199236828058 : UInt64) ^^^ z) : Except String UInt64) (Float.ofBits (((Float.ofNat 117)).toBits ^^^ z))).2.toBits)}"
  IO.println s!"f1: {((f1 (#[] : Array Int) (Except.error ("héllo" : String) : Except String UInt64) (Float.ofBits (((Float.ofNat 904)).toBits ^^^ z))).1, (f1 (#[] : Array Int) (Except.error ("héllo" : String) : Except String UInt64) (Float.ofBits (((Float.ofNat 904)).toBits ^^^ z))).2.toBits)}"
  IO.println s!"f1: {((f1 (#[(-2147483647 : Int), ((7 : Int) + Int.ofNat (((76 : UInt8) ^^^ z.toUInt8)).toNat), (9223372036854775808 : Int)] : Array Int) (Except.error ("??/" : String) : Except String UInt64) (Float.ofBits (((Float.ofBits 16519470)).toBits ^^^ z))).1, (f1 (#[(-2147483647 : Int), ((7 : Int) + Int.ofNat (((76 : UInt8) ^^^ z.toUInt8)).toNat), (9223372036854775808 : Int)] : Array Int) (Except.error ("??/" : String) : Except String UInt64) (Float.ofBits (((Float.ofBits 16519470)).toBits ^^^ z))).2.toBits)}"
  IO.println s!"f1: {((f1 (#[(1 : Int), (3000000000 : Int), ((-0 : Int) + Int.ofNat (((0 : UInt8) ^^^ z.toUInt8)).toNat)] : Array Int) (Except.error ("k\n\"" : String) : Except String UInt64) (Float.ofBits (((Float.ofBits 49539183592549768)).toBits ^^^ z))).1, (f1 (#[(1 : Int), (3000000000 : Int), ((-0 : Int) + Int.ofNat (((0 : UInt8) ^^^ z.toUInt8)).toNat)] : Array Int) (Except.error ("k\n\"" : String) : Except String UInt64) (Float.ofBits (((Float.ofBits 49539183592549768)).toBits ^^^ z))).2.toBits)}"
  IO.println s!"f2: {f2 (false != (z == 7))}"
  IO.println s!"f2: {f2 (true != (z == 7))}"
  IO.println s!"f2: {f2 (false != (z == 7))}"
  IO.println s!"f2: {f2 (false != (z == 7))}"
  IO.println s!"f2: {f2 (true != (z == 7))}"
  IO.println s!"f2: {f2 (false != (z == 7))}"
  IO.println s!"f2: {f2 (false != (z == 7))}"
  IO.println s!"f2: {f2 (false != (z == 7))}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
