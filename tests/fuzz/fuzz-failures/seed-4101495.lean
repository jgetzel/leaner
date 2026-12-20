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
@[noinline] def f0 (a0 : (Except String (Option UInt64))) (a1 : (Except String (Option UInt64))) (a2 : (Array Float)) : Bool :=
  let v0 : (Array (String × Nat)) := ((let sh := ((let sh := (#[((("héllo" : String), (463 : Nat)) : String × Nat), ((("héllo" : String), (525 : Nat)) : String × Nat)] : Array (String × Nat)); if sh.size ≤ 8 then (sh.push (((("😀 x" : String), (843 : Nat)) : String × Nat))) ++ sh else sh.pop)); if sh.size ≤ 8 then (sh.push ((((if false then ("😀 x" : String) else ("k\n\"" : String)), ((((#[(((510 : Nat), (731 : Nat)) : Nat × Nat), (((1180591620717411303424 + 162 : Nat), (774 : Nat)) : Nat × Nat), (((475 : Nat), (771 : Nat)) : Nat × Nat)] : Array (Nat × Nat))).foldl (fun (s : Nat) (p : Nat × Nat) => (s + p.1 % 1000 + p.2 / 3) % 1000003) 0))) : String × Nat))) ++ sh else sh.pop))
  let v1 : (Array Float) := (#[] : Array Float)
  let v2 : (Array (UInt64 × Float)) := (((((#[(((213 : UInt64), (Float.ofNat 908)) : UInt64 × Float), (((13830554455654793216 : UInt64), (Float.ofNat 708)) : UInt64 × Float)] : Array (UInt64 × Float))).set! ((((match (U.pt (⟨(7937639 : UInt64), (Float.ofBits 1396427105), (44 : UInt8), (567 : Nat)⟩ : Pt)) with | .nil => (384561668499 : UInt64) | .txt s n => s.length.toUInt64 + n.toUInt64 | .pt q => q.a + q.n.toUInt64))) % 8).toNat ((((53722 : UInt64), (Float.ofNat 808)) : UInt64 × Float)))).push (((65535 : UInt64), (Float.ofBits 6540945264203754)) : UInt64 × Float))
  let v3 : (Array Int64) := (((#[((261038981843 : UInt64)).toInt64] : Array Int64)).set! (((27775508318925104 : UInt64)) % 8).toNat (if ((Float.ofBits 40) == (Float.ofBits 79313034780239)) then (((1 : UInt64)).toInt64 >>> ((13830554455654793216 : UInt64)).toInt64) else (((523641461396 : UInt64)).toInt64 &&& ((238391562295937 : UInt64)).toInt64)))
  ((((if true then (some (18446744073709551615 : UInt64) : Option UInt64) else (some (4607182418800017408 : UInt64) : Option UInt64))).getD ((8 : UInt64) >>> (1 : UInt64))) != (((((((#[(8120766 : UInt64), (258027772586 : UInt64), (67217940798645120 : UInt64)] : Array UInt64)).push (3571159 : UInt64))).filter (fun (lv : UInt64) => lv % (((((#[(⟨(9218868437227405312 : UInt64), (3.0e-2 : Float), (180 : UInt8), true⟩ : Q)] : Array Q)).foldl (fun (s : UInt64) (q : Q) => s + q.a) 0)) ||| 1) != 0)).map (· * ((((#[(⟨(9218868437227405312 : UInt64), (3.0e-2 : Float), (180 : UInt8), true⟩ : Q)] : Array Q)).foldl (fun (s : UInt64) (q : Q) => s + q.a) 0)))).foldl (· + ·) (0 : UInt64)))

@[noinline] def f1 (x : UInt64) (r : IO.Ref U) (cell : IO.Ref UInt64) (msg : String) (a0 : Float32) (a1 : Bool) : IO U := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (((match (if a1 then (Shape.circle (Float.ofBits 770525588)) else Shape.empty) with | .circle r => r.toUInt64 + (((("héllo" : String)).utf8ByteSize.toUInt64)) | .rect w h t => (w + h).toUInt64 + t.toUInt64 | .empty => (((("héllo" : String)).utf8ByteSize.toUInt64))) : UInt64)))
    if ((((255 : UInt8) <<< (0 : UInt8)) < (a0).toUInt8)) && i % 5 == 4 then throw (IO.userError msg)
    let acc ← r.get
    r.set (if (((3873430039 : UInt32)).toInt32 <= ((37177 : UInt32)).toInt32) then ((U.pt (⟨(234331764784884 : UInt64), (Float.ofBits 839434427857), (66 : UInt8), (35 : Nat)⟩ : Pt))) else ((let sa := ((match acc with | .txt s n => U.txt (s ++ "!") (n + 1) | .pt q => U.pt { q with a := q.a + 1 } | x => x)); (#[sa, (if a1 then acc else acc), sa])[((i * i) % 4).toNat]?.getD sa)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (a0 : UInt32) (a1 : (Array (UInt64 × Float))) (a2 : UInt16) : (Except String UInt64) :=
  let v0 : (Except String UInt64) := ((let sa := ((let sa := ((let sa := (Except.ok (84451340203929 : UInt64) : Except String UInt64); (#[sa, (Except.error ("" : String) : Except String UInt64), sa])[((9223372036854775808 : UInt64) % 4).toNat]?.getD sa)); (#[sa, ((hlEx (Except.error ("k\n\"" : String) : Except String UInt64) (9218868437227405312 : UInt64))), sa])[((if false then (1990392547 : UInt64) else (7 : UInt64)) % 4).toNat]?.getD sa)); (#[sa, (Except.ok (272493211403273 : UInt64) : Except String UInt64), sa])[((30786 : UInt64) % 4).toNat]?.getD sa))
  v0

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {f0 (Except.error ("??/" : String) : Except String (Option UInt64)) (Except.ok (some ((11024792966830307 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (#[(Float.ofBits (((Float.ofBits 2)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f0: {f0 (Except.ok (none : Option UInt64) : Except String (Option UInt64)) (Except.error ("héllo" : String) : Except String (Option UInt64)) (#[] : Array Float)}"
  IO.println s!"f0: {f0 (Except.ok (some ((2218261 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.error ("k\n\"" : String) : Except String (Option UInt64)) (#[(Float.ofBits (((7.125 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 46753375882506)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f0: {f0 (Except.ok (some ((32934997129818 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.ok (none : Option UInt64) : Except String (Option UInt64)) (#[(Float.ofBits (((Float.ofNat 421)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f0: {f0 (Except.ok (some ((1053746808806 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.ok (some ((4294967295 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (#[(Float.ofBits (((0.0 : Float)).toBits ^^^ z)), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 325)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f0: {f0 (Except.ok (none : Option UInt64) : Except String (Option UInt64)) (Except.ok (none : Option UInt64) : Except String (Option UInt64)) (#[(Float.ofBits (((2.5 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 9223372036854775808)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f0: {f0 (Except.ok (some ((3 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (Except.ok (some ((256 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (#[] : Array Float)}"
  IO.println s!"f0: {f0 (Except.error ("k\n\"" : String) : Except String (Option UInt64)) (Except.ok (some ((0 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (#[(Float.ofBits (((Float.ofNat 462)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 110277459595677)).toBits ^^^ z))] : Array Float)}"
  let r ← IO.mkRef (U.txt ("??/" : String) (896 + z.toNat : Nat))
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((4121761328 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)) (false != (z == 7))).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((18446744073709551615 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((74 : UInt8) ^^^ z.toUInt8), (99 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((13409549 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((12588449 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)) (true != (z == 7))).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((493700752130 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((141 : UInt8) ^^^ z.toUInt8), (257 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((171 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((13830554455654793216 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((Float32.ofBits 64495)).toBits ^^^ z.toUInt32)) (true != (z == 7))).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.txt ("" : String) (997 + z.toNat : Nat))
  let c ← IO.mkRef ((75 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((2 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((Float32.ofBits 201)).toBits ^^^ z.toUInt32)) (false != (z == 7))).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef U.nil
  let c ← IO.mkRef ((119 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)) (false != (z == 7))).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef U.nil
  let c ← IO.mkRef ((9345705 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((4294967295 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((Float32.ofBits 4846242)).toBits ^^^ z.toUInt32)) (false != (z == 7))).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((14780681693479766698 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 99)).toBits ^^^ z)), ((211 : UInt8) ^^^ z.toUInt8), (53 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((7694868 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((3 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32)) (true != (z == 7))).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((171232416815226781 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 909)).toBits ^^^ z)), ((5 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 462 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((7 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((751622135139 : UInt64) ^^^ z) r c "boom" (Float32.ofBits (((Float32.ofNat 612)).toBits ^^^ z.toUInt32)) (true != (z == 7))).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  IO.println s!"f2: {f2 ((2 : UInt32) ^^^ z.toUInt32) (#[((((4607182418800017408 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 640)).toBits ^^^ z))) : UInt64 × Float), ((((13344888130594184454 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 261800671282867)).toBits ^^^ z))) : UInt64 × Float), ((((44 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 632)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) ((59798 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f2: {f2 ((16172954 : UInt32) ^^^ z.toUInt32) (#[] : Array (UInt64 × Float)) ((38776 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f2: {f2 ((1638872447 : UInt32) ^^^ z.toUInt32) (#[((((955660456567 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 703417005529)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) ((0 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f2: {f2 ((0 : UInt32) ^^^ z.toUInt32) (#[] : Array (UInt64 × Float)) ((47 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f2: {f2 ((2392823908 : UInt32) ^^^ z.toUInt32) (#[] : Array (UInt64 × Float)) ((255 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f2: {f2 ((14656912 : UInt32) ^^^ z.toUInt32) (#[((((246 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 195)).toBits ^^^ z))) : UInt64 × Float), ((((1 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 0)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) ((0 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f2: {f2 ((821403297 : UInt32) ^^^ z.toUInt32) (#[] : Array (UInt64 × Float)) ((49289 : UInt16) ^^^ z.toUInt16)}"
  IO.println s!"f2: {f2 ((2908250538 : UInt32) ^^^ z.toUInt32) (#[((((4607182418800017408 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 48944503355402892)).toBits ^^^ z))) : UInt64 × Float), ((((2 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 0)).toBits ^^^ z))) : UInt64 × Float)] : Array (UInt64 × Float)) ((0 : UInt16) ^^^ z.toUInt16)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
