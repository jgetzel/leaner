-- decls: s325046f0 s325046f1 s325046f2 s325046f3 s325046f4 hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN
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
@[noinline] def s325046f0 (a0 : UInt64) : Int16 :=
  let v0 : Float32 := (Float32.ofNat 486)
  let v1 : FloatArray := (((((FloatArray.emptyWithCapacity 4).push (if false then (0.0 : Float) else (1.0e10 : Float))))).push (Float.ofBits ((if ((([] : List UInt64)).map (· + (255 : UInt64))).all (fun (lv : UInt64) => lv % 7 != 3) then (1 : UInt64) else 0))))
  let v2 : Int := (min (7 : Int) ((Int.fdiv (-3000000000 : Int) ((2147483648 : Int) + Int.ofNat ((0 : UInt8)).toNat)) + ((((23207 : UInt16)).toInt16).toInt)))
  ((Float32.abs ((0 : UInt32)).toFloat32)).toInt16

@[noinline] def s325046f1 (x : UInt64) (r : IO.Ref UInt16) (cell : IO.Ref UInt64) (msg : String)  : IO UInt16 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : Int32 := ((if (i == i) then (586082219 : UInt32) else ((909859108 : UInt32) &&& (9387037 : UInt32)))).toInt32
    let v1 : UInt64 := i
    r.set ((s325046f0 ((match hvRunM (#[] : Array UInt64) (9221120237041090560 : UInt64) (436227899139 : UInt64) with | .ok (s, a) => s + (a.push 1).size.toUInt64 | .error e => e.length.toUInt64)))).toUInt16
    if (((if true then (255 : UInt32) else (3123420992 : UInt32)) == (2435130706 : UInt32))) && i % 5 == 3 then throw (IO.userError msg)
    cell.modify (· + (((([] : List UInt64)).foldl (· + ·) 0)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def s325046f2 (x : UInt64) (r : IO.Ref (Option (Array UInt64))) (cell : IO.Ref UInt64) (msg : String) (a0 : Bool) : IO (Option (Array UInt64)) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + ((((Array.zipWith (· * ·) (#[(245997702534537 : UInt64)] : Array UInt64) (#[(2090728549 : UInt64)] : Array UInt64)).foldl (· ^^^ ·) 7)) <<< ((hApp (fun (lv : UInt64) => lv * (2 : UInt64) + (3 : UInt64)) (48100963348916952 : UInt64)))))
    if (a0) && i % 5 == 5 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : Bool := ((if a0 then (-((2831817408 : UInt32)).toInt32) else (((255 : UInt32)).toInt32 ^^^ ((68 : UInt32)).toInt32)) == ((((4294967295 : UInt32)).toInt32 * ((0 : UInt32)).toInt32) + ((150 : UInt32)).toInt32))
    let v1 : UInt64 := ((let sh := (if (((23792 : UInt16)).toInt16 != ((0 : UInt16)).toInt16) then ({ (⟨(none : Option UInt64), (Except.ok (2288706063 : UInt64) : Except String UInt64), (247495814977217 : UInt64)⟩ : HS) with o := some ((⟨(none : Option UInt64), (Except.ok (2288706063 : UInt64) : Except String UInt64), (247495814977217 : UInt64)⟩ : HS).k + i) }) else ({ (⟨(none : Option UInt64), (Except.error ("??/" : String) : Except String UInt64), (11607508 : UInt64)⟩ : HS) with o := some ((⟨(none : Option UInt64), (Except.error ("??/" : String) : Except String UInt64), (11607508 : UInt64)⟩ : HS).k + i) })); sh.o.getD sh.k + (match sh.e with | .ok v => v | .error s => s.length.toUInt64)))
    r.set (if v0 then ((let sa := ((some (#[(255 : UInt64)] : Array UInt64) : Option (Array UInt64))); let sb := ((acc <|> acc)); (#[sa, sb, sa])[(((((#[(946073440 : UInt64), (9218868437227405312 : UInt64), (1606796041 : UInt64)] : Array UInt64)).foldl (· + ·) 0)) % 4).toNat]?.getD sb)) else acc)
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

-- user
import FuzzLib
set_option linter.unusedVariables false
@[noinline] def s325046f3 (a0 : Int8) (a1 : Float) (a2 : (Std.HashMap UInt64 UInt64)) : (Array (Nat × Nat)) :=
  let v0 : (UInt64 × Float) := (if (a0 < ((16 : UInt8)).toInt8) then (if (((12576942369886689437 : UInt64)).toInt64 <= ((18442240474082181120 : UInt64)).toInt64) then ((((3 : UInt64), (Float.ofNat 99)) : UInt64 × Float)) else (((#[] : Array (UInt64 × Float)))[(((2545821203166901131 : UInt64)) % 8).toNat]!)) else (((((((#[(⟨(17292455259348 : UInt64), (2.5 : Float), (220 : UInt8), false⟩ : Q)] : Array Q)).foldl (fun (s : UInt64) (q : Q) => s + q.a) 0)), (Float.ofBits (55389597587464308 : UInt64))) : UInt64 × Float)))
  ((let sh := (((#[(((178 : Nat), (17 : Nat)) : Nat × Nat), (((803 : Nat), (1180591620717411303424 + 148 : Nat)) : Nat × Nat), (((741 : Nat), (867 : Nat)) : Nat × Nat)] : Array (Nat × Nat))).reverse); if sh.size ≤ 8 then (sh.set! ((((hApp (fun (lv : UInt64) => match ((Except.ok (13830554455654793216 : UInt64) : Except String UInt64)) with | .ok v => v + lv | .error s => s.length.toUInt64 * lv) (if true then (225589330413328 : UInt64) else (9223372036854775808 : UInt64))))) % 8).toNat (((((let sh := (none : Option String); ((match sh with | some p => p.length | none => 3) : Nat) + ((match (sh <|> (some ("a" : String) : Option String)) with | some p => p.length | none => 4) : Nat))), (((-0 : Int) + Int.ofNat ((3 : UInt8)).toNat).toNat)) : Nat × Nat))).pop ++ sh else sh.pop))

@[noinline] def s325046f4 (x : UInt64) (r : IO.Ref (Option Nat)) (cell : IO.Ref UInt64) (msg : String) (a0 : U) : IO (Option Nat) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (((hIdN 1 hApp) (hAdd3 ((((([(14443845890212987172 : UInt64)] : List UInt64)).map (fun (lv : UInt64) => ((#[(12304811199258826 : UInt64)] : Array UInt64))[lv.toNat % (((#[(12304811199258826 : UInt64)] : Array UInt64)).size + 1)]!)).foldl (· + ·) (0 : UInt64))) 2) i + hIdN 2 (hAdd3 (if true then i else (39516 : UInt64))) 4 i)))
    if (((((let pr := hIdN 1 ((some ("k\n\"" : String) : Option String), (915 : Nat)); ((match pr.1 with | some p => p.length | none => 2) : Nat) + pr.2)) == (((#[(((42 : UInt64), (7.125 : Float)) : UInt64 × Float)] : Array (UInt64 × Float))).size)))) && i % 5 == 2 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : UInt32 := (if ((((105 : UInt8)).toInt8).toFloat32 < ((Float32.ofNat 302) * (2.5 : Float32))) then (if true then (55 : UInt32) else (2580913603 : UInt32)) else (4186997458 : UInt32))
    let v1 : Int8 := (((((141 : UInt8)).toInt8 >>> ((20 : UInt8)).toInt8) % (((109 : UInt8)).toInt8 &&& ((0 : UInt8)).toInt8)) / ((247 : UInt8)).toInt8)
    r.set acc
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

def run325046 (z : UInt64) : IO Unit := do
  IO.println s!"s325046f0: {s325046f0 ((9223372036854775808 : UInt64) ^^^ z)}"
  IO.println s!"s325046f0: {s325046f0 ((217 : UInt64) ^^^ z)}"
  IO.println s!"s325046f0: {s325046f0 ((3023814969 : UInt64) ^^^ z)}"
  IO.println s!"s325046f0: {s325046f0 ((9223372036854775808 : UInt64) ^^^ z)}"
  IO.println s!"s325046f0: {s325046f0 ((51619 : UInt64) ^^^ z)}"
  IO.println s!"s325046f0: {s325046f0 ((117 : UInt64) ^^^ z)}"
  IO.println s!"s325046f0: {s325046f0 ((25047 : UInt64) ^^^ z)}"
  IO.println s!"s325046f0: {s325046f0 ((13019955292359736878 : UInt64) ^^^ z)}"
  let r ← IO.mkRef ((38135 : UInt16) ^^^ z.toUInt16)
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"s325046f1: {← s325046f1 ((7 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s325046f1: caught {e}"
  IO.println s!"s325046f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((65535 : UInt16) ^^^ z.toUInt16)
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"s325046f1: {← s325046f1 ((446814 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s325046f1: caught {e}"
  IO.println s!"s325046f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((0 : UInt16) ^^^ z.toUInt16)
  let c ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  try IO.println s!"s325046f1: {← s325046f1 ((3544303243 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s325046f1: caught {e}"
  IO.println s!"s325046f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((48372 : UInt16) ^^^ z.toUInt16)
  let c ← IO.mkRef ((1434293424104432 : UInt64) ^^^ z)
  try IO.println s!"s325046f1: {← s325046f1 ((80522870929517 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s325046f1: caught {e}"
  IO.println s!"s325046f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((29340 : UInt16) ^^^ z.toUInt16)
  let c ← IO.mkRef ((381769196675 : UInt64) ^^^ z)
  try IO.println s!"s325046f1: {← s325046f1 ((69419730127464771 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s325046f1: caught {e}"
  IO.println s!"s325046f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((32977 : UInt16) ^^^ z.toUInt16)
  let c ← IO.mkRef ((15207452 : UInt64) ^^^ z)
  try IO.println s!"s325046f1: {← s325046f1 ((3257230871446461 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s325046f1: caught {e}"
  IO.println s!"s325046f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((0 : UInt16) ^^^ z.toUInt16)
  let c ← IO.mkRef ((2397339784 : UInt64) ^^^ z)
  try IO.println s!"s325046f1: {← s325046f1 ((13830554455654793216 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s325046f1: caught {e}"
  IO.println s!"s325046f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((7 : UInt16) ^^^ z.toUInt16)
  let c ← IO.mkRef ((65319 : UInt64) ^^^ z)
  try IO.println s!"s325046f1: {← s325046f1 ((1 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"s325046f1: caught {e}"
  IO.println s!"s325046f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (none : Option (Array UInt64))
  let c ← IO.mkRef ((12980851 : UInt64) ^^^ z)
  try IO.println s!"s325046f2: {← s325046f2 ((16361 : UInt64) ^^^ z) r c "boom" (false != (z == 7))}"
  catch e => IO.println s!"s325046f2: caught {e}"
  IO.println s!"s325046f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (none : Option (Array UInt64))
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"s325046f2: {← s325046f2 ((66404273288181524 : UInt64) ^^^ z) r c "boom" (false != (z == 7))}"
  catch e => IO.println s!"s325046f2: caught {e}"
  IO.println s!"s325046f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((184247787618130 : UInt64) ^^^ z)
  try IO.println s!"s325046f2: {← s325046f2 ((256 : UInt64) ^^^ z) r c "boom" (true != (z == 7))}"
  catch e => IO.println s!"s325046f2: caught {e}"
  IO.println s!"s325046f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[((18446744073709551615 : UInt64) ^^^ z), ((255 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((3412118713 : UInt64) ^^^ z)
  try IO.println s!"s325046f2: {← s325046f2 ((3590291082505 : UInt64) ^^^ z) r c "boom" (true != (z == 7))}"
  catch e => IO.println s!"s325046f2: caught {e}"
  IO.println s!"s325046f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[((537227045972936597 : UInt64) ^^^ z), ((12330150012190654427 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((8 : UInt64) ^^^ z)
  try IO.println s!"s325046f2: {← s325046f2 ((8096555 : UInt64) ^^^ z) r c "boom" (false != (z == 7))}"
  catch e => IO.println s!"s325046f2: caught {e}"
  IO.println s!"s325046f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[((855887579302 : UInt64) ^^^ z), ((15224943594441002016 : UInt64) ^^^ z), ((18 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((317481125 : UInt64) ^^^ z)
  try IO.println s!"s325046f2: {← s325046f2 ((189 : UInt64) ^^^ z) r c "boom" (true != (z == 7))}"
  catch e => IO.println s!"s325046f2: caught {e}"
  IO.println s!"s325046f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[((17014202747523016278 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((14492655089504673102 : UInt64) ^^^ z)
  try IO.println s!"s325046f2: {← s325046f2 ((7774504 : UInt64) ^^^ z) r c "boom" (true != (z == 7))}"
  catch e => IO.println s!"s325046f2: caught {e}"
  IO.println s!"s325046f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((358423138900 : UInt64) ^^^ z)
  try IO.println s!"s325046f2: {← s325046f2 ((3671670 : UInt64) ^^^ z) r c "boom" (false != (z == 7))}"
  catch e => IO.println s!"s325046f2: caught {e}"
  IO.println s!"s325046f2: ref {← r.get} cell {← c.get}"
  IO.println s!"s325046f3: {s325046f3 (((72 : UInt8) ^^^ z.toUInt8)).toInt8 (Float.ofBits (((Float.ofNat 789)).toBits ^^^ z)) ({} : Std.HashMap UInt64 UInt64)}"
  IO.println s!"s325046f3: {s325046f3 (((209 : UInt8) ^^^ z.toUInt8)).toInt8 (Float.ofBits (((2.5 : Float)).toBits ^^^ z)) (((({} : Std.HashMap UInt64 UInt64).insert ((9316820 : UInt64) ^^^ z) ((32244 : UInt64) ^^^ z)).insert ((0 : UInt64) ^^^ z) ((18446744073709551615 : UInt64) ^^^ z)).insert ((18446744073709551615 : UInt64) ^^^ z) ((1427554413 : UInt64) ^^^ z))}"
  IO.println s!"s325046f3: {s325046f3 (((127 : UInt8) ^^^ z.toUInt8)).toInt8 (Float.ofBits (((Float.ofNat 959)).toBits ^^^ z)) ({} : Std.HashMap UInt64 UInt64)}"
  IO.println s!"s325046f3: {s325046f3 (((1 : UInt8) ^^^ z.toUInt8)).toInt8 (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)) (((({} : Std.HashMap UInt64 UInt64).insert ((961922491 : UInt64) ^^^ z) ((3 : UInt64) ^^^ z)).insert ((255 : UInt64) ^^^ z) ((256 : UInt64) ^^^ z)).insert ((478383458052 : UInt64) ^^^ z) ((48576957530388 : UInt64) ^^^ z))}"
  IO.println s!"s325046f3: {s325046f3 (((55 : UInt8) ^^^ z.toUInt8)).toInt8 (Float.ofBits (((Float.ofBits 4125240918)).toBits ^^^ z)) ({} : Std.HashMap UInt64 UInt64)}"
  IO.println s!"s325046f3: {s325046f3 (((158 : UInt8) ^^^ z.toUInt8)).toInt8 (Float.ofBits (((Float.ofNat 7)).toBits ^^^ z)) ({} : Std.HashMap UInt64 UInt64)}"
  IO.println s!"s325046f3: {s325046f3 (((255 : UInt8) ^^^ z.toUInt8)).toInt8 (Float.ofBits (((2.5 : Float)).toBits ^^^ z)) ({} : Std.HashMap UInt64 UInt64)}"
  IO.println s!"s325046f3: {s325046f3 (((79 : UInt8) ^^^ z.toUInt8)).toInt8 (Float.ofBits (((Float.ofNat 602)).toBits ^^^ z)) (({} : Std.HashMap UInt64 UInt64).insert ((782525740022 : UInt64) ^^^ z) ((3 : UInt64) ^^^ z))}"
  let r ← IO.mkRef (some (159 + z.toNat : Nat) : Option Nat)
  let c ← IO.mkRef ((1 : UInt64) ^^^ z)
  try IO.println s!"s325046f4: {← s325046f4 ((190959677874952 : UInt64) ^^^ z) r c "boom" (U.txt ("k\n\"" : String) (1180591620717411303424 + 879 + z.toNat : Nat))}"
  catch e => IO.println s!"s325046f4: caught {e}"
  IO.println s!"s325046f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (45 + z.toNat : Nat) : Option Nat)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"s325046f4: {← s325046f4 ((239921233268296 : UInt64) ^^^ z) r c "boom" (U.pt (⟨((47296 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (11 + z.toNat : Nat)⟩ : Pt))}"
  catch e => IO.println s!"s325046f4: caught {e}"
  IO.println s!"s325046f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (1180591620717411303424 + 972 + z.toNat : Nat) : Option Nat)
  let c ← IO.mkRef ((1556557 : UInt64) ^^^ z)
  try IO.println s!"s325046f4: {← s325046f4 ((4294967295 : UInt64) ^^^ z) r c "boom" (U.txt ("héllo" : String) (1180591620717411303424 + 450 + z.toNat : Nat))}"
  catch e => IO.println s!"s325046f4: caught {e}"
  IO.println s!"s325046f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (746 + z.toNat : Nat) : Option Nat)
  let c ← IO.mkRef ((852514890714489 : UInt64) ^^^ z)
  try IO.println s!"s325046f4: {← s325046f4 ((221482341269998 : UInt64) ^^^ z) r c "boom" (U.pt (⟨((154 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((51 : UInt8) ^^^ z.toUInt8), (667 + z.toNat : Nat)⟩ : Pt))}"
  catch e => IO.println s!"s325046f4: caught {e}"
  IO.println s!"s325046f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (none : Option Nat)
  let c ← IO.mkRef ((249952015545 : UInt64) ^^^ z)
  try IO.println s!"s325046f4: {← s325046f4 ((8301844504665239487 : UInt64) ^^^ z) r c "boom" (U.txt ("" : String) (692 + z.toNat : Nat))}"
  catch e => IO.println s!"s325046f4: caught {e}"
  IO.println s!"s325046f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (1180591620717411303424 + 178 + z.toNat : Nat) : Option Nat)
  let c ← IO.mkRef ((65535 : UInt64) ^^^ z)
  try IO.println s!"s325046f4: {← s325046f4 ((58313 : UInt64) ^^^ z) r c "boom" (U.txt ("k\n\"" : String) (1180591620717411303424 + 929 + z.toNat : Nat))}"
  catch e => IO.println s!"s325046f4: caught {e}"
  IO.println s!"s325046f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (946 + z.toNat : Nat) : Option Nat)
  let c ← IO.mkRef ((9221120237041090560 : UInt64) ^^^ z)
  try IO.println s!"s325046f4: {← s325046f4 ((17458794538841721320 : UInt64) ^^^ z) r c "boom" (U.txt ("k\n\"" : String) (586 + z.toNat : Nat))}"
  catch e => IO.println s!"s325046f4: caught {e}"
  IO.println s!"s325046f4: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (none : Option Nat)
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"s325046f4: {← s325046f4 ((95820262787123 : UInt64) ^^^ z) r c "boom" (U.txt ("" : String) (1180591620717411303424 + 399 + z.toNat : Nat))}"
  catch e => IO.println s!"s325046f4: caught {e}"
  IO.println s!"s325046f4: ref {← r.get} cell {← c.get}"

def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run325046 z
  let a ← liveBlocks
  run325046 z
  let b ← liveBlocks
  IO.println s!"s325046 leak {(b : Int) - a}"
