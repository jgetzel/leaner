-- decls: f0 f1 f2 f3 hApp hAppF hFirst hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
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
@[noinline] def f0 (x : UInt64) (r : IO.Ref Bool) (cell : IO.Ref UInt64) (msg : String) (a0 : Bool) (a1 : Float) : IO Bool := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    r.set ((((3 : UInt16)).toUSize <<< (178788266359031 : USize)) != (((match hvRunM (#[(674574332267 : UInt64), (9218868437227405312 : UInt64), (2593439816 : UInt64)] : Array UInt64) i i with | .ok (s, a) => s + (a.push 1).size.toUInt64 | .error e => e.length.toUInt64))).toUSize)
    if (((4294967295 : USize) != (if a0 then (140 : USize) else (256 : USize)))) && i % 5 == 4 then throw (IO.userError msg)
    cell.modify (· + (if ((-1000000007 : Int) < (2147483648 : Int)) then i else (if a0 then i else i)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (x : UInt64) (r : IO.Ref W) (cell : IO.Ref UInt64) (msg : String) (a0 : UInt8) (a1 : V) : IO W := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + i)
    if (((((none : Option String)).isSome) || (if false then true else true))) && i % 5 == 0 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : (Option Int) := ((some (min (max (-3000000000 : Int) (-7 : Int)) (((-3000000000 : Int) + Int.ofNat ((123 : UInt8)).toNat) + (3000000000 : Int))) : Option Int))
    r.set ((⟨(Int.ediv (-((-4611686018427387903 : Int) + Int.ofNat ((7 : UInt8)).toNat)) ((1 : Int).sign)), (((((#[] : Array (UInt64 × Float)))[((i) % 8).toNat]!)).1), (Int.ofNat (((((#[] : Array UInt64)).map (· + (18442240474082181120 : UInt64))).foldl (fun (lc : Nat) (lv : UInt64) => if lv % 2 == 0 then lc + 1 else lc) 0)))⟩ : W))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

partial def l2 (i : UInt64) (n : UInt64) (acc : Float32) (a0 : (Option Q)) (a1 : Float) (a2 : Int8) : Float32 :=
  let v0 : (Array UInt64) := (if (((45 : UInt8) * (213 : UInt8)) == ((2 : UInt8) ||| (0 : UInt8))) then (((((none : Option (Array UInt64))).map (fun (p : Array UInt64) => p.push 1))).getD ((#[i, (65535 : UInt64)] : Array UInt64))) else (if (((33140 : UInt16)).toInt16 == ((193 : UInt16)).toInt16) then ((match hvRunM (#[(7213353 : UInt64)] : Array UInt64) (18442240474082181120 : UInt64) i with | .ok (s, a) => a.push s | .error _ => #[])) else (#[(13830554455654793216 : UInt64)] : Array UInt64)))
  if i < n then l2 (i + 1) n ((-(-a1))).toFloat32 a0 a1 a2 else acc

@[noinline] def f2 (x : UInt64) (acc0 : Float32) (a0 : (Option Q)) (a1 : Float) (a2 : Int8) : Float32 := l2 0 (x % 12) acc0 a0 a1 a2

@[noinline] def f3 (x : UInt64) (r : IO.Ref (String × Nat)) (cell : IO.Ref UInt64) (msg : String) (a0 : Shape) : IO (String × Nat) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + ((if true then i else i) >>> (((Array.zipWith (· * ·) (#[(439489774312 : UInt64), (57373 : UInt64), (18446744073709551615 : UInt64)] : Array UInt64) (#[(17992836102285338 : UInt64), (94743397463 : UInt64)] : Array UInt64)).foldl (· ^^^ ·) 7))))
    if (true) && i % 5 == 5 then throw (IO.userError msg)
    r.modify fun acc => (((("abc"), ((Id.run (forIn (((#[(⟨(1180591620717411303424 + 982 : Nat), ("??/" : String), (412 : Nat)⟩ : E), (⟨(1180591620717411303424 + 947 : Nat), ("a" : String), (434 : Nat)⟩ : E), (⟨(389 : Nat), ("a" : String), (819 : Nat)⟩ : E)] : Array E)).swapIfInBounds ((i) % 8).toNat ((i) % 8).toNat) (0 : Nat) fun (p : E) (s : Nat) => pure (ForInStep.yield (s * 3 + p.a + p.s.length + p.c)))))) : String × Nat))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((9221120237041090560 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((13830554455654793216 : UInt64) ^^^ z) r c "boom" (true != (z == 7)) (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((65535 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" (true != (z == 7)) (Float.ofBits (((2.5 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((178754416012896 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((687422332412 : UInt64) ^^^ z) r c "boom" (true != (z == 7)) (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((33832325959818915 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((44903358785174842 : UInt64) ^^^ z) r c "boom" (true != (z == 7)) (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((3 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((1 : UInt64) ^^^ z) r c "boom" (true != (z == 7)) (Float.ofBits (((Float.ofNat 880)).toBits ^^^ z))}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((4294967295 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((11998346779479 : UInt64) ^^^ z) r c "boom" (false != (z == 7)) (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((342555719376 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" (false != (z == 7)) (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((9218868437227405312 : UInt64) ^^^ z) r c "boom" (false != (z == 7)) (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (⟨(9223372036854775807 : Int), ((61256186325231121 : UInt64) ^^^ z), (-2147483647 : Int)⟩ : W)
  let c ← IO.mkRef ((4294967295 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" ((8 : UInt8) ^^^ z.toUInt8) (⟨(Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)), (((3726888069 : UInt32) ^^^ z.toUInt32)).toInt32, (((0 : UInt8) ^^^ z.toUInt8)).toInt8, ((65535 : UInt16) ^^^ z.toUInt16)⟩ : V)).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((2147483648 : Int) + Int.ofNat (((255 : UInt8) ^^^ z.toUInt8)).toNat), ((206233687025987 : UInt64) ^^^ z), ((9223372036854775807 : Int) + Int.ofNat (((71 : UInt8) ^^^ z.toUInt8)).toNat)⟩ : W)
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((3501730 : UInt64) ^^^ z) r c "boom" ((182 : UInt8) ^^^ z.toUInt8) (⟨(Float32.ofBits (((Float32.ofNat 315)).toBits ^^^ z.toUInt32)), (((0 : UInt32) ^^^ z.toUInt32)).toInt32, (((52 : UInt8) ^^^ z.toUInt8)).toInt8, ((61906 : UInt16) ^^^ z.toUInt16)⟩ : V)).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(18446744073709551616 : Int), ((9221120237041090560 : UInt64) ^^^ z), (-1000000007 : Int)⟩ : W)
  let c ← IO.mkRef ((56971043798025 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((37959725882667222 : UInt64) ^^^ z) r c "boom" ((179 : UInt8) ^^^ z.toUInt8) (⟨(Float32.ofBits (((Float32.ofBits 6486)).toBits ^^^ z.toUInt32)), (((0 : UInt32) ^^^ z.toUInt32)).toInt32, (((0 : UInt8) ^^^ z.toUInt8)).toInt8, ((26 : UInt16) ^^^ z.toUInt16)⟩ : V)).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(-9223372036854775807 : Int), ((238243632546878 : UInt64) ^^^ z), (3000000000 : Int)⟩ : W)
  let c ← IO.mkRef ((3067190351876942060 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((9221120237041090560 : UInt64) ^^^ z) r c "boom" ((197 : UInt8) ^^^ z.toUInt8) (⟨(Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)), (((3173011088 : UInt32) ^^^ z.toUInt32)).toInt32, (((36 : UInt8) ^^^ z.toUInt8)).toInt8, ((17139 : UInt16) ^^^ z.toUInt16)⟩ : V)).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((-2147483647 : Int) + Int.ofNat (((3 : UInt8) ^^^ z.toUInt8)).toNat), ((9221120237041090560 : UInt64) ^^^ z), (9223372036854775808 : Int)⟩ : W)
  let c ← IO.mkRef ((893670540723 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((221920893075973 : UInt64) ^^^ z) r c "boom" ((156 : UInt8) ^^^ z.toUInt8) (⟨(Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32)), (((788249415 : UInt32) ^^^ z.toUInt32)).toInt32, (((0 : UInt8) ^^^ z.toUInt8)).toInt8, ((20197 : UInt16) ^^^ z.toUInt16)⟩ : V)).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(0 : Int), ((255 : UInt64) ^^^ z), (1 : Int)⟩ : W)
  let c ← IO.mkRef ((52838148797148540 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((3 : UInt64) ^^^ z) r c "boom" ((217 : UInt8) ^^^ z.toUInt8) (⟨(Float32.ofBits (((Float32.ofBits 49595)).toBits ^^^ z.toUInt32)), (((1 : UInt32) ^^^ z.toUInt32)).toInt32, (((223 : UInt8) ^^^ z.toUInt8)).toInt8, ((0 : UInt16) ^^^ z.toUInt16)⟩ : V)).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(1000000007 : Int), ((17053548012501839567 : UInt64) ^^^ z), ((-4611686018427387903 : Int) + Int.ofNat (((75 : UInt8) ^^^ z.toUInt8)).toNat)⟩ : W)
  let c ← IO.mkRef ((3502133905 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((190111507482 : UInt64) ^^^ z) r c "boom" ((0 : UInt8) ^^^ z.toUInt8) (⟨(Float32.ofBits (((Float32.ofNat 145)).toBits ^^^ z.toUInt32)), (((1141496202 : UInt32) ^^^ z.toUInt32)).toInt32, (((255 : UInt8) ^^^ z.toUInt8)).toInt8, ((0 : UInt16) ^^^ z.toUInt16)⟩ : V)).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨(-1 : Int), ((2 : UInt64) ^^^ z), ((7 : Int) + Int.ofNat (((255 : UInt8) ^^^ z.toUInt8)).toNat)⟩ : W)
  let c ← IO.mkRef ((29447612836456 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((22816 : UInt64) ^^^ z) r c "boom" ((171 : UInt8) ^^^ z.toUInt8) (⟨(Float32.ofBits (((Float32.ofNat 587)).toBits ^^^ z.toUInt32)), (((2667822251 : UInt32) ^^^ z.toUInt32)).toInt32, (((110 : UInt8) ^^^ z.toUInt8)).toInt8, ((63824 : UInt16) ^^^ z.toUInt16)⟩ : V)).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  IO.println s!"f2: {(f2 ((2085167991159394 : UInt64) ^^^ z) (Float32.ofBits (((Float32.ofBits 97)).toBits ^^^ z.toUInt32)) (some (⟨((4528306 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 18442240474082181120)).toBits ^^^ z)), ((114 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) : Option Q) (Float.ofBits (((Float.ofBits 7)).toBits ^^^ z)) (((43 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f2: {(f2 ((12127576628741251560 : UInt64) ^^^ z) (Float32.ofBits (((Float32.ofBits 2)).toBits ^^^ z.toUInt32)) (some (⟨((19367579878412638 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((184 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) : Option Q) (Float.ofBits (((Float.ofNat 25)).toBits ^^^ z)) (((93 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f2: {(f2 ((3032284665689793199 : UInt64) ^^^ z) (Float32.ofBits (((Float32.ofNat 98)).toBits ^^^ z.toUInt32)) (some (⟨((13830554455654793216 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 782)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) : Option Q) (Float.ofBits (((Float.ofBits 46372348591)).toBits ^^^ z)) (((38 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f2: {(f2 ((459195220349 : UInt64) ^^^ z) (Float32.ofBits (((Float32.ofBits 2948437553)).toBits ^^^ z.toUInt32)) (none : Option Q) (Float.ofBits (((Float.ofBits 154886637691375)).toBits ^^^ z)) (((2 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f2: {(f2 ((565075580 : UInt64) ^^^ z) (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)) (some (⟨((4845873199050653696 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) : Option Q) (Float.ofBits (((Float.ofBits 1)).toBits ^^^ z)) (((47 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f2: {(f2 ((2 : UInt64) ^^^ z) (Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32)) (some (⟨((2 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((47 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) : Option Q) (Float.ofBits (((0.0 : Float)).toBits ^^^ z)) (((115 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f2: {(f2 ((2 : UInt64) ^^^ z) (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32)) (some (⟨((3463293284 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((96 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) : Option Q) (Float.ofBits (((Float.ofBits 5986751)).toBits ^^^ z)) (((173 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  IO.println s!"f2: {(f2 ((3087611270 : UInt64) ^^^ z) (Float32.ofBits (((Float32.ofNat 743)).toBits ^^^ z.toUInt32)) (some (⟨((839954148 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((216 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) : Option Q) (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)) (((0 : UInt8) ^^^ z.toUInt8)).toInt8).toBits}"
  let r ← IO.mkRef ((("héllo" : String), (157 + z.toNat : Nat)) : String × Nat)
  let c ← IO.mkRef ((2967575249 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((9995702 : UInt64) ^^^ z) r c "boom" (Shape.rect ((1107301801 : UInt32) ^^^ z.toUInt32) ((13596187 : UInt32) ^^^ z.toUInt32) (1180591620717411303424 + 573 + z.toNat : Nat))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((("a" : String), (401 + z.toNat : Nat)) : String × Nat)
  let c ← IO.mkRef ((3 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((32769 : UInt64) ^^^ z) r c "boom" (Shape.rect ((3507603768 : UInt32) ^^^ z.toUInt32) ((358494912 : UInt32) ^^^ z.toUInt32) (478 + z.toNat : Nat))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((("a" : String), (566 + z.toNat : Nat)) : String × Nat)
  let c ← IO.mkRef ((255 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" (Shape.circle (Float.ofBits (((Float.ofBits 3940708597)).toBits ^^^ z)))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((("héllo" : String), (33 + z.toNat : Nat)) : String × Nat)
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((13830554455654793216 : UInt64) ^^^ z) r c "boom" (Shape.rect ((3 : UInt32) ^^^ z.toUInt32) ((255 : UInt32) ^^^ z.toUInt32) (693 + z.toNat : Nat))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((("k\n\"" : String), (36 + z.toNat : Nat)) : String × Nat)
  let c ← IO.mkRef ((53919063229731782 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((63734 : UInt64) ^^^ z) r c "boom" (Shape.rect ((3535907126 : UInt32) ^^^ z.toUInt32) ((4156809732 : UInt32) ^^^ z.toUInt32) (629 + z.toNat : Nat))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((("😀 x" : String), (346 + z.toNat : Nat)) : String × Nat)
  let c ← IO.mkRef ((794002 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((1515676 : UInt64) ^^^ z) r c "boom" (Shape.rect ((0 : UInt32) ^^^ z.toUInt32) ((255 : UInt32) ^^^ z.toUInt32) (442 + z.toNat : Nat))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((("??/" : String), (48 + z.toNat : Nat)) : String × Nat)
  let c ← IO.mkRef ((10 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((13850142 : UInt64) ^^^ z) r c "boom" (Shape.circle (Float.ofBits (((Float.ofNat 456)).toBits ^^^ z)))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((("" : String), (832 + z.toNat : Nat)) : String × Nat)
  let c ← IO.mkRef ((1 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((164782467639 : UInt64) ^^^ z) r c "boom" (Shape.rect ((0 : UInt32) ^^^ z.toUInt32) ((60385 : UInt32) ^^^ z.toUInt32) (175 + z.toNat : Nat))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
