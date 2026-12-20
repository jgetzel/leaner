-- decls: f0 f1 f2 f3 f4 hApp hAppF hFirst hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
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
@[noinline] def f0 (a0 : UInt64) (a1 : USize) : USize :=
  let v0 : Shape := ((Shape.circle (Float.ofBits 55417)))
  let v1 : Int8 := (((0 : UInt8)).toInt8 &&& ((((⟨(3.0e-2 : Float32), ((1 : UInt32)).toInt32, ((108 : UInt8)).toInt8, (1 : UInt16)⟩ : V)).s) ^^^ (Int8.ofInt (0 : Int))))
  let v2 : UInt8 := ((((3681168343 : USize)).toUInt8 * (if false then (57 : UInt8) else (210 : UInt8))) % (252 : UInt8))
  a1

@[noinline] def f1 (x : UInt64) (r : IO.Ref Bool) (cell : IO.Ref UInt64) (msg : String)  : IO Bool := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    r.modify fun acc => (((none : Option Q)).isSome)
    if ((((324 : Nat) == (((888 : Nat) % (1180591620717411303424 + 749 : Nat)))))) && i % 5 == 1 then throw (IO.userError msg)
    cell.modify (· + ((((match hvRunM (#[(7360137 : UInt64)] : Array UInt64) (9221120237041090560 : UInt64) i with | .ok (s, a) => a.push s | .error _ => #[])))[((((((#[(10909814014643513184 : UInt64)] : Array UInt64)).foldl (· + ·) 0))) % 8).toNat]!))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (x : UInt64) (r : IO.Ref (Except String (Option UInt64))) (cell : IO.Ref UInt64) (msg : String)  : IO (Except String (Option UInt64)) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    r.modify fun acc => ((let sh := ((let sh := (Except.ok (none : Option UInt64) : Except String (Option UInt64)); match sh with | .ok none => ((let sh := acc; match sh with | .ok none => acc | _ => sh)) | _ => sh)); match sh with | .ok none => ((let sh := acc; match sh with | .ok none => ((Except.error ("😀 x" : String) : Except String (Option UInt64))) | _ => sh)) | _ => sh))
    if (((f0 i (234266744289211 : USize)) <= ((255 : USize) &&& (1046190266790 : USize)))) && i % 5 == 4 then throw (IO.userError msg)
    cell.modify (· + i)
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

partial def l3 (i : UInt64) (n : UInt64) (acc : Int) (a0 : Float) : Int :=
  let v0 : UInt8 := (if (((65535 : UInt16) % (29872 : UInt16)) != (155 : UInt16)) then (((256 : UInt16)).toUInt8 + ((29658 : UInt16)).toUInt8) else (if ((4294967295 : UInt32) < (383774820 : UInt32)) then (80 : UInt8) else (170 : UInt8)))
  let v1 : Float := a0
  if i < n then l3 (i + 1) n ((((((if true then (#[] : Array Int) else (#[((4611686018427387903 : Int) + Int.ofNat ((0 : UInt8)).toNat)] : Array Int))).set! (i % 5).toNat (if true then acc else acc))).foldl (· * ·) 1)) a0 else acc

@[noinline] def f3 (x : UInt64) (acc0 : Int) (a0 : Float) : Int := l3 0 (x % 12) acc0 a0

@[noinline] def f4 (a0 : UInt16) (a1 : Int64) : String :=
  let v0 : UInt64 := ((if true then ((if ((([(10468953 : UInt64), (1271483372 : UInt64)] : List UInt64)).map (fun (lv : UInt64) => ((#[(5562448817690683691 : UInt64), (0 : UInt64)] : Array UInt64))[lv.toNat % (((#[(5562448817690683691 : UInt64), (0 : UInt64)] : Array UInt64)).size + 1)]!)).any (· == (256 : UInt64)) then (1 : UInt64) else 0)) else ((let lys := (([(65535 : UInt64), (4294967295 : UInt64), (4607182418800017408 : UInt64)] : List UInt64)).map (fun (lv : UInt64) => lv.toNat % 1000 + ((2 : UInt64)).toNat % 7); (lys.length + lys.foldl (· + ·) 0).toUInt64))) % ((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match ((if true then some ("😀 x" : String) else none : Option String)) with | some p => p.length | none => 5) : Nat)) ((((#[] : Array (UInt64 × Float))).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0)))))
  let v1 : Bool := (((if true then (3563358450 : UInt32) else (62590 : UInt32)) + ((1 : USize)).toUInt32) < ((98260897625361 : UInt64)).toUInt32)
  let v2 : Q := ((match hvRunQ (⟨(7435242 : UInt64), (Float.ofNat 118), (134 : UInt8), false⟩ : Q) ((hRun (hFnTab[((v0 &&& (106009259044 : UInt64))).toNat % 2]!) (v0 % (242118269353847 : UInt64)))) ((if (((((137 : UInt64) :: ([(32313371543603636 : UInt64), (75 : UInt64), (14605689 : UInt64)] : List UInt64)))).map (· + (((Array.zipWith (· * ·) (#[(9218868437227405312 : UInt64), (10259261 : UInt64)] : Array UInt64) (#[] : Array UInt64)).foldl (· ^^^ ·) 7)))).all (fun (lv : UInt64) => lv % 7 != 3) then (1 : UInt64) else 0)) with | .ok (_, q) => q | .error e => ⟨e.length.toUInt64, 0.5, 2, true⟩))
  let v3 : (Array Int64) := (((((if v1 then (#[((256 : UInt64)).toInt64] : Array Int64) else (#[((173 : UInt64)).toInt64, ((14299562624909356871 : UInt64)).toInt64] : Array Int64)) ++ (((#[((4845873199050653696 : UInt64)).toInt64, ((15690085 : UInt64)).toInt64, ((9221120237041090560 : UInt64)).toInt64] : Array Int64)).set! ((v0) % 8).toNat a1))) ++ (((((#[] : Array Int64)).set! ((v0) % 8).toNat a1)).push (((10101086 : UInt64)).toInt64 - a1))))
  (if v1 then (if ((Float.ofNat 792) < (1.0e10 : Float)) then (((some ("k\n\"" : String) : Option String)).getD ("a" : String)) else ((toString (398 : Nat)))) else ((match ((let sa := (Except.ok (63563334345694241 : UInt64) : Except String UInt64); (#[sa, (Except.ok (4607182418800017408 : UInt64) : Except String UInt64), sa])[((19246625112374429 : UInt64) % 4).toNat]?.getD sa)) with | .ok v => toString v | .error s => s)))

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {f0 ((10698206 : UInt64) ^^^ z) ((66259028105613307 : USize) ^^^ z.toUSize)}"
  IO.println s!"f0: {f0 ((15405 : UInt64) ^^^ z) ((928650847113 : USize) ^^^ z.toUSize)}"
  IO.println s!"f0: {f0 ((4455994484452541 : UInt64) ^^^ z) ((9223372036854775808 : USize) ^^^ z.toUSize)}"
  IO.println s!"f0: {f0 ((156975859260 : UInt64) ^^^ z) ((187 : USize) ^^^ z.toUSize)}"
  IO.println s!"f0: {f0 ((4845873199050653696 : UInt64) ^^^ z) ((7 : USize) ^^^ z.toUSize)}"
  IO.println s!"f0: {f0 ((7 : UInt64) ^^^ z) ((142210341870209 : USize) ^^^ z.toUSize)}"
  IO.println s!"f0: {f0 ((52320 : UInt64) ^^^ z) ((18442240474082181120 : USize) ^^^ z.toUSize)}"
  IO.println s!"f0: {f0 ((21348711004735387 : UInt64) ^^^ z) ((0 : USize) ^^^ z.toUSize)}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((169654348050 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((255 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((72714495955234 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((8326381 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((12474066 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((9221120237041090560 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((9218868437227405312 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((18446744073709551615 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((797801381449 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((4294967295 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((27901 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((9218868437227405312 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((13933692 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((65535 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((3236120 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((255 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.error ("héllo" : String) : Except String (Option UInt64))
  let c ← IO.mkRef ((11311 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((7 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.error ("a" : String) : Except String (Option UInt64))
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((0 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (none : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((59755256490350124 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((122048695348749 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (some ((64362099755558515 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((127256402963 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((154 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.error ("a" : String) : Except String (Option UInt64))
  let c ← IO.mkRef ((278931404294352 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((139 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (some ((1 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((5127188 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((255 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (some ((32737540376438567 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((477446455785 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((10 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (none : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((49436392286008810 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  IO.println s!"f3: {f3 ((9221120237041090560 : UInt64) ^^^ z) (2147483647 : Int) (Float.ofBits (((Float.ofNat 263)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((5184428 : UInt64) ^^^ z) (-3000000000 : Int) (Float.ofBits (((Float.ofNat 124)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((2 : UInt64) ^^^ z) ((9223372036854775807 : Int) + Int.ofNat (((185 : UInt8) ^^^ z.toUInt8)).toNat) (Float.ofBits (((Float.ofNat 396)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((3 : UInt64) ^^^ z) ((-1 : Int) + Int.ofNat (((230 : UInt8) ^^^ z.toUInt8)).toNat) (Float.ofBits (((Float.ofBits 1701918)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((252033138043459 : UInt64) ^^^ z) (-2147483647 : Int) (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((1570 : UInt64) ^^^ z) (-4611686018427387903 : Int) (Float.ofBits (((7.125 : Float)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((2851844823011247235 : UInt64) ^^^ z) (3000000000 : Int) (Float.ofBits (((Float.ofNat 776)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((9221120237041090560 : UInt64) ^^^ z) (-4611686018427387904 : Int) (Float.ofBits (((Float.ofNat 565)).toBits ^^^ z))}"
  IO.println s!"f4: {f4 ((65535 : UInt16) ^^^ z.toUInt16) (((129 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 ((74 : UInt16) ^^^ z.toUInt16) (((4294967295 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 ((0 : UInt16) ^^^ z.toUInt16) (((18446744073709551615 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 ((36798 : UInt16) ^^^ z.toUInt16) (((800986229291 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 ((58562 : UInt16) ^^^ z.toUInt16) (((4294967295 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 ((28338 : UInt16) ^^^ z.toUInt16) (((221272522717226 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 ((17153 : UInt16) ^^^ z.toUInt16) (((475141786547 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f4: {f4 ((26832 : UInt16) ^^^ z.toUInt16) (((7735683119127732363 : UInt64) ^^^ z)).toInt64}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
