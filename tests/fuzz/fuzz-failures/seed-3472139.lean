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
@[noinline] def f0 (a0 : E) (a1 : Q) (a2 : USize) : Float :=
  let v0 : UInt32 := ((0.0 : Float)).toUInt32
  let v1 : U := ((U.pt ({ ({ (⟨(24360490824420943 : UInt64), (Float.ofNat 505), (23 : UInt8), (3 : Nat)⟩ : Pt) with a := (9221120237041090560 : UInt64) }) with n := ((let sh := (some ("😀 x" : String) : Option String); ((match sh with | some p => p.length | none => 3) : Nat) + ((match (sh <|> (some ("k\n\"" : String) : Option String)) with | some p => p.length | none => 4) : Nat))) })))
  ((Float.sin ((((#[(Float.ofBits 56374283616778087)] : Array Float)).foldl (· + ·) 0))) + ((hAppF (fun (lv : Float) => lv * ((Float.ofBits 4064953) * (Float.ofBits 9221120237041090560)) + (((105 : UInt8) % (0 : UInt8))).toFloat) (Float.sqrt (Float.ofNat 55)))))

@[noinline] def f1 (x : UInt64) (r : IO.Ref (List UInt64)) (cell : IO.Ref UInt64) (msg : String) (a0 : (Array UInt64)) (a1 : USize) : IO (List UInt64) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : UInt32 := (if ((if false then ((-7 : Int) + Int.ofNat ((142 : UInt8)).toNat) else (-0 : Int)) != ((((255 : UInt8)).toInt8).toInt)) then (5064023 : UInt32) else (((7 : UInt32) * (1366726518 : UInt32)) * ((Float32.ofBits 2103096747)).toBits))
    r.set (((acc).mergeSort (fun (lv lw : UInt64) => let m : UInt64 := ((((a0).map (fun (lv : UInt64) => (a0)[lv.toNat % ((a0).size + 1)]!)).foldl (· + ·) 0)) + 1; lv % m ≤ lw % m)))
    if ((if (((958 : Nat) == (709 : Nat))) then (if false then false else true) else (if false then true else false))) && i % 5 == 2 then throw (IO.userError msg)
    cell.modify (· + ((if (((([] : List UInt64))).map (fun (lv : UInt64) => (a0)[lv.toNat % ((a0).size + 1)]!)).any (· == ((hApp (hAdd3 i i) i))) then (1 : UInt64) else 0)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (a0 : SO) : (Nat × Nat) :=
  let v0 : UInt64 := ((((((#[(17952928264044159528 : UInt64), ((let lys := ((((#[(9218868437227405312 : UInt64), (45298232233731279 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => lv.toNat % 100)).filter (· % (((9218868437227405312 : UInt64)).toNat % 4 + 2) != 1)).toList; (lys.length + lys.foldl (· + ·) 0).toUInt64))] : Array UInt64))).filter (fun (lv : UInt64) => lv % ((9223372036854775808 : UInt64) ||| 1) != 0)).map (· * (9223372036854775808 : UInt64))).foldl (· + ·) (0 : UInt64))
  (((((((((#[(((787 : Nat), (1180591620717411303424 + 93 : Nat)) : Nat × Nat), (((611 : Nat), (704 : Nat)) : Nat × Nat), (((978 : Nat), (916 : Nat)) : Nat × Nat)] : Array (Nat × Nat))).push ((461 : Nat) + 9223372036854775808, (461 : Nat) % 3)))).push ((((#[] : Array Q)).size) + 9223372036854775808, (((#[] : Array Q)).size) % 3))))[((((let lys := (((((#[v0, v0] : Array UInt64))).map (fun (lv : UInt64) => lv.toNat % 100)).filter (· % ((((4607182418800017408 : UInt64) <<< v0)).toNat % 4 + 2) != 1)).toList; (lys.length + lys.foldl (· + ·) 0).toUInt64))) % 8).toNat]!)

partial def l3 (i : UInt64) (n : UInt64) (acc : Float) (a0 : UInt64) (a1 : UInt16) (a2 : UInt8) : Float :=
  if i < n then l3 (i + 1) n acc a0 a1 a2 else acc

@[noinline] def f3 (x : UInt64) (acc0 : Float) (a0 : UInt64) (a1 : UInt16) (a2 : UInt8) : Float := l3 0 (x % 12) acc0 a0 a1 a2

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {(f0 (⟨(1180591620717411303424 + 938 + z.toNat : Nat), ("a" : String), (291 + z.toNat : Nat)⟩ : E) (⟨((14824540 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((43 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((190657589806943 : USize) ^^^ z.toUSize)).toBits}"
  IO.println s!"f0: {(f0 (⟨(293 + z.toNat : Nat), ("😀 x" : String), (1180591620717411303424 + 546 + z.toNat : Nat)⟩ : E) (⟨((4139456043671080950 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 731)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ((255 : USize) ^^^ z.toUSize)).toBits}"
  IO.println s!"f0: {(f0 (⟨(163 + z.toNat : Nat), ("a" : String), (1180591620717411303424 + 915 + z.toNat : Nat)⟩ : E) (⟨((12016 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 171)).toBits ^^^ z)), ((178 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((13411 : USize) ^^^ z.toUSize)).toBits}"
  IO.println s!"f0: {(f0 (⟨(1180591620717411303424 + 867 + z.toNat : Nat), ("??/" : String), (1180591620717411303424 + 357 + z.toNat : Nat)⟩ : E) (⟨((235080164984 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 229)).toBits ^^^ z)), ((244 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ((153 : USize) ^^^ z.toUSize)).toBits}"
  IO.println s!"f0: {(f0 (⟨(213 + z.toNat : Nat), ("a" : String), (675 + z.toNat : Nat)⟩ : E) (⟨((65535 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 393)).toBits ^^^ z)), ((7 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ((14908077407339743407 : USize) ^^^ z.toUSize)).toBits}"
  IO.println s!"f0: {(f0 (⟨(928 + z.toNat : Nat), ("😀 x" : String), (1180591620717411303424 + 414 + z.toNat : Nat)⟩ : E) (⟨((177630934725280 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 3540109605)).toBits ^^^ z)), ((193 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ((213719004374937 : USize) ^^^ z.toUSize)).toBits}"
  IO.println s!"f0: {(f0 (⟨(488 + z.toNat : Nat), ("héllo" : String), (536 + z.toNat : Nat)⟩ : E) (⟨((255 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 843)).toBits ^^^ z)), ((7 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ((255 : USize) ^^^ z.toUSize)).toBits}"
  IO.println s!"f0: {(f0 (⟨(390 + z.toNat : Nat), ("😀 x" : String), (1180591620717411303424 + 336 + z.toNat : Nat)⟩ : E) (⟨((42100 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 231)).toBits ^^^ z)), ((35 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((62010264356640879 : USize) ^^^ z.toUSize)).toBits}"
  let r ← IO.mkRef ([((30320 : UInt64) ^^^ z), ((13120597073388449 : UInt64) ^^^ z), ((9218868437227405312 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((11087251433212766 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((51093414671238070 : UInt64) ^^^ z) r c "boom" (#[((646421164819 : UInt64) ^^^ z), ((28687 : UInt64) ^^^ z)] : Array UInt64) ((118 : USize) ^^^ z.toUSize)}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((9218868437227405312 : UInt64) ^^^ z), ((255 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((13373700712894578429 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((39996 : UInt64) ^^^ z) r c "boom" (#[] : Array UInt64) ((339046704 : USize) ^^^ z.toUSize)}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((3996821463 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((1034037600208 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((973640538319 : UInt64) ^^^ z) r c "boom" (#[((2487019428 : UInt64) ^^^ z)] : Array UInt64) ((895414 : USize) ^^^ z.toUSize)}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([] : List UInt64)
  let c ← IO.mkRef ((16204204846180218206 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((4294967295 : UInt64) ^^^ z) r c "boom" (#[] : Array UInt64) ((51766 : USize) ^^^ z.toUSize)}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((381681550501 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((7277410886357339617 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((4294967295 : UInt64) ^^^ z) r c "boom" (#[((52851 : UInt64) ^^^ z), ((117 : UInt64) ^^^ z)] : Array UInt64) ((43 : USize) ^^^ z.toUSize)}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((256 : UInt64) ^^^ z), ((65535 : UInt64) ^^^ z), ((4607182418800017408 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((38058 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((16227342225378174835 : UInt64) ^^^ z) r c "boom" (#[] : Array UInt64) ((13830554455654793216 : USize) ^^^ z.toUSize)}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((62511816345028 : UInt64) ^^^ z), ((4607182418800017408 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((7 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((1990087758 : UInt64) ^^^ z) r c "boom" (#[((255 : UInt64) ^^^ z), ((3720155290 : UInt64) ^^^ z), ((10595388 : UInt64) ^^^ z)] : Array UInt64) ((249 : USize) ^^^ z.toUSize)}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((66 : UInt64) ^^^ z), ((293671257 : UInt64) ^^^ z), ((9807881 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((40395294676556 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((2 : UInt64) ^^^ z) r c "boom" (#[((53813 : UInt64) ^^^ z), ((1 : UInt64) ^^^ z), ((13830554455654793216 : UInt64) ^^^ z)] : Array UInt64) ((4845873199050653696 : USize) ^^^ z.toUSize)}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  IO.println s!"f2: {f2 (⟨none, (21 + z.toNat : Nat)⟩ : SO)}"
  IO.println s!"f2: {f2 (⟨some (toString (1180591620717411303424 + 695 + z.toNat : Nat)), (756 + z.toNat : Nat)⟩ : SO)}"
  IO.println s!"f2: {f2 (⟨some (toString (358 + z.toNat : Nat)), (719 + z.toNat : Nat)⟩ : SO)}"
  IO.println s!"f2: {f2 (⟨some (toString (156 + z.toNat : Nat)), (171 + z.toNat : Nat)⟩ : SO)}"
  IO.println s!"f2: {f2 (⟨some (toString (857 + z.toNat : Nat)), (530 + z.toNat : Nat)⟩ : SO)}"
  IO.println s!"f2: {f2 (⟨none, (757 + z.toNat : Nat)⟩ : SO)}"
  IO.println s!"f2: {f2 (⟨some (toString (358 + z.toNat : Nat)), (841 + z.toNat : Nat)⟩ : SO)}"
  IO.println s!"f2: {f2 (⟨none, (1180591620717411303424 + 942 + z.toNat : Nat)⟩ : SO)}"
  IO.println s!"f3: {(f3 ((7 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 98)).toBits ^^^ z)) ((34535173226238415 : UInt64) ^^^ z) ((2 : UInt16) ^^^ z.toUInt16) ((119 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f3: {(f3 ((9221120237041090560 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 299)).toBits ^^^ z)) ((6352133622949050 : UInt64) ^^^ z) ((22105 : UInt16) ^^^ z.toUInt16) ((227 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f3: {(f3 ((15646597 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 627)).toBits ^^^ z)) ((12601801 : UInt64) ^^^ z) ((53633 : UInt16) ^^^ z.toUInt16) ((43 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f3: {(f3 ((92685255722012 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 794)).toBits ^^^ z)) ((130278162157 : UInt64) ^^^ z) ((2 : UInt16) ^^^ z.toUInt16) ((59 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f3: {(f3 ((256 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 98)).toBits ^^^ z)) ((609367672564 : UInt64) ^^^ z) ((9079 : UInt16) ^^^ z.toUInt16) ((21 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f3: {(f3 ((2 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 576)).toBits ^^^ z)) ((1033433308862 : UInt64) ^^^ z) ((59375 : UInt16) ^^^ z.toUInt16) ((70 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f3: {(f3 ((188 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 680)).toBits ^^^ z)) ((7 : UInt64) ^^^ z) ((337 : UInt16) ^^^ z.toUInt16) ((81 : UInt8) ^^^ z.toUInt8)).toBits}"
  IO.println s!"f3: {(f3 ((3661760 : UInt64) ^^^ z) (Float.ofBits (((Float.ofBits 57)).toBits ^^^ z)) ((9108456843044075874 : UInt64) ^^^ z) ((31494 : UInt16) ^^^ z.toUInt16) ((212 : UInt8) ^^^ z.toUInt8)).toBits}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
