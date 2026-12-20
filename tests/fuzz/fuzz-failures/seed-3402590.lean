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
@[noinline] def f0 (x : UInt64) (r : IO.Ref (Array E)) (cell : IO.Ref UInt64) (msg : String) (a0 : FloatArray) : IO (Array E) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : Int64 := ((Float.ofBits 3796545993)).toInt64
    let v1 : UInt8 := (if (((2 : UInt16)).toUInt8 <= (2 : UInt8)) then ((((match (U.txt ("k\n\"" : String) (442 : Nat)) with | .pt q => q | .txt _ n => ⟨1, 0.5, 2, n⟩ | .nil => ⟨0, 0.0, 0, 0⟩))).c) else (7 : UInt8))
    r.set ((((((#[] : Array E))).reverse)).swapIfInBounds ((((hApp (fun (lv : UInt64) => match (if true then (Except.ok (4845873199050653696 : UInt64) : Except String UInt64) else (Except.error ("" : String) : Except String UInt64)) with | .ok v => v + lv | .error s => s.length.toUInt64 * lv) (((((#[] : Array UInt64)).map (fun (lv : UInt64) => ((#[(7 : UInt64), (734291046546 : UInt64), (4845873199050653696 : UInt64)] : Array UInt64))[lv.toNat % (((#[(7 : UInt64), (734291046546 : UInt64), (4845873199050653696 : UInt64)] : Array UInt64)).size + 1)]!)).foldl (· + ·) 0))))) % 8).toNat ((i) % 8).toNat)
    if (((((some (952 : Nat) : Option Nat))).isSome)) && i % 5 == 1 then throw (IO.userError msg)
    cell.modify (· + i)
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (a0 : UInt8) (a1 : USize) (a2 : UInt16) : V :=
  let v0 : UInt8 := ((hSumB (((((((ByteArray.emptyWithCapacity 4).push (0 : UInt8)).push (192 : UInt8))).push a0)).push (a0 >>> a0)) (((if true then (⟨(404 : Nat), ("??/" : String), (1180591620717411303424 + 346 : Nat)⟩ : E) else (⟨(721 : Nat), ("k\n\"" : String), (727 : Nat)⟩ : E))).a) 0))
  (⟨(7.125 : Float32), ((2218714897 : UInt32)).toInt32, ((185 : UInt8)).toInt8, (1 : UInt16)⟩ : V)

@[noinline] def f2 (a0 : UInt64) (a1 : UInt64) : (Option UInt64) :=
  let v0 : Float32 := (if (((3.0e-2 : Float)).toUInt32 <= ((0 : UInt32) >>> (0 : UInt32))) then (Float32.ofBits 120815703) else (Float32.ofBits 4027))
  let v1 : ByteArray := (((((ByteArray.emptyWithCapacity 4).push (22 : UInt8)).push (182 : UInt8))).push (((25744 : UInt32)).toUInt16).toUInt8)
  let v2 : Nat := (((if (if true then false else false) then (((#[(⟨(111 : Nat), ("😀 x" : String), (974 : Nat)⟩ : E), (⟨(1180591620717411303424 + 937 : Nat), ("k\n\"" : String), (1180591620717411303424 + 647 : Nat)⟩ : E), (⟨(1180591620717411303424 + 464 : Nat), ("héllo" : String), (351 : Nat)⟩ : E)] : Array E)).back!) else ({ (⟨(448 : Nat), ("😀 x" : String), (789 : Nat)⟩ : E) with c := (862 : Nat) }))).a)
  ((hvFind ((#[(a0 + a0), (v0).toUInt64] : Array UInt64)) ((((⟨(38655 : UInt64), (Float.ofNat 216), (166 : UInt8), (951 : Nat)⟩ : Pt)).c)).toUInt64))

@[noinline] def f3 (a0 : UInt32) : (Array E) :=
  let v0 : (Option (Array UInt64)) := ((if ((((0 : UInt8)).toInt8).toFloat32 <= (Float32.ofBits 1)) then some ((#[(((13830554455654793216 : UInt64)).toInt64).toUInt64, (((((#[] : Array UInt64)).map (fun (lv : UInt64) => ((#[] : Array UInt64))[lv.toNat % (((#[] : Array UInt64)).size + 1)]!)).foldl (· + ·) 0))] : Array UInt64)) else none : Option (Array UInt64)))
  (#[(⟨(371 : Nat), ("a" : String), (1180591620717411303424 + 905 : Nat)⟩ : E), (⟨(30 : Nat), ("a" : String), (881 : Nat)⟩ : E)] : Array E)

@[noinline] def f4 (a0 : (Array Float)) (a1 : (Std.HashMap UInt64 UInt64)) : Bool :=
  let v0 : (Option Int) := (if (if (if true then false else true) then (if true then true else false) else ((240 : UInt32) == (7 : UInt32))) then (if (((7 : UInt16)).toInt16 == ((256 : UInt16)).toInt16) then ((none : Option Int)) else (if false then (none : Option Int) else (some (1000000007 : Int) : Option Int))) else ((none : Option Int)))
  let v1 : UInt16 := (2 : UInt16)
  let v2 : UInt8 := ((hSumB (((((ByteArray.emptyWithCapacity 4).push (218 : UInt8)).push (26 : UInt8))).push ((45311116452724054 : USize)).toUInt8) (if (((136 : UInt16)).toInt16 != ((178 : UInt16)).toInt16) then (((match (some ("a" : String) : Option String) with | some p => p.length | none => 7) : Nat)) else ((let sh := (some (#[(9223372036854775808 : UInt64), (2240692293136421464 : UInt64)] : Array UInt64) : Option (Array UInt64)); ((match sh with | some p => p.size | none => 3) : Nat) + ((match (sh <|> (some (#[(1 : UInt64)] : Array UInt64) : Option (Array UInt64))) with | some p => p.size | none => 4) : Nat)))) 0))
  let v3 : (Array Q) := ((((#[] : Array Q))).swapIfInBounds ((((((([(233536001645895 : UInt64), (65535 : UInt64), (285610466468 : UInt64)] : List UInt64)).map (· + (53053027234155 : UInt64))).filter (fun (lv : UInt64) => lv % 3 != 1)).foldl (· ^^^ ·) (5 : UInt64))) % 8).toNat ((((match (if true then (U.pt (⟨(5408147 : UInt64), (Float.ofNat 768), (255 : UInt8), (695 : Nat)⟩ : Pt)) else U.nil) with | .nil => (4607182418800017408 : UInt64) | .txt s n => s.length.toUInt64 + n.toUInt64 | .pt q => q.a + q.n.toUInt64))) % 8).toNat)
  (if ((((2 : UInt32)).toInt32 &&& ((0 : UInt32)).toInt32) != (((3867523476 : UInt32)).toInt32 * ((3280083344 : UInt32)).toInt32)) then ((if true then true else true) != ((54272 : UInt16) <= (230 : UInt16))) else false)

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef (#[(⟨(1180591620717411303424 + 701 + z.toNat : Nat), ("a" : String), (1180591620717411303424 + 102 + z.toNat : Nat)⟩ : E), (⟨(1180591620717411303424 + 223 + z.toNat : Nat), ("héllo" : String), (1180591620717411303424 + 978 + z.toNat : Nat)⟩ : E)] : Array E)
  let c ← IO.mkRef ((14386 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((0.0 : Float)).toBits ^^^ z))).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)))).toList.map E.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map E.show)} cell {← c.get}"
  let r ← IO.mkRef (#[] : Array E)
  let c ← IO.mkRef ((13800953393244820 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((50 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 6292530508079961000)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 777)).toBits ^^^ z)))).toList.map E.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map E.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨(380 + z.toNat : Nat), ("a" : String), (1180591620717411303424 + 646 + z.toNat : Nat)⟩ : E), (⟨(1180591620717411303424 + 667 + z.toNat : Nat), ("héllo" : String), (1180591620717411303424 + 805 + z.toNat : Nat)⟩ : E), (⟨(1180591620717411303424 + 536 + z.toNat : Nat), ("" : String), (1180591620717411303424 + 232 + z.toNat : Nat)⟩ : E)] : Array E)
  let c ← IO.mkRef ((1619196305 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((375220968197 : UInt64) ^^^ z) r c "boom" (FloatArray.emptyWithCapacity 4)).toList.map E.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map E.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨(979 + z.toNat : Nat), ("" : String), (1180591620717411303424 + 548 + z.toNat : Nat)⟩ : E), (⟨(1180591620717411303424 + 455 + z.toNat : Nat), ("a" : String), (1180591620717411303424 + 807 + z.toNat : Nat)⟩ : E)] : Array E)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((7 : UInt64) ^^^ z) r c "boom" ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 0)).toBits ^^^ z))).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 313)).toBits ^^^ z)))).toList.map E.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map E.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨(823 + z.toNat : Nat), ("héllo" : String), (15 + z.toNat : Nat)⟩ : E), (⟨(1180591620717411303424 + 314 + z.toNat : Nat), ("??/" : String), (947 + z.toNat : Nat)⟩ : E)] : Array E)
  let c ← IO.mkRef ((71 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 666)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 18442240474082181120)).toBits ^^^ z)))).toList.map E.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map E.show)} cell {← c.get}"
  let r ← IO.mkRef (#[] : Array E)
  let c ← IO.mkRef ((27744853919565542 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((3197196907 : UInt64) ^^^ z) r c "boom" ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((0.0 : Float)).toBits ^^^ z)))).toList.map E.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map E.show)} cell {← c.get}"
  let r ← IO.mkRef (#[] : Array E)
  let c ← IO.mkRef ((1965458580 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((16 : UInt64) ^^^ z) r c "boom" (FloatArray.emptyWithCapacity 4)).toList.map E.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map E.show)} cell {← c.get}"
  let r ← IO.mkRef (#[(⟨(1180591620717411303424 + 509 + z.toNat : Nat), ("k\n\"" : String), (1180591620717411303424 + 708 + z.toNat : Nat)⟩ : E), (⟨(1180591620717411303424 + 687 + z.toNat : Nat), ("" : String), (1180591620717411303424 + 956 + z.toNat : Nat)⟩ : E), (⟨(671 + z.toNat : Nat), ("" : String), (45 + z.toNat : Nat)⟩ : E)] : Array E)
  let c ← IO.mkRef ((3 : UInt64) ^^^ z)
  try IO.println s!"f0: {((← f0 ((12696398 : UInt64) ^^^ z) r c "boom" ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 851)).toBits ^^^ z)))).toList.map E.show)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {((← r.get).toList.map E.show)} cell {← c.get}"
  IO.println s!"f1: {(f1 ((145 : UInt8) ^^^ z.toUInt8) ((0 : USize) ^^^ z.toUSize) ((3 : UInt16) ^^^ z.toUInt16)).show}"
  IO.println s!"f1: {(f1 ((176 : UInt8) ^^^ z.toUInt8) ((855568623124 : USize) ^^^ z.toUSize) ((0 : UInt16) ^^^ z.toUInt16)).show}"
  IO.println s!"f1: {(f1 ((0 : UInt8) ^^^ z.toUInt8) ((255 : USize) ^^^ z.toUSize) ((0 : UInt16) ^^^ z.toUInt16)).show}"
  IO.println s!"f1: {(f1 ((249 : UInt8) ^^^ z.toUInt8) ((331334385725 : USize) ^^^ z.toUSize) ((10306 : UInt16) ^^^ z.toUInt16)).show}"
  IO.println s!"f1: {(f1 ((254 : UInt8) ^^^ z.toUInt8) ((9223372036854775808 : USize) ^^^ z.toUSize) ((39153 : UInt16) ^^^ z.toUInt16)).show}"
  IO.println s!"f1: {(f1 ((0 : UInt8) ^^^ z.toUInt8) ((9218868437227405312 : USize) ^^^ z.toUSize) ((256 : UInt16) ^^^ z.toUInt16)).show}"
  IO.println s!"f1: {(f1 ((159 : UInt8) ^^^ z.toUInt8) ((1716702764 : USize) ^^^ z.toUSize) ((54869 : UInt16) ^^^ z.toUInt16)).show}"
  IO.println s!"f1: {(f1 ((0 : UInt8) ^^^ z.toUInt8) ((9218868437227405312 : USize) ^^^ z.toUSize) ((255 : UInt16) ^^^ z.toUInt16)).show}"
  IO.println s!"f2: {f2 ((668069098558 : UInt64) ^^^ z) ((39621808208278208 : UInt64) ^^^ z)}"
  IO.println s!"f2: {f2 ((6224692521615259389 : UInt64) ^^^ z) ((1036297658228 : UInt64) ^^^ z)}"
  IO.println s!"f2: {f2 ((0 : UInt64) ^^^ z) ((18446744073709551615 : UInt64) ^^^ z)}"
  IO.println s!"f2: {f2 ((18446744073709551615 : UInt64) ^^^ z) ((225495503640681 : UInt64) ^^^ z)}"
  IO.println s!"f2: {f2 ((122 : UInt64) ^^^ z) ((27259412914280644 : UInt64) ^^^ z)}"
  IO.println s!"f2: {f2 ((9218868437227405312 : UInt64) ^^^ z) ((18442240474082181120 : UInt64) ^^^ z)}"
  IO.println s!"f2: {f2 ((12583023713109121472 : UInt64) ^^^ z) ((3 : UInt64) ^^^ z)}"
  IO.println s!"f2: {f2 ((65535 : UInt64) ^^^ z) ((47652 : UInt64) ^^^ z)}"
  IO.println s!"f3: {((f3 ((0 : UInt32) ^^^ z.toUInt32)).toList.map E.show)}"
  IO.println s!"f3: {((f3 ((2204873871 : UInt32) ^^^ z.toUInt32)).toList.map E.show)}"
  IO.println s!"f3: {((f3 ((256 : UInt32) ^^^ z.toUInt32)).toList.map E.show)}"
  IO.println s!"f3: {((f3 ((124077380 : UInt32) ^^^ z.toUInt32)).toList.map E.show)}"
  IO.println s!"f3: {((f3 ((12639524 : UInt32) ^^^ z.toUInt32)).toList.map E.show)}"
  IO.println s!"f3: {((f3 ((143 : UInt32) ^^^ z.toUInt32)).toList.map E.show)}"
  IO.println s!"f3: {((f3 ((1 : UInt32) ^^^ z.toUInt32)).toList.map E.show)}"
  IO.println s!"f3: {((f3 ((16033 : UInt32) ^^^ z.toUInt32)).toList.map E.show)}"
  IO.println s!"f4: {f4 (#[(Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 418047960959)).toBits ^^^ z))] : Array Float) (({} : Std.HashMap UInt64 UInt64).insert ((9218868437227405312 : UInt64) ^^^ z) ((612565940866 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (#[(Float.ofBits (((Float.ofBits 948214266940)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 178)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 925)).toBits ^^^ z))] : Array Float) ((({} : Std.HashMap UInt64 UInt64).insert ((2 : UInt64) ^^^ z) ((5722967 : UInt64) ^^^ z)).insert ((1735572314 : UInt64) ^^^ z) ((215 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (#[(Float.ofBits (((0.0 : Float)).toBits ^^^ z)), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 801)).toBits ^^^ z))] : Array Float) ((({} : Std.HashMap UInt64 UInt64).insert ((164 : UInt64) ^^^ z) ((256 : UInt64) ^^^ z)).insert ((677351753167 : UInt64) ^^^ z) ((12706 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (#[(Float.ofBits (((Float.ofBits 31502470071837341)).toBits ^^^ z)), (Float.ofBits (((7.125 : Float)).toBits ^^^ z))] : Array Float) (((({} : Std.HashMap UInt64 UInt64).insert ((2 : UInt64) ^^^ z) ((54093604840414773 : UInt64) ^^^ z)).insert ((407664243998 : UInt64) ^^^ z) ((111 : UInt64) ^^^ z)).insert ((4845873199050653696 : UInt64) ^^^ z) ((51086182572 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (#[(Float.ofBits (((Float.ofNat 764)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 346)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 381)).toBits ^^^ z))] : Array Float) ((({} : Std.HashMap UInt64 UInt64).insert ((4706 : UInt64) ^^^ z) ((20568224367981 : UInt64) ^^^ z)).insert ((15624271 : UInt64) ^^^ z) ((8485011109589816756 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (#[(Float.ofBits (((Float.ofNat 957)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 256)).toBits ^^^ z))] : Array Float) ({} : Std.HashMap UInt64 UInt64)}"
  IO.println s!"f4: {f4 (#[] : Array Float) ((({} : Std.HashMap UInt64 UInt64).insert ((576346549023 : UInt64) ^^^ z) ((472203965970 : UInt64) ^^^ z)).insert ((65535 : UInt64) ^^^ z) ((14807419080875668432 : UInt64) ^^^ z))}"
  IO.println s!"f4: {f4 (#[] : Array Float) ({} : Std.HashMap UInt64 UInt64)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
