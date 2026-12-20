-- decls: s7100633f0 s7100633f1 s7100633f2 s7100633f3 s7100633f4 hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN hjMk hjSum hjPick hjSkip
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
@[noinline] def hjMk (x : UInt64) : HNode :=
  if x % 3 == 0 then .back (.seq (.ch x) (.ch 1)) else if x % 3 == 1 then .seq (.ch x) (.back (.ch (x + 1))) else .ch x
def hjSum : HNode → UInt64
  | .ch c => c | .back n => hjSum n * 3 + 1 | .seq a b => hjSum a * 5 + hjSum b
@[noinline] def hjLeaf : HNode := .ch 7
@[noinline] def hjPick (e : @& HNode) (n : Nat) : HNode × Nat :=
  match e with | .back f => (f, n + 1) | .seq _ g => (g, n + 2) | _ => (hjLeaf, n)
@[noinline] def hjSkip (e : @& HNode) (n : Nat) : Nat := (hjPick e n).2 * 2
set_option linter.unusedVariables false
@[noinline] def s7100633f0 (x : UInt64) (r : IO.Ref FloatArray) (cell : IO.Ref UInt64) (msg : String)  : IO FloatArray := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    r.modify fun acc => (if (((35579 : UInt16) % (43238 : UInt16)) == (if true then (25141 : UInt16) else (0 : UInt16))) then acc else (((FloatArray.emptyWithCapacity 4).push (7.125 : Float))))
    if (true) && i % 5 == 4 then throw (IO.userError msg)
    cell.modify (· + i)
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

partial def s7100633l1 (i : UInt64) (n : UInt64) (acc : Int32) (a0 : UInt64) : Int32 :=
  if i < n then s7100633l1 (i + 1) n acc a0 else acc

@[noinline] def s7100633f1 (x : UInt64) (acc0 : Int32) (a0 : UInt64) : Int32 := s7100633l1 0 (x % 12) acc0 a0

partial def s7100633l2 (i : UInt64) (n : UInt64) (acc : (Array Float)) (a0 : UInt8) (a1 : (Array Q)) (a2 : HNode) : (Array Float) :=
  if i < n then s7100633l2 (i + 1) n acc a0 a1 a2 else acc

@[noinline] def s7100633f2 (x : UInt64) (acc0 : (Array Float)) (a0 : UInt8) (a1 : (Array Q)) (a2 : HNode) : (Array Float) := s7100633l2 0 (x % 12) acc0 a0 a1 a2

@[noinline] def s7100633f3 (a0 : UInt16) : Float :=
  let v0 : Float := (if (if true then false else ((Float.ofNat 354) <= (Float.ofBits 411810103871))) then (Float.ofNat 178) else (2.5 : Float))
  let v1 : Nat := ((((((((((#[] : Array Pt).push (⟨(3 : UInt64), (Float.ofBits 41359960550640449), (56 : UInt8), (934 : Nat)⟩ : Pt)).push (⟨(65734118359718265 : UInt64), (Float.ofBits 255), (63 : UInt8), (758 : Nat)⟩ : Pt)).push (⟨(9223372036854775808 : UInt64), (Float.ofNat 799), (32 : UInt8), (118 : Nat)⟩ : Pt))).push (⟨(2554401569 : UInt64), (Float.ofNat 504), (255 : UInt8), (595 : Nat)⟩ : Pt))).push ((match U.nil with | .pt q => q | .txt _ n => ⟨1, 0.5, 2, n⟩ | .nil => ⟨0, 0.0, 0, 0⟩)))).size)
  (((((#[(Float.ofNat 253)] : Array Float)).map (· * (((((((#[(Float.ofNat 904)] : Array Float)).set! (((0 : UInt64)) % 8).toNat v0)).map (· * (((#[(Float.ofBits 3), (Float.ofNat 866)] : Array Float))[(((987635559 : UInt64)) % 8).toNat]!))).filter (· < 1000)).foldl (· + ·) 0))).filter (· < 1000)).foldl (· + ·) 0)

@[noinline] def s7100633f4 (a0 : UInt8) (a1 : (Array SO)) : Float :=
  let v0 : Float32 := (1.0e10 : Float32)
  (((s7100633f1 (18442240474082181120 : UInt64) ((4294967295 : UInt32)).toInt32 (36008937870 : UInt64)) &&& ((0.0 : Float32)).toInt32)).toFloat

def run7100633 (z : UInt64) : IO Unit := do
  let r ← IO.mkRef (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((7.125 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 55)).toBits ^^^ z)))
  let c ← IO.mkRef ((144282909093342 : UInt64) ^^^ z)
  try IO.println s!"s7100633f0: {((← s7100633f0 ((16049891 : UInt64) ^^^ z) r c "boom" ).data.map Float.toBits)}"
  catch e => IO.println s!"s7100633f0: caught {e}"
  IO.println s!"s7100633f0: ref {((← r.get).data.map Float.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 177)).toBits ^^^ z)))
  let c ← IO.mkRef ((568317323660 : UInt64) ^^^ z)
  try IO.println s!"s7100633f0: {((← s7100633f0 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" ).data.map Float.toBits)}"
  catch e => IO.println s!"s7100633f0: caught {e}"
  IO.println s!"s7100633f0: ref {((← r.get).data.map Float.toBits)} cell {← c.get}"
  let r ← IO.mkRef (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 3738427592)).toBits ^^^ z))).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)))
  let c ← IO.mkRef ((47922703292419265 : UInt64) ^^^ z)
  try IO.println s!"s7100633f0: {((← s7100633f0 ((255 : UInt64) ^^^ z) r c "boom" ).data.map Float.toBits)}"
  catch e => IO.println s!"s7100633f0: caught {e}"
  IO.println s!"s7100633f0: ref {((← r.get).data.map Float.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 20372)).toBits ^^^ z))).push (Float.ofBits (((7.125 : Float)).toBits ^^^ z))).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)))
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"s7100633f0: {((← s7100633f0 ((256 : UInt64) ^^^ z) r c "boom" ).data.map Float.toBits)}"
  catch e => IO.println s!"s7100633f0: caught {e}"
  IO.println s!"s7100633f0: ref {((← r.get).data.map Float.toBits)} cell {← c.get}"
  let r ← IO.mkRef (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 7)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 66)).toBits ^^^ z)))
  let c ← IO.mkRef ((14679771 : UInt64) ^^^ z)
  try IO.println s!"s7100633f0: {((← s7100633f0 ((213 : UInt64) ^^^ z) r c "boom" ).data.map Float.toBits)}"
  catch e => IO.println s!"s7100633f0: caught {e}"
  IO.println s!"s7100633f0: ref {((← r.get).data.map Float.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 758)).toBits ^^^ z)))
  let c ← IO.mkRef ((21 : UInt64) ^^^ z)
  try IO.println s!"s7100633f0: {((← s7100633f0 ((322597768 : UInt64) ^^^ z) r c "boom" ).data.map Float.toBits)}"
  catch e => IO.println s!"s7100633f0: caught {e}"
  IO.println s!"s7100633f0: ref {((← r.get).data.map Float.toBits)} cell {← c.get}"
  let r ← IO.mkRef (FloatArray.emptyWithCapacity 4)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"s7100633f0: {((← s7100633f0 ((10663594 : UInt64) ^^^ z) r c "boom" ).data.map Float.toBits)}"
  catch e => IO.println s!"s7100633f0: caught {e}"
  IO.println s!"s7100633f0: ref {((← r.get).data.map Float.toBits)} cell {← c.get}"
  let r ← IO.mkRef (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 24)).toBits ^^^ z)))
  let c ← IO.mkRef ((33197242735051050 : UInt64) ^^^ z)
  try IO.println s!"s7100633f0: {((← s7100633f0 ((11017982 : UInt64) ^^^ z) r c "boom" ).data.map Float.toBits)}"
  catch e => IO.println s!"s7100633f0: caught {e}"
  IO.println s!"s7100633f0: ref {((← r.get).data.map Float.toBits)} cell {← c.get}"
  IO.println s!"s7100633f1: {s7100633f1 ((5477224638 : UInt64) ^^^ z) (((246 : UInt32) ^^^ z.toUInt32)).toInt32 ((8135205978950086 : UInt64) ^^^ z)}"
  IO.println s!"s7100633f1: {s7100633f1 ((1 : UInt64) ^^^ z) (((3867625429 : UInt32) ^^^ z.toUInt32)).toInt32 ((3416259 : UInt64) ^^^ z)}"
  IO.println s!"s7100633f1: {s7100633f1 ((198849227566253 : UInt64) ^^^ z) (((0 : UInt32) ^^^ z.toUInt32)).toInt32 ((14953332 : UInt64) ^^^ z)}"
  IO.println s!"s7100633f1: {s7100633f1 ((3 : UInt64) ^^^ z) (((2432675460 : UInt32) ^^^ z.toUInt32)).toInt32 ((246383760011415 : UInt64) ^^^ z)}"
  IO.println s!"s7100633f1: {s7100633f1 ((4294967295 : UInt64) ^^^ z) (((4215761301 : UInt32) ^^^ z.toUInt32)).toInt32 ((13830554455654793216 : UInt64) ^^^ z)}"
  IO.println s!"s7100633f1: {s7100633f1 ((11711259686840019831 : UInt64) ^^^ z) (((1940762765 : UInt32) ^^^ z.toUInt32)).toInt32 ((198188657734699 : UInt64) ^^^ z)}"
  IO.println s!"s7100633f1: {s7100633f1 ((17067611803708249106 : UInt64) ^^^ z) (((3893107351 : UInt32) ^^^ z.toUInt32)).toInt32 ((1 : UInt64) ^^^ z)}"
  IO.println s!"s7100633f1: {s7100633f1 ((255 : UInt64) ^^^ z) (((3279590915 : UInt32) ^^^ z.toUInt32)).toInt32 ((9221120237041090560 : UInt64) ^^^ z)}"
  IO.println s!"s7100633f2: {((s7100633f2 ((7 : UInt64) ^^^ z) (#[(Float.ofBits (((7.125 : Float)).toBits ^^^ z))] : Array Float) ((0 : UInt8) ^^^ z.toUInt8) (#[(⟨((255 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((3 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((255 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 188)).toBits ^^^ z)), ((120 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q) (hjMk ((480971 : UInt64) ^^^ z))).toList.map Float.toBits)}"
  IO.println s!"s7100633f2: {((s7100633f2 ((30278995314814283 : UInt64) ^^^ z) (#[(Float.ofBits (((2.5 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 238)).toBits ^^^ z))] : Array Float) ((24 : UInt8) ^^^ z.toUInt8) (#[(⟨((2136234843 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((120 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q), (⟨((336143205775 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 734)).toBits ^^^ z)), ((2 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((3 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 596)).toBits ^^^ z)), ((228 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q) (hjMk ((4845873199050653696 : UInt64) ^^^ z))).toList.map Float.toBits)}"
  IO.println s!"s7100633f2: {((s7100633f2 ((87 : UInt64) ^^^ z) (#[(Float.ofBits (((7.125 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 77)).toBits ^^^ z)), (Float.ofBits (((Float.ofBits 20451)).toBits ^^^ z))] : Array Float) ((255 : UInt8) ^^^ z.toUInt8) (#[(⟨((11 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((225 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q), (⟨((2 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 140)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((2709668514 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 65535)).toBits ^^^ z)), ((2 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q) (hjMk ((13028654959481224870 : UInt64) ^^^ z))).toList.map Float.toBits)}"
  IO.println s!"s7100633f2: {((s7100633f2 ((36714462504 : UInt64) ^^^ z) (#[(Float.ofBits (((Float.ofBits 18446744073709551615)).toBits ^^^ z))] : Array Float) ((224 : UInt8) ^^^ z.toUInt8) (#[] : Array Q) (hjMk ((2049185349 : UInt64) ^^^ z))).toList.map Float.toBits)}"
  IO.println s!"s7100633f2: {((s7100633f2 ((65535 : UInt64) ^^^ z) (#[(Float.ofBits (((Float.ofBits 256)).toBits ^^^ z))] : Array Float) ((1 : UInt8) ^^^ z.toUInt8) (#[(⟨((65535 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((190 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q) (hjMk ((3 : UInt64) ^^^ z))).toList.map Float.toBits)}"
  IO.println s!"s7100633f2: {((s7100633f2 ((255 : UInt64) ^^^ z) (#[(Float.ofBits (((2.5 : Float)).toBits ^^^ z))] : Array Float) ((118 : UInt8) ^^^ z.toUInt8) (#[(⟨((247677527109681 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((4294967295 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 557)).toBits ^^^ z)), ((1 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q), (⟨((2765287145 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 255)).toBits ^^^ z)), ((1 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q) (hjMk ((878919836 : UInt64) ^^^ z))).toList.map Float.toBits)}"
  IO.println s!"s7100633f2: {((s7100633f2 ((9202527 : UInt64) ^^^ z) (#[(Float.ofBits (((Float.ofNat 390)).toBits ^^^ z)), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))] : Array Float) ((11 : UInt8) ^^^ z.toUInt8) (#[(⟨((9218868437227405312 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((45841205777675334 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((22 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q) (hjMk ((10318126532816034044 : UInt64) ^^^ z))).toList.map Float.toBits)}"
  IO.println s!"s7100633f2: {((s7100633f2 ((18442240474082181120 : UInt64) ^^^ z) (#[] : Array Float) ((7 : UInt8) ^^^ z.toUInt8) (#[] : Array Q) (hjMk ((51555 : UInt64) ^^^ z))).toList.map Float.toBits)}"
  IO.println s!"s7100633f3: {(s7100633f3 ((65527 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"s7100633f3: {(s7100633f3 ((65535 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"s7100633f3: {(s7100633f3 ((205 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"s7100633f3: {(s7100633f3 ((50917 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"s7100633f3: {(s7100633f3 ((59166 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"s7100633f3: {(s7100633f3 ((91 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"s7100633f3: {(s7100633f3 ((0 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"s7100633f3: {(s7100633f3 ((57073 : UInt16) ^^^ z.toUInt16)).toBits}"
  IO.println s!"s7100633f4: {(s7100633f4 ((241 : UInt8) ^^^ z.toUInt8) (#[] : Array SO)).toBits}"
  IO.println s!"s7100633f4: {(s7100633f4 ((252 : UInt8) ^^^ z.toUInt8) (#[(⟨some (toString (1180591620717411303424 + 247 + z.toNat : Nat)), (139 + z.toNat : Nat)⟩ : SO), (⟨some (toString (1180591620717411303424 + 366 + z.toNat : Nat)), (1180591620717411303424 + 195 + z.toNat : Nat)⟩ : SO), (⟨some (toString (18 + z.toNat : Nat)), (186 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  IO.println s!"s7100633f4: {(s7100633f4 ((229 : UInt8) ^^^ z.toUInt8) (#[(⟨some (toString (146 + z.toNat : Nat)), (806 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  IO.println s!"s7100633f4: {(s7100633f4 ((206 : UInt8) ^^^ z.toUInt8) (#[(⟨some (toString (371 + z.toNat : Nat)), (24 + z.toNat : Nat)⟩ : SO), (⟨none, (1180591620717411303424 + 99 + z.toNat : Nat)⟩ : SO), (⟨some (toString (181 + z.toNat : Nat)), (1180591620717411303424 + 393 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  IO.println s!"s7100633f4: {(s7100633f4 ((0 : UInt8) ^^^ z.toUInt8) (#[(⟨none, (805 + z.toNat : Nat)⟩ : SO), (⟨none, (112 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  IO.println s!"s7100633f4: {(s7100633f4 ((232 : UInt8) ^^^ z.toUInt8) (#[(⟨some (toString (167 + z.toNat : Nat)), (757 + z.toNat : Nat)⟩ : SO), (⟨none, (346 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  IO.println s!"s7100633f4: {(s7100633f4 ((129 : UInt8) ^^^ z.toUInt8) (#[(⟨some (toString (417 + z.toNat : Nat)), (1180591620717411303424 + 151 + z.toNat : Nat)⟩ : SO), (⟨none, (1180591620717411303424 + 665 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"
  IO.println s!"s7100633f4: {(s7100633f4 ((0 : UInt8) ^^^ z.toUInt8) (#[(⟨some (toString (235 + z.toNat : Nat)), (136 + z.toNat : Nat)⟩ : SO)] : Array SO)).toBits}"

def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run7100633 z
  let a ← liveBlocks
  run7100633 z
  let b ← liveBlocks
  IO.println s!"s7100633 leak {(b : Int) - a}"
