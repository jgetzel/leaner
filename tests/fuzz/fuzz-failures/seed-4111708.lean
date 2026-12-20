-- decls: f0 f1 f2 f3 hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN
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
@[noinline] def f0 (x : UInt64) (r : IO.Ref U) (cell : IO.Ref UInt64) (msg : String) (a0 : UInt8) (a1 : (Array UInt64)) : IO U := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + i)
    if (((((286241632467 : UInt64)).toInt64 * ((1 : UInt64)).toInt64) <= (Int64.ofInt (-1000000007 : Int)))) && i % 5 == 2 then throw (IO.userError msg)
    r.modify fun acc => ((U.pt ((match acc with | .pt q => q | .txt _ n => ⟨1, 0.5, 2, n⟩ | .nil => ⟨0, 0.0, 0, 0⟩))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (a0 : (String × Nat)) : Float32 :=
  let v0 : Shape := ((Shape.rect (3342430831 : UInt32) (((9982780 : UInt64) <<< (183 : UInt64))).toUInt32 (370 : Nat)))
  let v1 : USize := (if (true || false) then (if (if true then false else false) then ((0 : USize) % (9218868437227405312 : USize)) else ((16245123186414554 : USize) ||| (4607182418800017408 : USize))) else ((if false then (Float.ofNat 509) else (Float.ofBits 59460))).toUSize)
  let v2 : Int8 := (((((255 : UInt8)).toInt8 + ((44 : UInt8)).toInt8)).toInt32).toInt8
  (Float32.exp ((if false then ((34971 : UInt64)).toInt64 else ((743952548 : UInt64)).toInt64)).toFloat32)

@[noinline] def f2 (x : UInt64) (r : IO.Ref UInt8) (cell : IO.Ref UInt64) (msg : String)  : IO UInt8 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + i)
    if (true) && i % 5 == 0 then throw (IO.userError msg)
    r.modify fun acc => ((2 : UInt32)).toUInt8
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f3 (x : UInt64) (r : IO.Ref (Except String (Option UInt64))) (cell : IO.Ref UInt64) (msg : String) (a0 : Float) : IO (Except String (Option UInt64)) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    r.modify fun acc => ((let sh := (if (if false then true else true) then ((let sh := acc; match sh with | .ok none => acc | _ => sh)) else ((let sh := acc; match sh with | .ok none => acc | _ => sh))); match sh with | .ok none => ((let sh := acc; match sh with | .ok none => (Except.error ("a" : String) : Except String (Option UInt64)) | _ => sh)) | _ => sh))
    if (((if true then ((1 : UInt16)).toInt16 else ((67 : UInt16)).toInt16) <= (((16356 : UInt16)).toInt16 * ((0 : UInt16)).toInt16))) && i % 5 == 1 then throw (IO.userError msg)
    cell.modify (· + ((hApp (hAdd3 i 1) ((let sh := (⟨(none : Option UInt64), (Except.error ("??/" : String) : Except String UInt64), (9138637 : UInt64)⟩ : HS); sh.o.getD sh.k + (match sh.e with | .ok v => v | .error s => s.length.toUInt64))))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef (U.pt (⟨((1487813217 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 13563052858067974418)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 316 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((243 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((11858 : UInt64) ^^^ z) r c "boom" ((246 : UInt8) ^^^ z.toUInt8) (#[((9308931770190455 : UInt64) ^^^ z), ((3668617646 : UInt64) ^^^ z), ((1851774248 : UInt64) ^^^ z)] : Array UInt64)).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((255 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 162)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (888 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((256 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((13830554455654793216 : UInt64) ^^^ z) r c "boom" ((94 : UInt8) ^^^ z.toUInt8) (#[((9223372036854775808 : UInt64) ^^^ z), ((4607182418800017408 : UInt64) ^^^ z), ((61695 : UInt64) ^^^ z)] : Array UInt64)).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef U.nil
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((319912228720 : UInt64) ^^^ z) r c "boom" ((173 : UInt8) ^^^ z.toUInt8) (#[((4294967295 : UInt64) ^^^ z), ((4607182418800017408 : UInt64) ^^^ z), ((47934 : UInt64) ^^^ z)] : Array UInt64)).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.txt ("" : String) (878 + z.toNat : Nat))
  let c ← IO.mkRef ((21412 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((16107585856024819376 : UInt64) ^^^ z) r c "boom" ((7 : UInt8) ^^^ z.toUInt8) (#[((10294817 : UInt64) ^^^ z)] : Array UInt64)).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef U.nil
  let c ← IO.mkRef ((10464 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((888309886 : UInt64) ^^^ z) r c "boom" ((60 : UInt8) ^^^ z.toUInt8) (#[((114 : UInt64) ^^^ z), ((62 : UInt64) ^^^ z), ((15487635 : UInt64) ^^^ z)] : Array UInt64)).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.txt ("??/" : String) (498 + z.toNat : Nat))
  let c ← IO.mkRef ((116906650213286 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((18446744073709551615 : UInt64) ^^^ z) r c "boom" ((181 : UInt8) ^^^ z.toUInt8) (#[((13830554455654793216 : UInt64) ^^^ z)] : Array UInt64)).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((688352928941 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 49)).toBits ^^^ z)), ((61 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 898 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((66869374708415 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((256 : UInt64) ^^^ z) r c "boom" ((249 : UInt8) ^^^ z.toUInt8) (#[((255 : UInt64) ^^^ z), ((5178393321045797919 : UInt64) ^^^ z)] : Array UInt64)).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((62771 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 999886935310)).toBits ^^^ z)), ((209 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 653 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((2370519635 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" ((15 : UInt8) ^^^ z.toUInt8) (#[((59869387079830035 : UInt64) ^^^ z), ((9221120237041090560 : UInt64) ^^^ z)] : Array UInt64)).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  IO.println s!"f1: {(f1 ((("??/" : String), (562 + z.toNat : Nat)) : String × Nat)).toBits}"
  IO.println s!"f1: {(f1 ((("k\n\"" : String), (574 + z.toNat : Nat)) : String × Nat)).toBits}"
  IO.println s!"f1: {(f1 ((("??/" : String), (938 + z.toNat : Nat)) : String × Nat)).toBits}"
  IO.println s!"f1: {(f1 ((("??/" : String), (1180591620717411303424 + 766 + z.toNat : Nat)) : String × Nat)).toBits}"
  IO.println s!"f1: {(f1 ((("k\n\"" : String), (1180591620717411303424 + 670 + z.toNat : Nat)) : String × Nat)).toBits}"
  IO.println s!"f1: {(f1 ((("😀 x" : String), (990 + z.toNat : Nat)) : String × Nat)).toBits}"
  IO.println s!"f1: {(f1 ((("😀 x" : String), (176 + z.toNat : Nat)) : String × Nat)).toBits}"
  IO.println s!"f1: {(f1 ((("" : String), (1180591620717411303424 + 153 + z.toNat : Nat)) : String × Nat)).toBits}"
  let r ← IO.mkRef ((122 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((7 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((198 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((16135121927052213957 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((255 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((408285750942492 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((1004387121818 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((97 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((9545551707653450 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((0 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((107 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((11918 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((195 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((522507138218 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((110883733150514 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((255 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((7 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((7040375325267041917 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((18 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((33308597310732068 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((177 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (some ((10097506771785553 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((2058845064851625353 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((25234 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((0.0 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (none : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((1 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((1002700939027 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofNat 371)).toBits ^^^ z))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (some ((3 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((3994441264 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((61 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((0.0 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (none : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((626967 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofBits 256)).toBits ^^^ z))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (some ((204138509740621 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((4294967295 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((1736 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofBits 65535)).toBits ^^^ z))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (some ((0 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((1839511000 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.error ("??/" : String) : Except String (Option UInt64))
  let c ← IO.mkRef ((11043657287555537724 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((49170348658482247 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofNat 653)).toBits ^^^ z))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Except.ok (none : Option UInt64) : Except String (Option UInt64))
  let c ← IO.mkRef ((3282732615 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((0 : UInt64) ^^^ z) r c "boom" (Float.ofBits (((Float.ofNat 124)).toBits ^^^ z))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
