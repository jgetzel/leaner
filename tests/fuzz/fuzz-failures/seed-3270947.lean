-- decls: f0 f1 f2 f3 hApp hAppF hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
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
structure HFn where
  f : UInt64 → UInt64
  s : String
@[noinline] def hMkFn (a : UInt64) (s : String) : HFn := ⟨fun x => x * a + s.length.toUInt64, s⟩
@[noinline] def hRun (h : HFn) (x : UInt64) : UInt64 := h.f (h.f x) + h.s.utf8ByteSize.toUInt64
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
@[noinline] def f0 (a0 : (Array UInt64)) (a1 : Q) (a2 : String) : (UInt64 × Float) :=
  let v0 : Int := (((if true then (if true then ((43 : UInt8)).toInt8 else ((219 : UInt8)).toInt8) else (if false then ((226 : UInt8)).toInt8 else ((47 : UInt8)).toInt8))).toInt)
  let v1 : UInt64 := ((((a0).map (fun (lv : UInt64) => (((match hvRunM a0 (if true then (5057426037390022 : UInt64) else (7 : UInt64)) (if true then (91 : UInt64) else (43576512144769 : UInt64)) with | .ok (s, a) => a.push s | .error _ => #[])))[lv.toNat % ((((match hvRunM a0 (if true then (5057426037390022 : UInt64) else (7 : UInt64)) (if true then (91 : UInt64) else (43576512144769 : UInt64)) with | .ok (s, a) => a.push s | .error _ => #[]))).size + 1)]!)).foldl (· + ·) 0))
  (((((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match (if false then (some (#[(129 : UInt64), (740110503464 : UInt64)] : Array UInt64) : Option (Array UInt64)) else (some (#[(13830554455654793216 : UInt64), (7 : UInt64)] : Array UInt64) : Option (Array UInt64))) with | some p => p.size | none => 5) : Nat)) v1)), (((((if false then (#[(3.0e-2 : Float), (3.0e-2 : Float), (Float.ofBits 29976112255466)] : Array Float) else (#[(1.0e10 : Float), (0.0 : Float)] : Array Float))).map (· * (if false then (7.125 : Float) else (1.0e10 : Float)))).filter (· < 1000)).foldl (· + ·) 0)) : UInt64 × Float))

@[noinline] def f1 (x : UInt64) (r : IO.Ref (Option (Array UInt64))) (cell : IO.Ref UInt64) (msg : String) (a0 : UInt8) (a1 : (Option (Array UInt64))) : IO (Option (Array UInt64)) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : UInt64 := (((match ((none : Option UInt64)) with | some v => v * (3 : UInt64) + ((let sh := ((Except.error ("k\n\"" : String) : Except String UInt64)); (match hlEx sh (((match (Shape.circle (Float.ofBits 22844)) with | .circle r => r.toUInt64 + i | .rect w h t => (w + h).toUInt64 + t.toUInt64 | .empty => i) : UInt64)) with | .ok v => v | .error s => s.length.toUInt64) + (match sh with | .ok v => v * 3 | .error _ => 1))) | none => ((let sh := ((Except.error ("k\n\"" : String) : Except String UInt64)); (match hlEx sh (((match (Shape.circle (Float.ofBits 22844)) with | .circle r => r.toUInt64 + i | .rect w h t => (w + h).toUInt64 + t.toUInt64 | .empty => i) : UInt64)) with | .ok v => v | .error s => s.length.toUInt64) + (match sh with | .ok v => v * 3 | .error _ => 1)))) : UInt64))
    r.set ((let sh := ((let sa := ((let sh := (some (#[(1 : UInt64), (4845873199050653696 : UInt64), (16630813 : UInt64)] : Array UInt64) : Option (Array UInt64)); match sh with | some p => (if (p.size) % 2 == 0 then sh else none) | none => sh)); let sb := (if false then acc else (none : Option (Array UInt64))); (#[sa, sb, sa])[(((hApp (fun (lv : UInt64) => match (U.pt (⟨(3361344060685785 : UInt64), (Float.ofNat 909), (0 : UInt8), (813 : Nat)⟩ : Pt)) with | .nil => lv | .txt s _ => lv + s.length.toUInt64 | .pt q => lv ^^^ q.a) v0)) % 4).toNat]?.getD sb)); match sh with | some p => (if (p.size) % 2 == 0 then sh else none) | none => sh))
    if (((((#[(some ("" : String) : Option String), (some ("héllo" : String) : Option String)].foldl (fun (s : Nat) (o : Option String) => s * 3 + ((match o with | some p => p.length | none => 1) : Nat)) 0)) < ((#[(some (⟨(256541367727923 : UInt64), (2.5 : Float), (161 : UInt8), false⟩ : Q) : Option Q), (none : Option Q)].foldl (fun (s : Nat) (o : Option Q) => s * 3 + ((match o with | some p => p.a.toNat | none => 1) : Nat)) 0))))) && i % 5 == 5 then throw (IO.userError msg)
    cell.modify (· + i)
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (x : UInt64) (r : IO.Ref Float32) (cell : IO.Ref UInt64) (msg : String) (a0 : UInt32) (a1 : Bool) : IO Float32 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    r.set ((((List.range ((((((742 : Nat), (1180591620717411303424 + 616 : Nat)) : Nat × Nat)).1) % 40)).foldl (fun (la : FloatArray) (lv : Nat) => la.push (lv.toFloat * ((hSumF ((((FloatArray.emptyWithCapacity 4).push (7.125 : Float)).push (Float.ofNat 272)).push (Float.ofBits 4047777738)) (1180591620717411303424 + 745 : Nat) 0.0)))) (FloatArray.emptyWithCapacity 4)).foldl (· + ·) 0)).toFloat32
    if ((a1 && (((⟨(78940565423563 : UInt64), (Float.ofBits 3), (255 : UInt8), true⟩ : Q)).d))) && i % 5 == 2 then throw (IO.userError msg)
    cell.modify (· + ((hApp (hAdd3 ((255 : UInt64) / i) i) ((match hvRunM (#[(2392176857 : UInt64), (1143996923 : UInt64), (56543720012667 : UInt64)] : Array UInt64) (14417735116682264777 : UInt64) (18442240474082181120 : UInt64) with | .ok (s, a) => s + (a.push 1).size.toUInt64 | .error e => e.length.toUInt64)))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

partial def l3 (i : UInt64) (n : UInt64) (acc : UInt16) (a0 : UInt64) (a1 : (Array Float32)) (a2 : Float) : UInt16 :=
  let v0 : UInt16 := (((n).toUInt16 &&& (acc + acc)) % (acc ^^^ (((3 : UInt16)).toInt16).toUInt16))
  if i < n then l3 (i + 1) n (v0 &&& v0) a0 a1 a2 else acc

@[noinline] def f3 (x : UInt64) (acc0 : UInt16) (a0 : UInt64) (a1 : (Array Float32)) (a2 : Float) : UInt16 := l3 0 (x % 12) acc0 a0 a1 a2

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {((f0 (#[] : Array UInt64) (⟨((8787854 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 230)).toBits ^^^ z)), ((4 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("k\n\"" : String)).1, (f0 (#[] : Array UInt64) (⟨((8787854 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 230)).toBits ^^^ z)), ((4 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("k\n\"" : String)).2.toBits)}"
  IO.println s!"f0: {((f0 (#[((39864 : UInt64) ^^^ z), ((45574 : UInt64) ^^^ z), ((188822344876 : UInt64) ^^^ z)] : Array UInt64) (⟨((205 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4607182418800017408)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ("héllo" : String)).1, (f0 (#[((39864 : UInt64) ^^^ z), ((45574 : UInt64) ^^^ z), ((188822344876 : UInt64) ^^^ z)] : Array UInt64) (⟨((205 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 4607182418800017408)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ("héllo" : String)).2.toBits)}"
  IO.println s!"f0: {((f0 (#[((65535 : UInt64) ^^^ z), ((65426 : UInt64) ^^^ z)] : Array UInt64) (⟨((13830554455654793216 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("" : String)).1, (f0 (#[((65535 : UInt64) ^^^ z), ((65426 : UInt64) ^^^ z)] : Array UInt64) (⟨((13830554455654793216 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("" : String)).2.toBits)}"
  IO.println s!"f0: {((f0 (#[((184139654429791 : UInt64) ^^^ z), ((255 : UInt64) ^^^ z), ((28 : UInt64) ^^^ z)] : Array UInt64) (⟨((2244464006 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 3)).toBits ^^^ z)), ((158 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ("" : String)).1, (f0 (#[((184139654429791 : UInt64) ^^^ z), ((255 : UInt64) ^^^ z), ((28 : UInt64) ^^^ z)] : Array UInt64) (⟨((2244464006 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 3)).toBits ^^^ z)), ((158 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ("" : String)).2.toBits)}"
  IO.println s!"f0: {((f0 (#[((3661718 : UInt64) ^^^ z)] : Array UInt64) (⟨((18446744073709551615 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 241)).toBits ^^^ z)), ((2 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ("a" : String)).1, (f0 (#[((3661718 : UInt64) ^^^ z)] : Array UInt64) (⟨((18446744073709551615 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 241)).toBits ^^^ z)), ((2 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ("a" : String)).2.toBits)}"
  IO.println s!"f0: {((f0 (#[((18446744073709551615 : UInt64) ^^^ z)] : Array UInt64) (⟨((3 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 22)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("a" : String)).1, (f0 (#[((18446744073709551615 : UInt64) ^^^ z)] : Array UInt64) (⟨((3 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 22)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("a" : String)).2.toBits)}"
  IO.println s!"f0: {((f0 (#[((13707 : UInt64) ^^^ z)] : Array UInt64) (⟨((10407426222390939585 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("héllo" : String)).1, (f0 (#[((13707 : UInt64) ^^^ z)] : Array UInt64) (⟨((10407426222390939585 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("héllo" : String)).2.toBits)}"
  IO.println s!"f0: {((f0 (#[((256 : UInt64) ^^^ z)] : Array UInt64) (⟨((1741574795979113332 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 177)).toBits ^^^ z)), ((52 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("a" : String)).1, (f0 (#[((256 : UInt64) ^^^ z)] : Array UInt64) (⟨((1741574795979113332 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 177)).toBits ^^^ z)), ((52 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ("a" : String)).2.toBits)}"
  let r ← IO.mkRef (some (#[((15670666 : UInt64) ^^^ z), ((2395049696 : UInt64) ^^^ z), ((2482360324 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((1 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((41364 : UInt64) ^^^ z) r c "boom" ((0 : UInt8) ^^^ z.toUInt8) (none : Option (Array UInt64))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (none : Option (Array UInt64))
  let c ← IO.mkRef ((49168878438124183 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((226 : UInt64) ^^^ z) r c "boom" ((39 : UInt8) ^^^ z.toUInt8) (some (#[((256 : UInt64) ^^^ z), ((593238295614 : UInt64) ^^^ z), ((7 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((310290301892 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((173400630051 : UInt64) ^^^ z) r c "boom" ((0 : UInt8) ^^^ z.toUInt8) (some (#[((9221120237041090560 : UInt64) ^^^ z), ((679222186702 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[((804025472593 : UInt64) ^^^ z), ((71163819700623144 : UInt64) ^^^ z), ((9221120237041090560 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((13830554455654793216 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((317120976 : UInt64) ^^^ z) r c "boom" ((159 : UInt8) ^^^ z.toUInt8) (some (#[] : Array UInt64) : Option (Array UInt64))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[((603954016 : UInt64) ^^^ z), ((52720242113 : UInt64) ^^^ z), ((255 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((4845873199050653696 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((3 : UInt64) ^^^ z) r c "boom" ((2 : UInt8) ^^^ z.toUInt8) (none : Option (Array UInt64))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[((1384924843 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((225423794387234 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((2835708936067710761 : UInt64) ^^^ z) r c "boom" ((255 : UInt8) ^^^ z.toUInt8) (some (#[((121 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (none : Option (Array UInt64))
  let c ← IO.mkRef ((65535 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((65535 : UInt64) ^^^ z) r c "boom" ((109 : UInt8) ^^^ z.toUInt8) (some (#[((3105034248173519299 : UInt64) ^^^ z), ((4023082347 : UInt64) ^^^ z), ((4845873199050653696 : UInt64) ^^^ z)] : Array UInt64) : Option (Array UInt64))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (some (#[] : Array UInt64) : Option (Array UInt64))
  let c ← IO.mkRef ((7 : UInt64) ^^^ z)
  try IO.println s!"f1: {← f1 ((3112574062 : UInt64) ^^^ z) r c "boom" ((213 : UInt8) ^^^ z.toUInt8) (none : Option (Array UInt64))}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((120725344594734 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((2466 : UInt64) ^^^ z) r c "boom" ((13482504 : UInt32) ^^^ z.toUInt32) (true != (z == 7))).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((13830554455654793216 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((620060127 : UInt64) ^^^ z) r c "boom" ((3868293845 : UInt32) ^^^ z.toUInt32) (false != (z == 7))).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofBits 2999511542)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((8393455 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((333045201300 : UInt64) ^^^ z) r c "boom" ((40459 : UInt32) ^^^ z.toUInt32) (true != (z == 7))).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((256 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" ((65535 : UInt32) ^^^ z.toUInt32) (false != (z == 7))).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofBits 905107089)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((16561701977161689597 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((65535 : UInt64) ^^^ z) r c "boom" ((0 : UInt32) ^^^ z.toUInt32) (true != (z == 7))).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofNat 279)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((45 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((255 : UInt64) ^^^ z) r c "boom" ((3 : UInt32) ^^^ z.toUInt32) (true != (z == 7))).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((10086590912551003136 : UInt64) ^^^ z) r c "boom" ((476806685 : UInt32) ^^^ z.toUInt32) (false != (z == 7))).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float32.ofBits (((Float32.ofNat 31)).toBits ^^^ z.toUInt32))
  let c ← IO.mkRef ((232138736424395 : UInt64) ^^^ z)
  try IO.println s!"f2: {(← f2 ((35404394220032 : UInt64) ^^^ z) r c "boom" ((8759341 : UInt32) ^^^ z.toUInt32) (true != (z == 7))).toBits}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {(← r.get).toBits} cell {← c.get}"
  IO.println s!"f3: {f3 ((29372447482369800 : UInt64) ^^^ z) ((9364 : UInt16) ^^^ z.toUInt16) ((17084254254972533564 : UInt64) ^^^ z) (#[(Float32.ofBits (((Float32.ofBits 0)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 854)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 519)).toBits ^^^ z.toUInt32))] : Array Float32) (Float.ofBits (((0.0 : Float)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((3928179546 : UInt64) ^^^ z) ((30210 : UInt16) ^^^ z.toUInt16) ((12434096 : UInt64) ^^^ z) (#[(Float32.ofBits (((Float32.ofNat 370)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 878)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((50122467359191690 : UInt64) ^^^ z) ((65289 : UInt16) ^^^ z.toUInt16) ((47368 : UInt64) ^^^ z) (#[] : Array Float32) (Float.ofBits (((Float.ofBits 12153057)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((1182776095 : UInt64) ^^^ z) ((2 : UInt16) ^^^ z.toUInt16) ((18446744073709551615 : UInt64) ^^^ z) (#[] : Array Float32) (Float.ofBits (((7.125 : Float)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((73574134480039 : UInt64) ^^^ z) ((58767 : UInt16) ^^^ z.toUInt16) ((4845873199050653696 : UInt64) ^^^ z) (#[(Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (Float.ofBits (((Float.ofBits 4294707549)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((13538578 : UInt64) ^^^ z) ((17154 : UInt16) ^^^ z.toUInt16) ((37515821079018 : UInt64) ^^^ z) (#[(Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (Float.ofBits (((Float.ofNat 91)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((0 : UInt64) ^^^ z) ((65373 : UInt16) ^^^ z.toUInt16) ((12308496 : UInt64) ^^^ z) (#[(Float32.ofBits (((Float32.ofBits 4294967295)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 22)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 225)).toBits ^^^ z.toUInt32))] : Array Float32) (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))}"
  IO.println s!"f3: {f3 ((65535 : UInt64) ^^^ z) ((6599 : UInt16) ^^^ z.toUInt16) ((4294967295 : UInt64) ^^^ z) (#[(Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (Float.ofBits (((7.125 : Float)).toBits ^^^ z))}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
