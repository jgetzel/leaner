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
@[noinline] def f0 (a0 : Float32) : (Array E) :=
  let v0 : UInt32 := (if (if ((47677 : UInt16) <= (56221 : UInt16)) then (((30 : UInt8)).toInt8 == ((58 : UInt8)).toInt8) else ((2148662 : UInt32) != (7 : UInt32))) then (256 : UInt32) else (0 : UInt32))
  ((#[((⟨(if true then (359 : Nat) else (653 : Nat)), (if false then ("k\n\"" : String) else ("k\n\"" : String)), (((some (1180591620717411303424 + 291 : Nat) : Option Nat)).getD (654 : Nat))⟩ : E)), (if (((3000000000 : Int) + Int.ofNat ((205 : UInt8)).toNat) < (-7 : Int)) then (⟨(1180591620717411303424 + 580 : Nat), ("héllo" : String), (49 : Nat)⟩ : E) else (⟨(652 : Nat), ("héllo" : String), (491 : Nat)⟩ : E))] : Array E))

partial def l1 (i : UInt64) (n : UInt64) (acc : Bool) (a0 : Int64) : Bool :=
  let v0 : Bool := (((716 : Nat) == (((((let ab := (#[((("a" : String), (1180591620717411303424 + 341 : Nat)) : String × Nat)] : Array (String × Nat)); let bb := (#[] : Array (String × Nat)); if ab.size + bb.size ≤ 16 then ab ++ bb else ab))).foldl (fun (s : Nat) (p : (String × Nat)) => s + p.1.length + p.2) 0))))
  let v1 : Shape := (if (((((#[(Float.ofBits 15644262), (1.0e10 : Float)] : Array Float)).foldl (· + ·) 0)) < (((((#[(Float.ofNat 339), (2.5 : Float)] : Array Float)).map (· * (Float.ofBits 80))).filter (· < 1000)).foldl (· + ·) 0)) then (Shape.rect (4294967295 : UInt32) (2 : UInt32) (423 : Nat)) else (if acc then (if acc then (Shape.rect (0 : UInt32) (54409 : UInt32) (398 : Nat)) else (Shape.circle (7.125 : Float))) else (Shape.empty)))
  if i < n then l1 (i + 1) n (n != i) a0 else acc

@[noinline] def f1 (x : UInt64) (acc0 : Bool) (a0 : Int64) : Bool := l1 0 (x % 12) acc0 a0

@[noinline] def f2 (a0 : FloatArray) (a1 : UInt32) : Float :=
  let v0 : ByteArray := (((ByteArray.emptyWithCapacity 4).push ((((((ByteArray.emptyWithCapacity 4).push (214 : UInt8)).push (27 : UInt8)).push (55 : UInt8)))[(((if true then (4845873199050653696 : UInt64) else (640 : UInt64))) % 8).toNat]!)))
  let v1 : (Option (Array UInt64)) := ((none : Option (Array UInt64)))
  (Float.exp (Float.ofNat 946))

@[noinline] def f3 (x : UInt64) (r : IO.Ref UInt64) (cell : IO.Ref UInt64) (msg : String) (a0 : Bool) : IO UInt64 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    r.set ((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match (((((((#[((("" : String), (1180591620717411303424 + 300 : Nat)) : String × Nat)] : Array (String × Nat))).modify ((acc) % 8).toNat (fun p => (p.1 ++ "x", p.2 * 3)))).find? (fun (p : String × Nat) => p.2 > (((682 : Nat) + (166 : Nat))))).map (fun (p : String × Nat) => p.1))) with | some p => p.length | none => 5) : Nat)) ((((((((67752388362 : UInt64), (Float.ofNat 109)) : UInt64 × Float)).1 + i, ((((67752388362 : UInt64), (Float.ofNat 109)) : UInt64 × Float)).2))).1)))
    if ((i < ((if ((([] : List UInt64)).map (· + i)).all (fun (lv : UInt64) => lv % 7 != 3) then (1 : UInt64) else 0)))) && i % 5 == 1 then throw (IO.userError msg)
    cell.modify (· + ((hRunAll [hMkFn ((hApp (fun (lv : UInt64) => match (Except.ok (840501647425 : UInt64) : Except String UInt64) with | .ok v => v + lv | .error s => s.length.toUInt64 * lv) i)) (if a0 then ("k\n\"" : String) else ("😀 x" : String)), hMkFn2 ((let lys := ((((#[(255 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => lv.toNat % 100)).filter (· % ((i).toNat % 4 + 2) != 1)).toList; (lys.length + lys.foldl (· + ·) 0).toUInt64)) (if a0 then ("k\n\"" : String) else ("😀 x" : String)), hFnTab[(((let lys := ((((#[(255 : UInt64)] : Array UInt64)).map (fun (lv : UInt64) => lv.toNat % 100)).filter (· % ((i).toNat % 4 + 2) != 1)).toList; (lys.length + lys.foldl (· + ·) 0).toUInt64))).toNat % 2]!] ((hApp (fun (lv : UInt64) => match (Except.ok (840501647425 : UInt64) : Except String UInt64) with | .ok v => v + lv | .error s => s.length.toUInt64 * lv) i)))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {((f0 (Float32.ofBits (((Float32.ofNat 109)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f0: {((f0 (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f0: {((f0 (Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f0: {((f0 (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f0: {((f0 (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f0: {((f0 (Float32.ofBits (((Float32.ofNat 419)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f0: {((f0 (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f0: {((f0 (Float32.ofBits (((Float32.ofNat 906)).toBits ^^^ z.toUInt32))).toList.map E.show)}"
  IO.println s!"f1: {f1 ((32150 : UInt64) ^^^ z) (false != (z == 7)) (((88374295724448 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f1: {f1 ((54370 : UInt64) ^^^ z) (true != (z == 7)) (((10177 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f1: {f1 ((0 : UInt64) ^^^ z) (true != (z == 7)) (((1013155216 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f1: {f1 ((6180748 : UInt64) ^^^ z) (true != (z == 7)) (((4167272622564397382 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f1: {f1 ((1213171 : UInt64) ^^^ z) (true != (z == 7)) (((4294967295 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f1: {f1 ((14432701282650908080 : UInt64) ^^^ z) (true != (z == 7)) (((2 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f1: {f1 ((173024555 : UInt64) ^^^ z) (false != (z == 7)) (((255 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f1: {f1 ((4009303 : UInt64) ^^^ z) (false != (z == 7)) (((41408 : UInt64) ^^^ z)).toInt64}"
  IO.println s!"f2: {(f2 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((2.5 : Float)).toBits ^^^ z))).push (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 645)).toBits ^^^ z))) ((4294967295 : UInt32) ^^^ z.toUInt32)).toBits}"
  IO.println s!"f2: {(f2 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))) ((0 : UInt32) ^^^ z.toUInt32)).toBits}"
  IO.println s!"f2: {(f2 ((((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 13830554455654793216)).toBits ^^^ z))).push (Float.ofBits (((0.0 : Float)).toBits ^^^ z))).push (Float.ofBits (((Float.ofNat 916)).toBits ^^^ z))) ((0 : UInt32) ^^^ z.toUInt32)).toBits}"
  IO.println s!"f2: {(f2 (FloatArray.emptyWithCapacity 4) ((3 : UInt32) ^^^ z.toUInt32)).toBits}"
  IO.println s!"f2: {(f2 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 1142241184)).toBits ^^^ z))) ((0 : UInt32) ^^^ z.toUInt32)).toBits}"
  IO.println s!"f2: {(f2 (((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofBits 31663807569633)).toBits ^^^ z))).push (Float.ofBits (((Float.ofBits 179)).toBits ^^^ z))) ((687506867 : UInt32) ^^^ z.toUInt32)).toBits}"
  IO.println s!"f2: {(f2 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 323)).toBits ^^^ z))) ((14040864 : UInt32) ^^^ z.toUInt32)).toBits}"
  IO.println s!"f2: {(f2 ((FloatArray.emptyWithCapacity 4).push (Float.ofBits (((Float.ofNat 602)).toBits ^^^ z))) ((0 : UInt32) ^^^ z.toUInt32)).toBits}"
  let r ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  let c ← IO.mkRef ((9035618885591142437 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((9221120237041090560 : UInt64) ^^^ z) r c "boom" (false != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  let c ← IO.mkRef ((203 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((15117048 : UInt64) ^^^ z) r c "boom" (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  let c ← IO.mkRef ((1792953219 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((4294967295 : UInt64) ^^^ z) r c "boom" (false != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((213 : UInt64) ^^^ z)
  let c ← IO.mkRef ((13245349985440698 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((62693898009990193 : UInt64) ^^^ z) r c "boom" (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((834309857127 : UInt64) ^^^ z)
  let c ← IO.mkRef ((9221120237041090560 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" (false != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((15879029129369970448 : UInt64) ^^^ z)
  let c ← IO.mkRef ((9653724 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((215 : UInt64) ^^^ z) r c "boom" (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((258495334316820 : UInt64) ^^^ z)
  let c ← IO.mkRef ((6577 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((7644692680470294459 : UInt64) ^^^ z) r c "boom" (false != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((4294967295 : UInt64) ^^^ z)
  let c ← IO.mkRef ((3783631007 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((700015119 : UInt64) ^^^ z) r c "boom" (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
