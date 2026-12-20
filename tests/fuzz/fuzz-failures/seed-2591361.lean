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
@[noinline] def f0 (a0 : Bool) (a1 : U) (a2 : UInt64) : ByteArray :=
  let v0 : (Array Float) := (((((#[(Float.ofNat 744), (Float.ofBits 13830554455654793216), (2.5 : Float)] : Array Float)).push (7.125 : Float))).pop)
  let v1 : Int64 := ((if (((none : Option (Array UInt64))).isSome) then (if a0 then ((109008545340453 : UInt64)).toInt64 else ((1 : UInt64)).toInt64) else (((2 : UInt8)).toInt8).toInt64) ||| ((65535 : UInt64)).toInt64)
  let v2 : (Array Float32) := (((((#[(Float32.ofNat 903), (Float32.ofNat 617)] : Array Float32)).pop) ++ ((Array.replicate ((a2) % 8).toNat (Float32.ofNat 168)))))
  (if a0 then (((ByteArray.emptyWithCapacity 4).push (224 : UInt8)).push (174 : UInt8)) else (ByteArray.emptyWithCapacity 4))

partial def l1 (i : UInt64) (n : UInt64) (acc : (Option UInt64)) (a0 : UInt8) : (Option UInt64) :=
  let v0 : HS := (if false then (if (false != false) then ((hlHS (⟨(some (25438162309939596 : UInt64) : Option UInt64), (Except.error ("??/" : String) : Except String UInt64), (921173918 : UInt64)⟩ : HS) i)) else ({ (⟨(some (12021216415646138510 : UInt64) : Option UInt64), (Except.error ("a" : String) : Except String UInt64), (8438798144930470049 : UInt64)⟩ : HS) with e := (Except.ok (10738853772731386402 : UInt64) : Except String UInt64) })) else (if ((((({} : Std.HashMap UInt64 UInt64).insert (4625551 : UInt64) (88742393 : UInt64)).insert (870192234111 : UInt64) (1979337743 : UInt64))).contains i) then (⟨(some (2817605822 : UInt64) : Option UInt64), (Except.ok (13830554455654793216 : UInt64) : Except String UInt64), (15818360 : UInt64)⟩ : HS) else ({ (⟨(none : Option UInt64), (Except.ok (2 : UInt64) : Except String UInt64), (9221120237041090560 : UInt64)⟩ : HS) with e := (Except.ok (9272551800370855128 : UInt64) : Except String UInt64) })))
  let v1 : Nat := (((((((if true then (#[] : Array UInt64) else (#[] : Array UInt64))).push ((3877635334 : UInt32)).toUInt64)).map (· + (if false then (((({} : Std.HashMap UInt64 UInt64).insert (108 : UInt64) (4294967295 : UInt64))).getD i 0) else ((1848152279 : USize)).toUInt64))).foldl (fun (lc : Nat) (lv : UInt64) => if lv % 2 == 0 then lc + 1 else lc) 0))
  if i < n then l1 (i + 1) n ((({ ((hlHS (⟨(some (5735275 : UInt64) : Option UInt64), (Except.ok (31934444835550707 : UInt64) : Except String UInt64), (2837017480 : UInt64)⟩ : HS) i)) with e := (if true then (Except.ok (25 : UInt64) : Except String UInt64) else (Except.error ("" : String) : Except String UInt64)) })).o) a0 else acc

@[noinline] def f1 (x : UInt64) (acc0 : (Option UInt64)) (a0 : UInt8) : (Option UInt64) := l1 0 (x % 12) acc0 a0

@[noinline] def f2 (x : UInt64) (r : IO.Ref (List UInt64)) (cell : IO.Ref UInt64) (msg : String) (a0 : String) (a1 : UInt64) : IO (List UInt64) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + ((if false then i else a1) ^^^ (((#[(179212826928214 : UInt64), (196 : UInt64), (23966798 : UInt64)] : Array UInt64))[((a1) % 8).toNat]!)))
    if ((if ((94 : UInt8) != (1 : UInt8)) then (if false then true else true) else (if true then true else false))) && i % 5 == 3 then throw (IO.userError msg)
    r.modify fun acc => (if (if true then (if true then false else false) else (false && false)) then (if (i < a1) then acc else acc) else acc)
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

partial def l3 (i : UInt64) (n : UInt64) (acc : Float) (a0 : (Except String (Option UInt64))) (a1 : (Array (String × Nat))) : Float :=
  let v0 : UInt64 := (((hIdN 1 hApp) (hAdd3 n 2) ((let sh := ((Except.ok n : Except String UInt64)); (match hlEx sh (20278062 : UInt64) with | .ok v => v | .error s => s.length.toUInt64) + (match sh with | .ok v => v * 3 | .error _ => 1))) + hIdN 2 (hAdd3 ((((if false then ([(9221120237041090560 : UInt64)] : List UInt64) else ([(0 : UInt64), (6680460 : UInt64)] : List UInt64))).foldl (· + ·) 0))) 4 ((let sh := ((Except.ok n : Except String UInt64)); (match hlEx sh (20278062 : UInt64) with | .ok v => v | .error s => s.length.toUInt64) + (match sh with | .ok v => v * 3 | .error _ => 1)))))
  if i < n then l3 (i + 1) n (((List.range ((957 : Nat) % 40)).foldl (fun (la : FloatArray) (lv : Nat) => la.push (lv.toFloat * ((hSumF (if false then (((FloatArray.emptyWithCapacity 4).push (1.0e10 : Float)).push (Float.ofBits 2574744411)) else ((FloatArray.emptyWithCapacity 4).push (7.125 : Float))) (1180591620717411303424 + 942 : Nat) 0.0)))) (FloatArray.emptyWithCapacity 4)).foldl (· + ·) 0) a0 a1 else acc

@[noinline] def f3 (x : UInt64) (acc0 : Float) (a0 : (Except String (Option UInt64))) (a1 : (Array (String × Nat))) : Float := l3 0 (x % 12) acc0 a0 a1

@[noinline] def f4 (a0 : (Array Float32)) (a1 : Bool) (a2 : (Array Float)) : UInt16 :=
  let v0 : (Except String (Option UInt64)) := ((Except.error ("") : Except String (Option UInt64)))
  (255 : UInt16)

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {(f0 (false != (z == 7)) (U.txt ("😀 x" : String) (791 + z.toNat : Nat)) ((33023065652506 : UInt64) ^^^ z)).toList}"
  IO.println s!"f0: {(f0 (false != (z == 7)) (U.txt ("k\n\"" : String) (1180591620717411303424 + 957 + z.toNat : Nat)) ((18442240474082181120 : UInt64) ^^^ z)).toList}"
  IO.println s!"f0: {(f0 (true != (z == 7)) (U.pt (⟨((48109251873629883 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 1901587)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 180 + z.toNat : Nat)⟩ : Pt)) ((0 : UInt64) ^^^ z)).toList}"
  IO.println s!"f0: {(f0 (false != (z == 7)) (U.pt (⟨((255 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 81)).toBits ^^^ z)), ((140 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 295 + z.toNat : Nat)⟩ : Pt)) ((21980553703259166 : UInt64) ^^^ z)).toList}"
  IO.println s!"f0: {(f0 (true != (z == 7)) (U.pt (⟨((8221750522949603384 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 57266266408859928)).toBits ^^^ z)), ((111 : UInt8) ^^^ z.toUInt8), (1180591620717411303424 + 208 + z.toNat : Nat)⟩ : Pt)) ((18442240474082181120 : UInt64) ^^^ z)).toList}"
  IO.println s!"f0: {(f0 (true != (z == 7)) (U.txt ("k\n\"" : String) (1180591620717411303424 + 463 + z.toNat : Nat)) ((65535 : UInt64) ^^^ z)).toList}"
  IO.println s!"f0: {(f0 (true != (z == 7)) (U.txt ("" : String) (394 + z.toNat : Nat)) ((417024260087 : UInt64) ^^^ z)).toList}"
  IO.println s!"f0: {(f0 (true != (z == 7)) (U.txt ("a" : String) (918 + z.toNat : Nat)) ((10931966 : UInt64) ^^^ z)).toList}"
  IO.println s!"f1: {f1 ((18446744073709551615 : UInt64) ^^^ z) (none : Option UInt64) ((25 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f1: {f1 ((9223372036854775808 : UInt64) ^^^ z) (some ((1295281780 : UInt64) ^^^ z) : Option UInt64) ((57 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f1: {f1 ((218501549886837 : UInt64) ^^^ z) (some ((9669105 : UInt64) ^^^ z) : Option UInt64) ((0 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f1: {f1 ((4088233149892731419 : UInt64) ^^^ z) (none : Option UInt64) ((3 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f1: {f1 ((17343513248916290 : UInt64) ^^^ z) (some ((429575757 : UInt64) ^^^ z) : Option UInt64) ((31 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f1: {f1 ((30035 : UInt64) ^^^ z) (some ((114796 : UInt64) ^^^ z) : Option UInt64) ((200 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f1: {f1 ((4294967295 : UInt64) ^^^ z) (some ((622882096982 : UInt64) ^^^ z) : Option UInt64) ((0 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f1: {f1 ((216933450675594 : UInt64) ^^^ z) (some ((9218868437227405312 : UInt64) ^^^ z) : Option UInt64) ((234 : UInt8) ^^^ z.toUInt8)}"
  let r ← IO.mkRef ([((2725513254 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((4846989 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" ("k\n\"" : String) ((16428 : UInt64) ^^^ z)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((760953045637 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((400461435251 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((76446942257533 : UInt64) ^^^ z) r c "boom" ("😀 x" : String) ((13127120244374549466 : UInt64) ^^^ z)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((9223372036854775808 : UInt64) ^^^ z), ((9221120237041090560 : UInt64) ^^^ z), ((5595341 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((44842741812744 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((7 : UInt64) ^^^ z) r c "boom" ("??/" : String) ((3 : UInt64) ^^^ z)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((255 : UInt64) ^^^ z), ((255 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((49334046187937364 : UInt64) ^^^ z) r c "boom" ("??/" : String) ((60246048338091 : UInt64) ^^^ z)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((255 : UInt64) ^^^ z), ((40412 : UInt64) ^^^ z), ((12953012340619068966 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((2815280396 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((2 : UInt64) ^^^ z) r c "boom" ("héllo" : String) ((134851694590 : UInt64) ^^^ z)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((279220988354721 : UInt64) ^^^ z), ((129 : UInt64) ^^^ z), ((82 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((141198698365049 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((18446744073709551615 : UInt64) ^^^ z) r c "boom" ("😀 x" : String) ((4845873199050653696 : UInt64) ^^^ z)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((28767 : UInt64) ^^^ z), ((77 : UInt64) ^^^ z), ((2 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((4100881996 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((3944454 : UInt64) ^^^ z) r c "boom" ("a" : String) ((17379486736217 : UInt64) ^^^ z)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([] : List UInt64)
  let c ← IO.mkRef ((256 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((38275 : UInt64) ^^^ z) r c "boom" ("😀 x" : String) ((18446744073709551615 : UInt64) ^^^ z)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  IO.println s!"f3: {(f3 ((3 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 139)).toBits ^^^ z)) (Except.ok (some ((9223372036854775808 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (#[((("a" : String), (1180591620717411303424 + 24 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).toBits}"
  IO.println s!"f3: {(f3 ((65535 : UInt64) ^^^ z) (Float.ofBits (((Float.ofBits 65535)).toBits ^^^ z)) (Except.ok (none : Option UInt64) : Except String (Option UInt64)) (#[((("héllo" : String), (1180591620717411303424 + 462 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).toBits}"
  IO.println s!"f3: {(f3 ((1580607019 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 298)).toBits ^^^ z)) (Except.ok (some ((256 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (#[((("k\n\"" : String), (126 + z.toNat : Nat)) : String × Nat), ((("a" : String), (620 + z.toNat : Nat)) : String × Nat), ((("a" : String), (1180591620717411303424 + 645 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).toBits}"
  IO.println s!"f3: {(f3 ((436816363552 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 931)).toBits ^^^ z)) (Except.ok (some ((1 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (#[((("a" : String), (862 + z.toNat : Nat)) : String × Nat), ((("k\n\"" : String), (430 + z.toNat : Nat)) : String × Nat), ((("héllo" : String), (1180591620717411303424 + 838 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).toBits}"
  IO.println s!"f3: {(f3 ((13920587832079943514 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 536)).toBits ^^^ z)) (Except.error ("😀 x" : String) : Except String (Option UInt64)) (#[((("😀 x" : String), (160 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).toBits}"
  IO.println s!"f3: {(f3 ((18199548234918795044 : UInt64) ^^^ z) (Float.ofBits (((Float.ofBits 20)).toBits ^^^ z)) (Except.ok (none : Option UInt64) : Except String (Option UInt64)) (#[((("k\n\"" : String), (179 + z.toNat : Nat)) : String × Nat), ((("" : String), (936 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).toBits}"
  IO.println s!"f3: {(f3 ((1724594295 : UInt64) ^^^ z) (Float.ofBits (((Float.ofNat 626)).toBits ^^^ z)) (Except.ok (some ((482183399438 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64)) (#[] : Array (String × Nat))).toBits}"
  IO.println s!"f3: {(f3 ((9486541930610455146 : UInt64) ^^^ z) (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)) (Except.error ("a" : String) : Except String (Option UInt64)) (#[((("😀 x" : String), (66 + z.toNat : Nat)) : String × Nat), ((("a" : String), (186 + z.toNat : Nat)) : String × Nat)] : Array (String × Nat))).toBits}"
  IO.println s!"f4: {f4 (#[(Float32.ofBits (((Float32.ofNat 403)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 1868443683)).toBits ^^^ z.toUInt32))] : Array Float32) (true != (z == 7)) (#[(Float.ofBits (((Float.ofBits 1787249)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 417)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 673)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f4: {f4 (#[(Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (false != (z == 7)) (#[(Float.ofBits (((Float.ofBits 9218868437227405312)).toBits ^^^ z)), (Float.ofBits (((7.125 : Float)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f4: {f4 (#[] : Array Float32) (true != (z == 7)) (#[(Float.ofBits (((7.125 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 453)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f4: {f4 (#[] : Array Float32) (false != (z == 7)) (#[] : Array Float)}"
  IO.println s!"f4: {f4 (#[(Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofBits 56495)).toBits ^^^ z.toUInt32))] : Array Float32) (true != (z == 7)) (#[(Float.ofBits (((Float.ofBits 153125866393971)).toBits ^^^ z)), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 713)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f4: {f4 (#[(Float32.ofBits (((0.0 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((1.0e10 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (true != (z == 7)) (#[(Float.ofBits (((Float.ofNat 983)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f4: {f4 (#[(Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32)), (Float32.ofBits (((Float32.ofNat 223)).toBits ^^^ z.toUInt32))] : Array Float32) (true != (z == 7)) (#[(Float.ofBits (((0.0 : Float)).toBits ^^^ z)), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), (Float.ofBits (((Float.ofNat 953)).toBits ^^^ z))] : Array Float)}"
  IO.println s!"f4: {f4 (#[(Float32.ofBits (((2.5 : Float32)).toBits ^^^ z.toUInt32))] : Array Float32) (true != (z == 7)) (#[(Float.ofBits (((Float.ofBits 869013684)).toBits ^^^ z))] : Array Float)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
