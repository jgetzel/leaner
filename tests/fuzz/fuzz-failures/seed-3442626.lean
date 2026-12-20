-- decls: f0 f1 f2 hApp hAppF hFirst hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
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
@[noinline] def f0 (a0 : Float) : USize :=
  let v0 : (Except String UInt64) := ((Except.ok (if (if false then false else true) then ((65535 : UInt64) / (179 : UInt64)) else (1 : UInt64)) : Except String UInt64))
  let v1 : U := (U.nil)
  (((((255 : UInt8)).toInt8).toInt32).toFloat32).toUSize

@[noinline] def f1 (x : UInt64) (r : IO.Ref Float) (cell : IO.Ref UInt64) (msg : String) (a0 : (Nat × Nat)) : IO Float := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    r.set (((3 : UInt8)).toInt8).toFloat
    if (true) && i % 5 == 3 then throw (IO.userError msg)
    cell.modify (· + ((((([(171358771803 : UInt64)] : List UInt64)).map (fun (lv : UInt64) => ((if true then (#[(65535 : UInt64), (11940 : UInt64), (20071 : UInt64)] : Array UInt64) else (#[] : Array UInt64)))[lv.toNat % (((if true then (#[(65535 : UInt64), (11940 : UInt64), (20071 : UInt64)] : Array UInt64) else (#[] : Array UInt64))).size + 1)]!)).foldl (· + ·) (0 : UInt64))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (a0 : UInt8) : (Option Nat) :=
  let v0 : UInt32 := (((if true then (3 : UInt32) else (516095502 : UInt32)) >>> (if false then (0 : UInt32) else (3 : UInt32))) + (if ((9223372036854775808 : UInt64) <= (15641733375209968985 : UInt64)) then (if true then (3891371157 : UInt32) else (3820108752 : UInt32)) else (3821452687 : UInt32)))
  let v1 : (Except String (Option UInt64)) := ((Except.ok (((((({} : Std.HashMap UInt64 UInt64).insert (7 : UInt64) (98906231098767 : UInt64)).insert (5041791072428797929 : UInt64) (112 : UInt64))).get? ((let lys := (([] : List UInt64)).map (fun (lv : UInt64) => lv.toNat % 1000 + ((1107235535 : UInt64)).toNat % 7); (lys.length + lys.foldl (· + ·) 0).toUInt64)))) : Except String (Option UInt64)))
  ((let sa := ((let sh := (((some (1180591620717411303424 + 594 : Nat) : Option Nat)).map (fun (p : Nat) => p + 1)); match sh with | some p => (if (p) % 2 == 0 then sh else none) | none => sh)); let sb := ((let sa := ((((#[(59022868235622156 : UInt64), (967752656256822 : UInt64), (3743764577 : UInt64)] : Array UInt64)).findIdx? (· == (16018451932809130294 : UInt64)))); let sb := (((some (357 : Nat) : Option Nat) <|> (none : Option Nat))); (#[sa, sb, sa])[(((9223372036854775808 : UInt64) - (560001356 : UInt64)) % 4).toNat]?.getD sb)); (#[sa, sb, sa])[((if (false ^^ false) then (2147140484 : UInt64) else (0 : UInt64)) % 4).toNat]?.getD sb))

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {f0 (Float.ofBits (((0.0 : Float)).toBits ^^^ z))}"
  IO.println s!"f0: {f0 (Float.ofBits (((Float.ofBits 111242749517130)).toBits ^^^ z))}"
  IO.println s!"f0: {f0 (Float.ofBits (((Float.ofBits 111106931321212)).toBits ^^^ z))}"
  IO.println s!"f0: {f0 (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))}"
  IO.println s!"f0: {f0 (Float.ofBits (((Float.ofNat 774)).toBits ^^^ z))}"
  IO.println s!"f0: {f0 (Float.ofBits (((Float.ofNat 674)).toBits ^^^ z))}"
  IO.println s!"f0: {f0 (Float.ofBits (((7.125 : Float)).toBits ^^^ z))}"
  IO.println s!"f0: {f0 (Float.ofBits (((Float.ofBits 4155817074502307323)).toBits ^^^ z))}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 152)).toBits ^^^ z))
  let c ← IO.mkRef ((27750 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((58 : UInt64) ^^^ z) r c "boom" (((659 + z.toNat : Nat), (182 + z.toNat : Nat)) : Nat × Nat)).toBits}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 105)).toBits ^^^ z))
  let c ← IO.mkRef ((4845873199050653696 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((181 : UInt64) ^^^ z) r c "boom" (((203 + z.toNat : Nat), (1180591620717411303424 + 468 + z.toNat : Nat)) : Nat × Nat)).toBits}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))
  let c ← IO.mkRef ((18205572945803586443 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" (((511 + z.toNat : Nat), (388 + z.toNat : Nat)) : Nat × Nat)).toBits}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofBits 2)).toBits ^^^ z))
  let c ← IO.mkRef ((4294967295 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((0 : UInt64) ^^^ z) r c "boom" (((159 + z.toNat : Nat), (1180591620717411303424 + 625 + z.toNat : Nat)) : Nat × Nat)).toBits}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 258)).toBits ^^^ z))
  let c ← IO.mkRef ((4587419 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((18963634080545815 : UInt64) ^^^ z) r c "boom" (((922 + z.toNat : Nat), (1180591620717411303424 + 881 + z.toNat : Nat)) : Nat × Nat)).toBits}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 18)).toBits ^^^ z))
  let c ← IO.mkRef ((35416 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" (((299 + z.toNat : Nat), (686 + z.toNat : Nat)) : Nat × Nat)).toBits}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z))
  let c ← IO.mkRef ((36334 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((43750156538060769 : UInt64) ^^^ z) r c "boom" (((1180591620717411303424 + 385 + z.toNat : Nat), (494 + z.toNat : Nat)) : Nat × Nat)).toBits}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).toBits} cell {← c.get}"
  let r ← IO.mkRef (Float.ofBits (((Float.ofNat 868)).toBits ^^^ z))
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((65535 : UInt64) ^^^ z) r c "boom" (((113 + z.toNat : Nat), (991 + z.toNat : Nat)) : Nat × Nat)).toBits}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).toBits} cell {← c.get}"
  IO.println s!"f2: {f2 ((168 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f2: {f2 ((152 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f2: {f2 ((0 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f2: {f2 ((79 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f2: {f2 ((126 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f2: {f2 ((0 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f2: {f2 ((246 : UInt8) ^^^ z.toUInt8)}"
  IO.println s!"f2: {f2 ((126 : UInt8) ^^^ z.toUInt8)}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
