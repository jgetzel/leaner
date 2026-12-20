-- decls: f0 f1 hApp hAppF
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
inductive Shape where
  | circle (r : Float) | rect (w h : UInt32) (tag : Nat) | empty
def Pt.show (p : Pt) : String := s!"Pt {p.a} {p.b.toBits} {p.c} {p.n}"
def Q.show (q : Q) : String := s!"Q {q.a} {q.b.toBits} {q.c} {q.d}"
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
set_option linter.unusedVariables false
@[noinline] def f0 (x : UInt64) (r : IO.Ref Bool) (cell : IO.Ref UInt64) (msg : String) (a0 : USize) (a1 : (Option UInt64)) : IO Bool := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    r.set (((Float.sqrt (Float.ofNat 125))).toUInt16 <= ((5223 : UInt16) / ((34915 : UInt16) &&& (0 : UInt16))))
    if (true) && i % 5 == 1 then throw (IO.userError msg)
    cell.modify (· + i)
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (a0 : Bool) : String :=
  let v0 : UInt64 := ((13830554455654793216 : USize)).toUInt64
  let v1 : (Array UInt64) := (((((#[] : Array UInt64)).push (if a0 then (13830554455654793216 : UInt64) else (2020919381 : UInt64)))).push (((hIdN 1 hApp) (hAdd3 (((⟨(19271066059277 : UInt64), (1.0e10 : Float), (190 : UInt8), true⟩ : Q)).a) 2) ((((#[(⟨(15271523154092145383 : UInt64), (Float.ofBits 28467), (103 : UInt8), false⟩ : Q)] : Array Q)).foldl (fun (s : UInt64) (q : Q) => s + q.a) 0)) + hIdN 2 (hAdd3 ((sShare (#[(9223372036854775808 : UInt64), (5994176 : UInt64)] : Array UInt64) 0 (479 : Nat) (#[(262751495551111 : UInt64), (3846984365 : UInt64), (2943570185 : UInt64)] : Array UInt64)))) 4 ((((#[(⟨(15271523154092145383 : UInt64), (Float.ofBits 28467), (103 : UInt8), false⟩ : Q)] : Array Q)).foldl (fun (s : UInt64) (q : Q) => s + q.a) 0)))))
  let v2 : UInt64 := ((sAff ((((v1 ++ (#[(255 : UInt64), (605640374533 : UInt64)] : Array UInt64)))).set! ((((hNear (503 : Nat) (551 : Nat)))) % 8).toNat (((some (34593117655463808 : UInt64) : Option UInt64)).getD v0)) ((hCnt (((818 : Nat) + (475 : Nat))) ((((((#[] : Array Pt).push (⟨(1 : UInt64), (Float.ofBits 61765287098368775), (73 : UInt8), (485 : Nat)⟩ : Pt)).push (⟨(15113144037645192450 : UInt64), (Float.ofBits 15332550967954255945), (27 : UInt8), (995 : Nat)⟩ : Pt)).push (⟨(3968806481132512529 : UInt64), (7.125 : Float), (199 : UInt8), (77 : Nat)⟩ : Pt))).size) 0)) 0 0))
  let v3 : UInt32 := (((if a0 then (3 : USize) else (320750150145 : USize)) + (9218868437227405312 : USize))).toUInt32
  (if a0 then ((("k\n\"" : String) ++ ((toString v2)))) else ("héllo ∀ 😀"))

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((62 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((2683653166813372469 : UInt64) ^^^ z) r c "boom" ((179700161281 : USize) ^^^ z.toUSize) (some ((135931237429938 : UInt64) ^^^ z) : Option UInt64)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((18446744073709551615 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((23630514358636173 : UInt64) ^^^ z) r c "boom" ((82270359820 : USize) ^^^ z.toUSize) (none : Option UInt64)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((99317529803340 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((18446744073709551615 : UInt64) ^^^ z) r c "boom" ((26144 : USize) ^^^ z.toUSize) (none : Option UInt64)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((8310754 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" ((13830554455654793216 : USize) ^^^ z.toUSize) (none : Option UInt64)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((251092769616281 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((99 : UInt64) ^^^ z) r c "boom" ((8815527 : USize) ^^^ z.toUSize) (some ((3 : UInt64) ^^^ z) : Option UInt64)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (true != (z == 7))
  let c ← IO.mkRef ((17897556002541929648 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((4088082108 : UInt64) ^^^ z) r c "boom" ((4845873199050653696 : USize) ^^^ z.toUSize) (some ((18446744073709551615 : UInt64) ^^^ z) : Option UInt64)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((12633979963523589585 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" ((1788604224 : USize) ^^^ z.toUSize) (some ((2326023 : UInt64) ^^^ z) : Option UInt64)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (false != (z == 7))
  let c ← IO.mkRef ((122413090477349 : UInt64) ^^^ z)
  try IO.println s!"f0: {← f0 ((195919883283 : UInt64) ^^^ z) r c "boom" ((4607182418800017408 : USize) ^^^ z.toUSize) (some ((81688304090812 : UInt64) ^^^ z) : Option UInt64)}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {← r.get} cell {← c.get}"
  IO.println s!"f1: {f1 (false != (z == 7))}"
  IO.println s!"f1: {f1 (true != (z == 7))}"
  IO.println s!"f1: {f1 (true != (z == 7))}"
  IO.println s!"f1: {f1 (true != (z == 7))}"
  IO.println s!"f1: {f1 (true != (z == 7))}"
  IO.println s!"f1: {f1 (true != (z == 7))}"
  IO.println s!"f1: {f1 (true != (z == 7))}"
  IO.println s!"f1: {f1 (true != (z == 7))}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
