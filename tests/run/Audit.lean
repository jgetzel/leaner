import Leaner.Annot.Expect
@[noinline, expect decl] partial def wrapGuard (a : Array Nat) (p i acc : Nat) : Nat :=
  let t := p * p * p * p
  let u := 5 - t
  let s := 10 - u
  if i < s then wrapGuard a p (i + 1) (acc + a[i]!) else acc

@[noinline, expect decl] partial def cnt (n i acc : Nat) : Nat :=
  if i < n then cnt n (i + 1) (acc + i % 7) else acc

@[noinline, expect decl] partial def stp (n s i acc : Nat) : Nat :=
  if i < n then stp n s (i + s) (acc + 1) else acc + i % 1000

@[noinline, expect decl] partial def shrink (a : Array Nat) (n i acc : Nat) : Nat :=
  if i < n then shrink (if i % 2 == 0 then a.pop else a) n (i + 1) (acc + a[i]!) else acc

@[noinline, expect decl] partial def swapArr (a b : Array Nat) (n i acc : Nat) : Nat :=
  if i < n then swapArr b a n (i + 1) (acc + a[i]!) else acc

@[noinline, expect decl] partial def alias2 (a b : Array Nat) (n i : Nat) : Array Nat :=
  if i < n then alias2 (a.set! i (b[i]! + 1)) b n (i + 1) else a

@[noinline, expect decl] partial def midPanic (a b : Array Nat) (n i acc : Nat) : Nat :=
  if i < n then midPanic a b n (i + 1) (acc + a[i]! + b[acc % 50]!) else acc

@[noinline, expect decl] def rev (a : Array Nat) (n k : Nat) : Nat := Id.run do
  let mut s := 0
  for j in [0:n] do
    s := s + a[n - 1 - j]! * 3 + a[j - k]!
  return s

@[noinline, expect decl] def tri (a : Array Nat) (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    for j in [0:i] do
      s := s + a[i * n + j]!
    for j in [i:n] do
      s := s + a[j - i]! * 2
  return s

@[noinline, expect decl] partial def le (a : Array Nat) (s j acc : Nat) : Nat :=
  if j ≤ s then le a s (j + 1) (acc + a[j]!) else acc

@[noinline, expect decl] def bump (a : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut a := a
  for j in [0:n] do
    a := a.set! j (a[j]! + j)
  return a

@[noinline, expect decl] def swaps (a : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut a := a
  for j in [0:n] do
    a := a.swapIfInBounds j (n - 1 - j)
  return a

@[noinline, expect decl] def bsum (b : ByteArray) (off n : Nat) : Nat := Id.run do
  let mut s := 0
  for j in [off:n] do
    s := s + (b[j]!).toNat
  return s

@[noinline] def clampIdx (x : Nat) : Nat := if x < 10 then x else 0

@[noinline, expect decl] partial def viaJp (a : Array Nat) (n i acc : Nat) : Nat :=
  if i < n then viaJp a n (i + 1) (acc + a[clampIdx i]!) else acc

@[noinline] def getP (a : Array Nat) (i : Nat) : Nat := a[i]! + 1
@[noinline, expect decl] partial def panicky (a : Array Nat) (n i acc : Nat) : Nat :=
  if i < n then panicky a n (i + 1) (acc + getP a (i * 2)) else acc

@[noinline, expect decl] def big (x : Nat) : Nat :=
  let a := x * x + 3
  let b := if a % 2 == 0 then a / 2 else a * 3 + 1
  let c := if b % 3 == 0 then b / 3 else b + x
  let d := if c % 5 == 0 then c / 5 else c * 2
  let e := if d % 7 == 0 then d - x else d + 7
  let f := if e % 11 == 0 then e / 11 else e + a
  let g := if f % 13 == 0 then f - 13 else f + b
  g + c + d
@[noinline, expect decl] partial def bigLoop (n i acc : Nat) : Nat :=
  if i < n then bigLoop n (i + 1) (acc + big i) else acc

@[noinline] def pair (x : Nat) : Nat × Array Nat := (x + 1, #[x, x])
@[noinline, expect decl] partial def usePair (n i acc : Nat) : Nat :=
  if i < n then usePair n (i + 1) (acc + (pair i).1 + (pair i).2.size) else acc

@[noinline] def idA {α : Type} (x : α) : Nat → α
  | 0 => x
  | k + 1 => idA x k
@[noinline, expect decl] def useOver (n : Nat) (f : Float) : Nat × Float :=
  (idA (fun (m : Nat) => m + n) (n % 3) n, idA f (n % 4) + 1.0)

@[noinline, expect decl] def fillOpt (a : Array (Option UInt64)) (n : Nat) : Array (Option UInt64) := Id.run do
  let mut a := a
  for j in [0:n] do
    a := a.set! j (if j % 2 == 0 then some j.toUInt64 else none)
  return a

@[noinline, expect decl] def mapSelf (r : IO.Ref (Array UInt64)) (n : Nat) : IO (Array UInt64) := do
  for j in [0:n] do
    let i := j.toUInt64
    let acc ← r.get
    r.set (acc.map fun v => v ^^^ (((acc.filter fun w => w % (i ||| 1) != 0).map (· * i)).foldl (· + ·) 0))
  r.get

def mk (n z : Nat) : Array Nat := (List.range (n + z)).toArray.map (· * 3 + 1)

@[expect run,
  variant "--split 3"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  let w : Array Nat := (List.range (5 + z)).toArray.map (· + 100)
  IO.println s!"wrapGuard {wrapGuard w (2^16 + z) z 0} {wrapGuard w (1 + z) z 0} {wrapGuard (mk 10 z) (2^16 + z) z 0}"
  IO.println s!"cnt big {cnt (2^62 + z) (2^64 + z) 0} {cnt (2^62 + z) (2^63 + z) 0}"
  IO.println s!"cnt {cnt (2^62 + z) (2^62 - 3) 0} {cnt (2^62 + 1 + z) (2^62 - 3) 0} {cnt (2^63 - 1 + z) (2^63 - 4) 0} {cnt (2^63 + z) (2^63 - 2) 0} {cnt (2^64 + z) (2^64 - 2) 0} {cnt (5 + z) (2^64) 0}"
  IO.println s!"stp {stp (2^62 + z) (2^62) 0 0} {stp (2^62 + z) (2^62) (2^62 - 1) 0} {stp (2^62 + z) (2^62 + 1) (2^62 - 1) 0} {stp (2^63 + z) (2^62) 1 0} {stp (2^20 + z) 1 (2^20 - 5) 0}"
  for n in [0, 1, 2, 5, 9] do
    let a := mk n z
    IO.println s!"shrink {n} {shrink a n z 0} {shrink a (n + 2) z 0}"
    IO.println s!"swapArr {n} {swapArr a (mk (n / 2) z) n z 0} {swapArr (mk (n+3) z) a n z 0}"
    IO.println s!"alias2 {n} {alias2 a a n z} {alias2 a (mk (n+1) z) n z} {alias2 (mk (n/2) z) a n z} {a}"
    IO.println s!"midPanic {n} {midPanic a (mk 3 z) n z 0}"
    IO.println s!"rev {n} {rev a n z} {rev a n 1} {rev a (n + 1) z} {rev a n (2^64)}"
    IO.println s!"tri {n} {tri (mk (n * n) z) n} {tri (mk (n * n - 1) z) n} {tri a n}"
    IO.println s!"le {n} {le a (n - 1) z 0} {le a n z 0}"
    IO.println s!"bump {n} {bump a n} {bump a (n + 1)} {a}"
    IO.println s!"swaps {n} {swaps a n} {swaps a (n + 1)} {a}"
    let b : ByteArray := ⟨(mk n z).map (·.toUInt8)⟩
    IO.println s!"bsum {n} {bsum b z n} {bsum b 1 (n + 1)} {bsum b (2^64) (2^64 + 2)}"
  let a7 : Array Nat := (List.range (7 + z)).toArray
  IO.println s!"viaJp {viaJp a7 (20 + z) z 0} {viaJp a7 (2^64 + 3) (2^64) 0}"
  IO.println s!"panicky {panicky a7 (6 + z) z 0} {panicky a7 (2^63 + z) (2^63 - 2) 0}"
  for x in [0, 1, 2^20 - 1, 2^20, 2^20 + 1, 2^31, 2^32, 2^62, 2^64, 2^70] do
    IO.println s!"big {x} {big (x + z)}"
  IO.println s!"bigLoop {bigLoop (100 + z) z 0} {bigLoop (2^20 + 2 + z) (2^20 - 2) 0} {bigLoop (2^64 + 2) (2^64 - 2 + z) 0}"
  IO.println s!"map {(List.range (5 + z)).map (fun x => big (x * 2^30))} {#[2^64, 2^20, 3].map big} {(List.range 4).foldl (fun s x => s + clampIdx (x * 7)) z}"
  IO.println s!"usePair {usePair (10 + z) z 0} {usePair (2^64 + 1) (2^64 - 1 + z) 0}"
  IO.println s!"useOver {useOver (5 + z) 1.5} {useOver (2^70 + z) 2.5}"
  for n in [0, 1, 5] do
    let o : Array (Option UInt64) := Array.replicate (n + z) (some 7)
    IO.println s!"fillOpt {n} {fillOpt o n} {fillOpt o (n + 2)} {o}"
  let r ← IO.mkRef (#[1, 26, 158329757999485].map (· ^^^ z.toUInt64) : Array UInt64)
  IO.println s!"mapSelf {← mapSelf r (5 + z)} {← r.get}"
  return 0
