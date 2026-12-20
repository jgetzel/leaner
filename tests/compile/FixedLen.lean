import Leaner.Annot.Expect
@[noinline, expect decl] def lit3 (a b c : UInt64) (i : Nat) : UInt64 :=
  let xs := #[a, b, c]
  xs[0]! + xs[2]! * xs[i]!

@[noinline, expect decl] def rep9 (n : Nat) (v : UInt8) : UInt8 := Id.run do
  let mut b := Array.replicate 9 v
  for i in [0:n] do
    b := b.set! (i % 9) (b[(i + 1) % 9]! + 1)
  return b[4]! + b[8]!

@[noinline, expect decl] def sum9 (xs : Array UInt32) (i : Nat) (acc : UInt32) : UInt32 :=
  if i < xs.size then sum9 xs (i + 1) (acc * 3 + xs[i]!) else acc + xs.size.toUInt32
termination_by xs.size - i
@[noinline, expect decl] def sumAny (xs : Array UInt32) (i : Nat) (acc : UInt32) : UInt32 :=
  if i < xs.size then sumAny xs (i + 1) (acc * 3 + xs[i]!) else acc + xs.size.toUInt32
termination_by xs.size - i

@[noinline, expect decl] def pushPop (x y z : UInt16) (i : Nat) : UInt16 :=
  let a := #[x, y]
  let b := a.push z
  let c := b.push (x + z)
  let d := c.pop
  b[2]! + c[3]! * d[i]! + c.size.toUInt16 + d.size.toUInt16

@[noinline, expect decl] def relax (xs : Array Float) : Nat → Array Float
  | 0 => xs
  | n + 1 => relax (xs.set! (n % 4) ((xs[(n + 1) % 4]! + xs[(n + 3) % 4]!) * 0.5)) n

@[noinline, expect decl] def relaxSum (x : Float) (n : Nat) : Float :=
  let r := relax #[x, 2.0, x * 3.0, 4.0] n
  r[0]! + r[1]! + r[2]! + r[3]!

@[noinline, expect decl] def swapSet (a b c : UInt32) (i j : Nat) : UInt32 :=
  let xs := #[a, b, c]
  let ys := if h : i < xs.size then xs.set i (a + b) h else xs
  let zs := ys.swapIfInBounds i j
  zs[0]! * (100 : UInt32) + zs[1]! * (10 : UInt32) + zs[2]!

inductive Cell where
  | e | x | o
  deriving BEq, Inhabited, Repr

@[noinline, expect decl] def cells (i : Nat) : Nat :=
  let b := (Array.replicate 9 Cell.e).set! (i % 9) .x |>.set! ((i + 4) % 9) .o
  (List.range 9).foldl (fun s j => s * 3 + (match b[j]! with | .e => 0 | .x => 1 | .o => 2)) 0

@[noinline, expect decl] def bools (i : Nat) : Nat :=
  let b := #[true, false, i % 2 == 0, i % 3 == 0]
  let b := b.set! (i % 4) (!b[i % 4]!)
  (if b[0]! then 1 else 0) + (if b[1]! then 2 else 0) + (if b[2]! then 4 else 0) + (if b[3]! then 8 else 0)

structure P where
  x : UInt32
  y : UInt16
  deriving Inhabited

@[noinline, expect decl] def structs (a b : UInt32) (i : Nat) : UInt32 :=
  let ps := #[{ x := a, y := 1 : P }, { x := b, y := 2 }, { x := a + b, y := 3 }]
  let ps := ps.set! (i % 3) { x := 7, y := 9 }
  ps[0]!.x + ps[1]!.y.toUInt32 * (10 : UInt32) + ps[2]!.x * (100 : UInt32) + ps[i]!.x

@[noinline, expect decl] def sums (a : UInt16) (i : Nat) : UInt16 :=
  let os : Array (Option UInt16) := #[some a, none, some (a + 1), none]
  let os := os.set! (i % 4) (some 5)
  os.foldl (fun s o => s * 3 + o.getD 1) 0 + (os[i]!).getD 2

structure Two where
  bytes : Array UInt8
  vec : Array Float

@[noinline, expect decl] def mkTwo (i : Nat) : Two := { bytes := #[i.toUInt8, 2, 3, 4, 5], vec := #[i.toFloat, 0.5, 0.25] }
@[noinline, expect decl] def useTwo (t : Two) (i : Nat) (acc : Float) : Float :=
  if i < t.bytes.size then useTwo t (i + 1) (acc * 0.5 + t.vec[i % 3]! * t.bytes[i]!.toFloat) else acc + t.vec[0]! + t.vec[i]!
termination_by t.bytes.size - i

@[noinline, expect decl] def setOob (a : UInt8) (i : Nat) : UInt8 :=
  let xs := #[a, a + 1, a + 2]
  let ys := xs.set! i 9
  ys[0]! + ys[1]! + ys[2]!

@[expect run,
  herr "^elems\\tlit3\\tfixed\\tx_\\d+\\t~A3:UInt64$" under "--explain",
  herr "^elems\\t\\S+\\.rep9\\.spec_0\\S*_hpl_fast\\tfixed\\tx_\\d+\\t~A9:UInt8$" under "--explain",
  herr "^elems\\t\\S+\\.rep9\\.spec_0\\S*_hpl_fast\\tfixed\\tret\\t~A9:UInt8$" under "--explain",
  herr "^elems\\tpushPop\\tfixed\\tx_\\d+\\t~A4:UInt16$" under "--explain",
  herr "^elems\\tpushPop\\tfixed\\tx_\\d+\\t~A3:UInt16$" under "--explain",
  herr "^elems\\tswapSet\\tfixed\\tx_\\d+\\t~A3:UInt32$" under "--explain",
  herr "^elems\\tcells\\S*_hpl_fast\\tfixed\\tx_\\d+\\t~A9:UInt8$" under "--explain",
  herr "^elems\\tstructs\\S*_hpl_fast\\tfixed\\tx_\\d+\\t~A3:P$" under "--explain",
  herr "^elems\\tmkTwo\\S*_hpl_fast\\tfixed\\tx_\\d+\\t~A5:UInt8$" under "--explain",
  herr "^elems\\tmkTwo\\S*_hpl_fast\\tfixed\\tx_\\d+\\t~A3:Float$" under "--explain",
  herr "^elems\\tuseTwo\\S*_hpl_fast\\tfixed\\tx_\\d+\\t~A5:UInt8$" under "--explain",
  herr "^elems\\tuseTwo\\S*_hpl_fast\\tfixed\\tx_\\d+\\t~A3:Float$" under "--explain",
  herr "^elems\\tsetOob\\tfixed\\tx_\\d+\\t~A3:UInt8$" under "--explain",
  herr "^elems\\t(sumAny|bools|sums)\\S*\\tfixed\\t" under "--explain" × 0,
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^lit3$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^pushPop$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^swapSet$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^setOob$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^sum9\\._hpl_fast$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^relax\\._hpl_fast$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^cells\\._hpl_fast$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^structs\\._hpl_fast$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^mkTwo\\._hpl_fast$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^useTwo\\._hpl_t\\._hpl_fast$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^relaxSum$" under "--explain",
  noc "lean_alloc|lean_mk_empty_array|lean_array_push|lean_mk_array|hpl_[a-z0-9]+_box\\(" in "^_private.*\\.rep9\\.spec_0\\._redArg\\._hpl_[tu]\\._hpl_fast$" under "--explain",
  herr "^elems\\t\\S+\\tfixed\\t" under "--explain -Z disable=fixed" × 0,
  oracle "^oracle\\tsummary\\t.*\\tfailures=0\\t"]
def main : IO Unit := do
  for i in [0:4] do
    IO.println s!"lit3 {lit3 1 2 3 i} rep9 {rep9 (i * 37) i.toUInt8}"
    IO.println s!"sum9 {sum9 (Array.replicate 9 i.toUInt32) 0 1} {sum9 #[1, 2, 3, 4, 5, 6, 7, 8, i.toUInt32] 0 2}"
    IO.println s!"sumAny {sumAny (Array.replicate 9 i.toUInt32) 0 1} {sumAny #[1, 2, 3, i.toUInt32] 0 2}"
    IO.println s!"pushPop {pushPop 1 2 i.toUInt16 i} relax {(relaxSum i.toFloat (i * 50)).toBits} swapSet {swapSet 1 2 3 i (i + 1)}"
    IO.println s!"cells {cells i} bools {bools i} structs {structs 3 4 i} sums {sums i.toUInt16 i}"
    IO.println s!"two {(useTwo (mkTwo i) 0 1.0).toBits} setOob {setOob i.toUInt8 (i + 1)}"
