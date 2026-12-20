import Leaner.Annot.Expect
structure S where
  g : Nat
  r : Nat

structure T where
  n : Nat := 0
  most : Nat := 0
  cap : Nat := 0

@[expect decl] def maxFrom (xs : Array S) (a : Nat) : Nat := (xs.extract a xs.size).foldl (fun m s => max m s.g) 0

def tallyOne (x : T) (s : S) (t : Nat) : T :=
  if 100 * s.g ≥ 95 * t then { n := x.n + 1, most := max x.most s.r, cap := if s.g == t then max x.cap s.r else x.cap } else x

@[expect decl] def tally (xs : Array S) (a t : Nat) : T := (xs.extract a xs.size).foldl (tallyOne · · t) {}

@[expect decl] def allSmall (xs : Array Nat) (n : Nat) : Bool := (xs.extract 0 n).all (· < 10)

@[expect decl] def anyBig (xs : Array Nat) (a b : Nat) : Bool := (xs.extract a b).any (· > 1000000000000000000000)

@[expect decl] def sumSlice (xs : Array Nat) (a b : Nat) : Nat := (xs.extract a b).foldl (· + ·) 0

@[expect decl] def sliceSize (xs : Array Nat) (a b : Nat) : Nat := (xs.extract a b).size

@[expect decl] def panicky (xs ys : Array Nat) (a b : Nat) : Nat := (xs.extract a b).foldl (fun acc i => acc + ys[i]!) 0

@[expect decl] def forBreak (xs : Array Nat) (a b : Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs.extract a b do
    if x > 50 then break
    s := s + x
  return s

@[noinline, expect decl] def eachOf (xs : Array S) (a n : Nat) : Array Nat := ((xs.extract a xs.size).extract 0 n).map (·.r + 1)

@[noinline, expect decl] def threeCuts (xs : Array Nat) (a b c : Nat) : Array Nat := (((xs.extract a xs.size).extract b xs.size).extract 0 c).map (· * 2)

@[expect decl] def cutSum (xs : Array Nat) (a b c : Nat) : Nat := ((xs.extract a xs.size).extract b c).foldl (· + ·) 0

@[expect decl] def findAt (xs : Array Nat) (a b : Nat) : Option Nat := (xs.extract a b).findIdx? (· > 7)

@[expect decl] def partFold (xs : Array Nat) (a b : Nat) : Nat := (xs.extract a b).foldl (· + ·) 0 1 3

@[expect decl] def usedTwice (xs : Array Nat) (a b : Nat) : Nat × Array Nat :=
  let y := xs.extract a b
  (y.foldl (· + ·) 0, y)

@[expect decl] def zipped (xs ys : Array Nat) (a b : Nat) : Nat := (Array.zipWith (· + ·) (xs.extract a b) ys).foldl (· + ·) 0

def mkS (n : Nat) : Array S := (Array.range n).map fun i => { g := (i * 7919) % 97 + 20, r := (i * 31) % 13 }

@[expect run,
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^maxFrom(\\._hpl.*)?$",
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^tally(\\._hpl.*)?$",
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^allSmall(\\._hpl.*)?$",
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^anyBig(\\._hpl.*)?$",
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^sumSlice(\\._hpl.*)?$",
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^sliceSize(\\._hpl.*)?$",
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^panicky(\\._hpl.*)?$",
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^forBreak(\\._hpl.*)?$",
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^cutSum(\\._hpl.*)?$",
  c "lean_mk_empty_array_with_capacity\\(" in "^eachOf\\._hpl_slow$" × 1,
  c "lean_mk_empty_array_with_capacity\\(" in "^eachOf\\._hpl_fast$" × 1,
  c "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^eachOf\\._hpl_slow$" × 1,
  c "hpl_u_lean_array_push\\(" in "^eachOf\\._hpl_fast$" × 1,
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^eachOf\\._hpl_fast$",
  c "lean_mk_empty_array_with_capacity\\(" in "^threeCuts\\._hpl_slow$" × 1,
  c "lean_mk_empty_array_with_capacity\\(" in "^threeCuts\\._hpl_fast$" × 1,
  c "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^threeCuts\\._hpl_slow$" × 1,
  c "hpl_u_lean_array_push\\(" in "^threeCuts\\._hpl_fast$" × 1,
  noc "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^threeCuts\\._hpl_fast$",
  c "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^findAt(\\._hpl.*)?$",
  c "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^partFold(\\._hpl.*)?$",
  c "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^usedTwice(\\._hpl.*)?$",
  c "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^zipped(\\._hpl.*)?$",
  herr "^fuse\\tfindAt\\t.*\\tkept\\tthe consumer's bound is its array's size" under "--explain",
  herr "^fuse\\tpartFold\\t.*\\tkept\\tthe consumer does not start at 0" under "--explain",
  herr "^fuse\\tusedTwice\\t.*\\tkept\\tthe slice is used otherwise than by a loop over all of it and its size" under "--explain",
  herr "^fuse\\tmaxFrom\\tx_[0-9]*\\tArray.extract._redArg\\t.*maxFrom.spec_0\\tsliced\\tx_0" under "--explain",
  herr "^fuse\\tthreeCuts\\t.*\\tjoined\\t" under "--explain" × 2,
  c "l_Array_extract(_loop)?___redArg[_a-zA-Z0-9]*\\(" in "^maxFrom(\\._hpl.*)?$" under "-Z disable=slice",
  herr "\\t(sliced|joined)\\t" under "--explain -Z disable=slice" × 0,
  oracle "\\tfailures=0\\tunattributed=0\\t" under "--only maxFrom --only tally --only allSmall --only anyBig --only sumSlice --only panicky --only forBreak --only eachOf --only threeCuts --only cutSum -T cases=30"]
def main : IO Unit := do
  let big := 2 ^ 70
  let bounds : List (Nat × Nat) := [(0, 0), (0, 5), (2, 7), (3, 3), (5, 2), (0, 100), (8, 100), (100, 200), (4, big), (big, big), (big, 3)]
  for n in [0, 1, 5, 12] do
    let xs := mkS n
    let ns := (Array.range n).map fun i => (i * 37) % 61
    let nb := ns.push (2 ^ 80) |>.push 3
    IO.println s!"n={n}"
    for (a, b) in bounds do
      IO.println s!"  a={a} b={b} max={maxFrom xs a} tally={(tally xs a 60).n},{(tally xs a 60).most},{(tally xs a 60).cap} all={allSmall ns b} any={anyBig nb a b} sum={sumSlice ns a b} size={sliceSize ns a b} brk={forBreak ns a b}"
      IO.println s!"  each={eachOf xs a b} three={threeCuts ns a b 4} cut={cutSum ns a b (b + 2)} find={findAt ns a b} part={partFold ns a b} twice={usedTwice ns a b} zip={zipped ns #[1, 2, 3] a b}"
    IO.println s!"  panicky={panicky ns #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 2 9}"
