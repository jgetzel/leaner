import Leaner.Annot.Expect
@[noinline] def bump : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: bump xs

@[noinline] def stats (a : Array Nat) : Nat × Nat × Nat := Id.run do
  let mut lo := 1000000
  let mut hi := 0
  let mut s := 0
  for x in a do
    lo := min lo x
    hi := max hi x
    s := s + x
  return (lo, hi, s)

@[noinline] def rowSum (a : FloatArray) (off n : Nat) : Float := Id.run do
  let mut s := 0.0
  for i in [off:off + n] do
    s := s + a[i]!
  return s

@[noinline] def minMax (a : Array Nat) (i : Nat) (st : Nat × Nat) : Nat × Nat :=
  if h : i < a.size then minMax a (i + 1) (min st.1 a[i], max st.2 a[i]) else st
termination_by a.size - i

@[noinline] def scale (a : Array Float) (k : Float) : Array Float := a.map (· * k)

structure P where
  x : Float
  v : Float
  k : UInt32
  deriving Inhabited

def mk (n : Nat) : Array P := (Array.range n).map fun i => { x := i.toFloat, v := 0.5, k := i.toUInt32 }
def sumP (ps : Array P) : Float := ps.foldl (fun a p => a + p.x + p.v * 2.0 + p.k.toFloat) 0
@[noinline] def cells (ps : Array P) : Array Nat := ps.map fun p => min 31 (p.x / 2.0).toUInt64.toNat * 32 + p.k.toNat
@[noinline] def cellSum (ps : Array P) : Nat × Float := ((cells ps).foldl (· + ·) 0, sumP ps)

@[noinline] def bump._hpl_trmc (xs : List Nat) : Nat := xs.length * 5
@[noinline] def minMax._hpl_t (n : Nat) : Nat := n + 17
@[noinline] def rowSum._hpl_fast (x : Float) : Float := x * 3.0
@[noinline] def rowSum._hpl_slow (n : Nat) : Nat := n * n
@[noinline] def scale._hpl (n : Nat) : String := s!"scale {n}"
@[noinline] def cells._hpl_r (n : Nat) : Nat := n + 101
@[noinline] def main._hpl_closed0 (n : Nat) : String := s!"closed {n}"
@[noinline] def cellSum._hpl_lib (s : String) : Nat := s.length + 7

@[expect run,
  noc "hplHidden",
  c "^/\\* hpl: bump._hpl_trmc \\*/$" × 1,
  c "^/\\* hpl: minMax._hpl_t \\*/$" × 1,
  c "^/\\* hpl: rowSum._hpl_fast \\*/$" × 1,
  c "^/\\* hpl: rowSum._hpl_slow \\*/$" × 1,
  c "^/\\* hpl: scale._hpl \\*/$" × 1,
  c "^/\\* hpl: bump._hpl_trmc.1 \\*/$" × 1,
  c "^/\\* hpl: minMax._hpl_t.1 \\*/$" × 1,
  c "^/\\* hpl: rowSum._hpl_fast.1 \\*/$" × 1,
  c "^/\\* hpl: rowSum._hpl_slow.1 \\*/$" × 1,
  c "^/\\* hpl: scale._hpl.1 \\*/$" × 1,
  c "^/\\* hpl: cells._hpl_r \\*/$" × 1,
  c "^/\\* hpl: main._hpl_closed0 \\*/$" × 1,
  c "^/\\* hpl: main\\._hpl_closed_[0-9a-f]+ \\*/$",
  c "^/\\* hpl: cellSum._hpl_lib \\*/$" × 1]
def main : IO Unit := do
  let xs := (List.range 20).map (· * 3 % 7)
  IO.println s!"{bump xs}"
  IO.println s!"{stats xs.toArray}"
  let fa : FloatArray := ⟨(Array.range 30).map (·.toFloat)⟩
  IO.println s!"{rowSum fa 3 10} {rowSum fa 25 10}"
  IO.println s!"{(scale #[1.0, 2.5, 4.0] 2.0)}"
  IO.println s!"{minMax xs.toArray 0 (100, 0)}"
  IO.println s!"{cellSum (mk 12)}"
  IO.println s!"{bump._hpl_trmc xs} {minMax._hpl_t 4} {rowSum._hpl_fast 1.5} {rowSum._hpl_slow 9} {scale._hpl 3}"
  IO.println s!"{cells._hpl_r 5} {main._hpl_closed0 6} {cellSum._hpl_lib "abc"} {Nat.gcd 1000000007000 12345}"
