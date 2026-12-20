import Leaner.Annot.Expect
structure Rec where
  xs : Array Nat
  ys : Array String
  n : Nat
  deriving Inhabited

def show1 (r : Rec) : String := s!"{r.xs.size}/{r.xs.foldl (· + ·) 0} {r.ys.size}/{r.ys.foldl (· + ·.length) 0} {r.n}"
def showAll (rs : Array Rec) : String := " ".intercalate (rs.map show1).toList

@[noinline, expect decl,
  record "take" "step._hpl_fast" "x_*" "taken" "array=x_0" "jps=0"]
def step (rs : Array Rec) (u v : Nat) : Array Rec := Id.run do
  let mut r := rs[u]!
  if v % 3 == 0 then
    r := { r with xs := r.xs.push v }
  else
    r := { r with ys := r.ys.push s!"s{v}", n := r.n + 1 }
  rs.set! u r

@[noinline, expect decl,
  record "take" "*sync.spec_0._redArg._hpl_t._hpl_fast" "x_*" "taken" "array=x_*" "jps=1" × 2,
  record "take" "*sync.spec_0._redArg._hpl_t._hpl_slow" "x_*" "taken" "array=x_*" "jps=1" × 2,
  c "^x_[0-9]+ = hpl_a[0-9]+_set_u\\(x_[0-9]+, x_[0-9]+, x_[0-9]+, ~\\(uint64_t\\)0\\);$" in "sync\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" × 1,
  c "= (hpl|lean)_array_fset\\(" in "sync\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" × 1,
  c "^x_[0-9]+ = hpl_a[0-9]+_set_u\\(x_[0-9]+, x_[0-9]+, x_[0-9]+, ~\\(uint64_t\\)0\\);$" in "sync\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$" × 1,
  c "= (hpl|lean)_array_fset\\(" in "sync\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$" × 1]
def sync (as : Array Rec) (bs : Array (Array Nat)) (steps : Nat) : Array Rec × Array (Array Nat) := Id.run do
  let mut as := as
  let mut bs := bs
  for k in [0:steps] do
    let u := (k * 7 + 3) % (as.size + 1)
    let mut r := as[u]!
    let mut b := bs[u]!
    if k % 4 == 0 then
      r := { r with xs := r.xs.push k }
      b := b.push (k * 2)
    else if k % 4 == 1 then
      r := { r with ys := r.ys.push (toString k), n := r.n + k }
    else
      if r.xs.size > 6 then r := { r with xs := r.xs.pop }
      if b.size > 5 then b := b.pop
      b := b.push k
    as := as.set! u r
    bs := bs.set! u b
  return (as, bs)

@[noinline, expect decl,
  explain "take" "x_*" "taken" "array=x_0" "jps=0" "reads=1"]
def readAgain (rs : Array Rec) (u v : Nat) : Array Rec :=
  let r := rs[u]!
  let o := rs[v]!
  rs.set! u { r with xs := r.xs.push o.n }

@[noinline, expect decl,
  explain "take" "x_*" "kept" "array=x_0" "a path does not write the element back"]
def dropPath (rs : Array Rec) (u v : Nat) : Array Rec :=
  let r := rs[u]!
  if v == 0 then #[{ r with n := 0 }] else rs.set! u { r with n := r.n + v }

@[noinline, expect decl,
  explain "take" "x_*" "kept" "array=x_0" "the array is used after the write x_*"]
def afterWrite (rs : Array Rec) (u : Nat) : Array Rec × Nat :=
  let r := rs[u]!
  let rs' := rs.set! u { r with n := r.n + 1 }
  (rs', rs.size)

@[noinline, expect decl,
  explain "take" "x_*" "kept" "array=x_0" "the written value is not computed from the element"]
def lower (as : Array (Array Nat)) (u : Nat) (v : Array Nat) : Array (Array Nat) :=
  if v.size < as[u]!.size then as.set! u v else as

@[noinline, expect decl,
  record "take" "passOn._hpl_fast" "x_*" "taken"]
def passOn (rs : Array Rec) (u v : Nat) : Array Rec :=
  let r := rs[u]!
  if r.n > v then rs else rs.set! u { r with xs := r.xs.push v }

@[noinline, expect decl,
  explain "take" "x_*" "taken" "array=x_0" "jps=0" "reads=0"]
def bumpQ (as : Array (Array Nat)) (i v : Nat) : Array (Array Nat) :=
  if let some d := as[i]? then as.set! i (d.push v) else as

@[noinline, expect decl,
  explain "take" "x_*" "taken" "array=x_0" "jps=0" "reads=1"]
def readOther (as : Array (Array Nat)) (i j v : Nat) : Array (Array Nat) :=
  let d := as[i]!
  let e := as[j]!
  as.set! i (d.push (v + e.size))

@[noinline, expect decl,
  explain "take" "x_*" "kept" "array=x_0" "no write at an index known equal to x_1"]
def otherSlot (as : Array (Array Nat)) (i j v : Nat) : Array (Array Nat) :=
  let d := as[i]!
  as.set! j (d.push v)

@[noinline] def sizeAt (as : Array (Array Nat)) (i : Nat) : Nat := as[i]!.size

@[noinline, expect decl,
  explain "take" "x_*" "taken" "array=x_0" "jps=0" "reads=1",
  c "= l_sizeAt\\(" "…" "= (hpl|lean)_array_fset\\(" "…" "= lean_array_push\\(" in "^readTwice$"]
def readTwice (as : Array (Array Nat)) (i v : Nat) : Array (Array Nat) :=
  let d := as[i]!
  as.set! i ((d.push v).push (sizeAt as i))

@[noinline] def snapshot (as : @& Array (Array Nat)) (i : Nat) := (as, as[i]!)

@[noinline, expect decl,
  explain "take" "x_*" "taken" "array=x_0" "jps=0" "reads=1"]
def retainRead (as : Array (Array Nat)) (i v : Nat) :=
  let d := as[i]!.push v
  let old := snapshot as i
  (as.set! i d, old)

@[noinline, expect decl,
  record "take" "*loopRead.spec_0*_hpl_fast" "x_*" "taken" "array=x_*" "jps=0" "reads=1",
  record "take" "*loopRead.spec_1*_hpl_fast" "x_*" "taken"]
def loopRead (as : Array (Array Nat)) (steps : Nat) : Array (Array Nat) := Id.run do
  let mut as := as
  for k in [0:steps] do
    let u := k % (as.size + 1)
    let d := as[u]!
    let e := as[(k * 3) % (as.size + 1)]!
    as := as.set! u (d.push (k + e.size))
  for k in [0:steps] do
    let u := (k * 5) % (as.size + 1)
    if let some d := as[u]? then
      as := as.set! u (d.pop.push k)
  return as

@[noinline, expect decl,
  record "take" "*grow.spec_0*_hpl_fast" "x_*" "taken" "array=x_*" "jps=1",
  prof "\"event\":\"unique\",\"fn\":\"[^\"]*grow\\.spec_0[^\"]*_hpl_fast\",\"kind\":\"uniq\".*\"count\":(39\\d\\d|[4-9]\\d\\d\\d|\\d\\d\\d\\d\\d+),",
  prof "\"event\":\"share-copy\",\"fn\":\"[^\"]*grow\\.spec_0[^\"]*_hpl_fast\",.*\"count\":([5-9]|[1-9]\\d+)," × 0]
def grow (as : Array (Array Nat)) (steps : Nat) : Array (Array Nat) := Id.run do
  let mut as := as
  for k in [0:steps] do
    let u := k % as.size
    let mut b := as[u]!
    if b.size ≥ 64 then b := b.shrink 1
    b := b.push k
    as := as.set! u b
  return as

@[noinline, expect decl,
  explain "take" "x_*" "kept" "array=x_0" "no value computed from the element is consumed, taken apart, stored or returned"]
def countDown (cs : Array Nat) (i : Nat) : Array Nat × Bool :=
  let cs := cs.set! i (cs[i]! - 1)
  (cs, cs[i]! > 0)

@[expect run,
  exec args "4000"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 2000
  let rs : Array Rec := Array.replicate 3 default
  let mut s := rs
  for v in [0:20] do s := step s (v % 3) v
  IO.println (showAll s)
  IO.println (showAll (step s 5 4))
  let t := step s 1 9
  IO.println (showAll t ++ " | " ++ showAll s)
  let (as, bs) := sync (Array.replicate 4 default) (Array.replicate 4 #[]) 50
  IO.println (showAll as ++ " | " ++ toString bs)
  IO.println (showAll (readAgain s 0 1) ++ " | " ++ showAll (dropPath s 1 0) ++ " | " ++ showAll (dropPath s 1 2))
  let (a, k) := afterWrite s 2
  IO.println (showAll a ++ s!" {k}")
  IO.println (showAll (passOn s 1 0) ++ " | " ++ showAll (passOn s 1 100) ++ " | " ++ showAll (passOn s 7 1) ++ " | " ++ showAll s)
  let l := #[#[1, 2, 3], #[4]]
  IO.println s!"{lower l 0 #[9]} {lower l 1 #[9, 9]} {lower l 5 #[]}"
  let q := #[#[1], #[2, 3], #[]]
  IO.println s!"{bumpQ q 1 7} {bumpQ q 3 7}"
  IO.println s!"{readOther q 1 1 5} {readOther q 1 2 5} {readOther q 0 7 5} {readOther q 7 0 5} {readOther q 7 7 5}"
  IO.println s!"{readTwice q 2 4} {readTwice q 9 4}"
  IO.println s!"{retainRead #[#[n]] 0 4}"
  IO.println s!"{loopRead q 40} {otherSlot q 0 1 3} {otherSlot q 2 2 3}"
  let cs := #[3, 1, 0, 2 ^ 70]
  IO.println s!"{countDown cs 0} {countDown cs 1} {countDown cs 2} {countDown cs 3} {countDown cs 9} {cs}"
  let g := grow (Array.replicate 4 #[]) n
  IO.println s!"{g.map (·.size)} {g.foldl (fun t b => t + b.foldl (· + ·) 0) 0}"
