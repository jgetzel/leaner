import Leaner.Annot.Expect
@[expect decl] def rounds (p0 : Array Nat) (m : Nat) : Nat × Nat × Array Nat := Id.run do
  let mut p := p0
  let mut best := 0
  let mut sum := 0
  let mut j := 0
  while j < m do
    let mut q := p
    let mut f := 0
    let mut k := min q[0]! (q.size - 1)
    while k != 0 && f < 2 * q.size do
      let mut i := 0
      while 2 * i < k do
        q := q.swapIfInBounds i (k - i)
        i := i + 1
      k := min q[0]! (q.size - 1)
      f := f + 1
    if f > best then best := f
    sum := sum + f + q[q.size - 1]! % 7
    if p.size > 0 then
      let p0 := p[0]!
      for i in [0:p.size - 1] do
        p := p.set! i p[i + 1]!
      p := p.set! (p.size - 1) p0
    j := j + 1
  return (best, sum, p)

@[expect decl] def roundsBig (p0 : Array Nat) (m w : Nat) : Nat × Nat × Array Nat := Id.run do
  let mut p := p0
  let mut best := 0
  let mut sum := 0
  let mut j := 0
  while j < m do
    if j == w then p := p.set! 0 (2 ^ 70 + j)
    let mut q := p
    let mut f := 0
    let mut k := min q[0]! (q.size - 1)
    while k != 0 && f < 2 * q.size do
      let mut i := 0
      while 2 * i < k do
        q := q.swapIfInBounds i (k - i)
        i := i + 1
      k := min q[0]! (q.size - 1)
      f := f + 1
    if f > best then best := f
    sum := sum + f + q[q.size - 1]! % 7
    if p.size > 0 then
      let p0 := p[0]!
      for i in [0:p.size - 1] do
        p := p.set! i p[i + 1]!
      p := p.set! (p.size - 1) p0
    j := j + 1
  return (best, sum, p)

def show3 (r : Nat × Nat × Array Nat) : String := s!"{r.1} {r.2.1} {r.2.2.toList.take 8} {r.2.2.size}"

@[noinline, expect decl] def sample (a : Array Nat) (m : Nat) := rounds a m

def showSample (n m : Nat) : IO Unit :=
  IO.println s!"rounds {n} {m}: {show3 (sample (Array.range n) m)} rev {show3 (sample (Array.range n).reverse m)}"

@[expect run,
  flags "--explain",
  c "= .*rounds_spec__3___redArg___hpl__t\\(" in "^sample\\._hpl$",
  c "hpl_ensure_exclusive_array_s\\(" in "rounds\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "hpl_dec_s\\(" in "rounds\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  noc "hpl_ensure_exclusive_array\\(" in "rounds\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "hpl_small_elems\\(" in "rounds\\.spec_3\\._redArg\\._hpl_t(\\._hpl)?$",
  herr "^elems\\t.*\\.rounds\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast\\tparams\\t\\[",
  noc "hpl_(ensure_exclusive_array|dec|free)_s\\(" in "\\.roundsBig\\.",
  c "lean_array_get_borrowed\\(" in "rounds\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  noc "lean_array_get\\(|(lean|hpl)_dec\\(\\*hpl_p\\)" in "rounds\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "__builtin_unreachable\\(\\); *$" in "rounds\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  herr "^elems\\t.*\\.rounds\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast\\tscalars\\t[1-9]",
  noc "_set_s\\(|_pop_s\\(|_swap_s\\(" in "\\.roundsBig\\.",
  c "hpl_cert_scalar\\(" under "-T certify",
  c "hpl_cert_selems\\(" under "-T certify",
  variant "-T" "certify"]
def main : IO Unit := do
  showSample 1 3
  showSample 2 4
  showSample 5 20
  showSample 7 100
  showSample 10 50
  showSample 300 4
  IO.println (show3 (sample #[0, 2 ^ 70, 1] 4))
  for n in [1, 2, 5, 6] do
    for pos in [0, n / 2, n - 1] do
      let a := (Array.range n).set! pos (2 ^ 70 + pos)
      IO.println s!"rounds big {n} {pos}: {show3 (rounds a 4)} {a}"
  IO.println s!"rounds 4500: {show3 (rounds (Array.range 4500) 2)}"
  let a := Array.range 6
  IO.println s!"rounds shared: {show3 (rounds a 3)} {a}"
  for (n, m, w) in [(1, 3, 0), (5, 6, 0), (5, 6, 2), (6, 8, 7), (7, 9, 3)] do
    IO.println s!"roundsBig {n} {m} {w}: {show3 (roundsBig (Array.range n) m w)}"
  let ts := (List.range 4).map fun i => Task.spawn fun _ => show3 (rounds (Array.range (i + 4)) 30)
  IO.println s!"rounds tasks: {ts.map Task.get}"
