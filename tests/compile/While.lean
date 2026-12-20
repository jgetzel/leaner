import Leaner.Annot.Expect
@[expect decl] def flipTo (a : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut a := a
  let mut i := 0
  while 2 * i < k do
    a := a.swapIfInBounds i (k - i)
    i := i + 1
  return a

@[expect decl] def fill (c : Array Nat) (r : Nat) : Array Nat × Nat := Id.run do
  let mut c := c
  let mut r := r
  while r != 1 do
    c := c.set! (r - 1) r
    r := r - 1
  return (c, r)

@[expect decl] def perms (n lim : Nat) : Int × Nat × Nat := Id.run do
  let mut p := Array.range n
  let mut count := Array.replicate n 0
  let mut flips := 0
  let mut np := 0
  let mut sum : Int := 0
  let mut r := n
  while r > 0 do
    while r != 1 do
      count := count.set! (r - 1) r
      r := r - 1
    let mut q := p
    let mut f := 0
    let mut k := q[0]!
    while k != 0 do
      let mut i := 0
      while 2 * i < k do
        q := q.swapIfInBounds i (k - i)
        i := i + 1
      k := q[0]!
      f := f + 1
    if f > flips then flips := f
    sum := if np % 2 == 0 then sum + f else sum - f
    let mut more := true
    while more do
      if r == n || np == lim then return (sum, flips, r)
      let p0 := p[0]!
      for i in [0:r] do
        p := p.set! i p[i + 1]!
      p := p.set! r p0
      count := count.set! r (count[r]! - 1)
      if count[r]! > 0 then more := false else r := r + 1
    np := np + 1
  return (sum, flips, r)

@[expect decl] def esum (a : Array Nat) (s0 : Nat) : Nat := Id.run do
  let mut s := s0
  let mut i := 0
  while i < a.size do
    s := s + a[i]!
    i := i + 1
  return s

@[expect decl] def psum (a : Array Nat) (s0 : Nat) : Array Nat × Nat := Id.run do
  let n := a.size
  let mut a := a
  let mut s := s0
  let mut i := 0
  while i < n do
    s := s + a[i]!
    a := a.set! i s
    i := i + 1
  return (a, s)

@[expect decl] partial def qs (a : Array UInt64) (lo hi : Nat) : Array UInt64 :=
  if hi - lo < 2 then a else
  let p := a[hi - 1]!
  let (a, i) := Id.run do
    let mut a := a
    let mut i := lo
    for j in [lo:hi-1] do
      if a[j]! < p then
        a := a.swapIfInBounds i j
        i := i + 1
    return (a, i)
  let a := a.swapIfInBounds i (hi - 1)
  let a := qs a lo i
  qs a (i + 1) hi

@[expect decl] def rounds (a : Array Nat) (m : Nat) (grow big : Bool) : Nat × Array Nat := Id.run do
  let mut sum := 0
  let mut last := #[]
  for r in [0:m] do
    let mut p := a
    p := p.set! (r % (a.size + 1)) (if big then 2 ^ 70 + r else r)
    if grow then p := p.push r
    sum := sum + p.foldl (· + ·) 0
    if r + 1 == m then last := p
  return (sum, last)

@[expect decl] def drops (a : Array Nat) (s0 m : Nat) : Array Nat := Id.run do
  let mut a := a
  let mut j := 0
  while j < m do
    let mut b := a
    let mut s := s0
    let mut i := 0
    while i < b.size do
      b := b.set! i (b[i]! + s % 3)
      s := s + 1
      i := i + 1
    a := b
    j := j + 1
  return a

@[expect run,
  flags "--explain",
  noc "lean_nat_|(^|[^_])(lean|hpl)_array_swap\\(|outOfBounds" in "flipTo\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  noc "lean_nat_|(^|[^_])(lean|hpl)_array_swap\\(|outOfBounds" in "fill\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "lean_nat_mul" in "flipTo\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  c "x_[0-9]* = hpl_u_lean_array_uswap\\(x_[0-9]*, x_[0-9]*, x_[0-9]*\\);" in "flipTo\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "^static inline lean_object\\* hpl_u_lean_array_uswap\\(lean_object\\* a, size_t i, size_t j\\) \\{ lean_object\\*\\* p = lean_array_cptr\\(a\\); lean_object\\* t = p\\[i\\]; p\\[i\\] = p\\[j\\]; p\\[j\\] = t; return a; \\}$",
  noc "(^|[^_])(lean|hpl)_array_[fu]?swap\\(|lean_is_exclusive" in "flipTo\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive" in "flipTo\\.spec_0\\._redArg\\._hpl_t(\\._hpl)?$",
  c "return l_[A-Za-z0-9_]*flipTo_spec__0___redArg___hpl__t\\(" in "flipTo\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  noc "lean_ctor_get|(lean|hpl)_alloc_ctor\\([0-9]*, [^2]" in "perms\\.spec_3\\.spec_3\\._redArg\\._hpl_t(\\._hpl)?$",
  noc "lean_nat_|lean_is_exclusive|lean_array_f?set\\(" in "esum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "(^|[^_])(lean|hpl)_array_[fu]get(_borrowed)?\\(" in "esum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "_hpl__slow(___hpl_u)?\\(" in "esum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" × 2,
  c "\\(lean_is_scalar\\(x_[0-9]*\\) && lean_unbox\\(x_[0-9]*\\) <= lean_unbox\\(x_[0-9]*\\)\\)" in "esum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "lean_nat_add" in "esum\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  noc "lean_nat_|lean_is_exclusive|lean_array_f?set\\(" in "psum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "_hpl__slow(___hpl_u)?\\(" in "psum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$" × 2,
  c "\\(lean_is_scalar\\(x_[0-9]*\\) && lean_unbox\\(x_[0-9]*\\) <= lean_unbox\\(x_[0-9]*\\)\\)" in "psum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  c "lean_nat_add" in "psum\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow(\\._hpl)?$",
  c "^static inline lean_object\\* hpl_u_lean_array_uset_s\\(lean_object\\* a, size_t i, lean_object\\* v\\) \\{ lean_array_cptr\\(a\\)\\[i\\] = v; return a; \\}$",
  c "x_[0-9]* = hpl_u_lean_array_uset_s\\(x_[0-9]*, x_[0-9]*, x_[0-9]*\\);" in "psum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast(\\._hpl)?$",
  herr "^jpfields\\t.*perms\\.spec_3\\.spec_3\\._redArg\\._hpl_t\\._hpl_fast\\tjp [0-9]*\\tparam 0 x_[0-9]*\\treleased by the jumps=1 of Prod \\(Array Nat\\) Nat$",
  herr "^jpfields\\t.*drops\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast\\tjp [0-9]*\\tparam 0 x_[0-9]*\\treleased by the jumps=1 of Prod \\(Array Nat\\) \\(Prod Nat Nat\\)$",
  herr "^version\\t.*flipTo\\.spec_0\\._redArg\\._hpl_t\\tversioned\\tbound=2\\^62\\tguards=x_0<=2\\^62, x_16<=2\\^62, x_0<size\\(x_15\\)\\t",
  c "^typedef struct \\{ [a-z0-9_]* f0; hpl_s[0-9]* f1; \\} (hpl_s[0-9]*);$" "…" "^LEAN_EXPORT \\1 [A-Za-z0-9_]*perms_spec__2___redArg___hpl__t\\(",
  c "^(static|LEAN_EXPORT) hpl_s[0-9]* [A-Za-z0-9_]*perms_spec__2___redArg___hpl__t\\(",
  herr "^inline\\t.*perms\\.spec_3\\._redArg\\._lam_0(\\._hpl_r)?\\tinlined\\tsize=49$",
  herr "^narrow\\t.*esum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast\\tx_[0-9]*\\tArray\\.get!Internal\\tnarrowed\\tindex below Array\\.size: Array\\.getInternal$",
  herr "^narrow\\t.*esum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast\\tx_[0-9]*\\tArray\\.getInternal\\tguarded\\telement tested <= 2305843009213693952 once",
  herr "^hoist\\t.*psum\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast\\tunique\\tx_[0-9]*\\thoisted",
  c "_get_bang\\(" in "^qs\\._hpl_fast(\\._hpl)?$",
  herr "^version\\tqs(\\._hpl_r)?\\t.*again at each self call" × 0,
  c "^#define HPL_TLS_IE __attribute__\\(\\(tls_model\\(\"initial-exec\"\\)\\)\\)$",
  herr "box Array \\(WEdge\\) for an argument" of "tests/corpus/real/lean/Kruskal.lean" × 0]
def main : IO Unit := do
  for (n, m) in [(5, 4), (3, 3), (50, 3), (0, 2), (1100, 2), (7, 5), (1, 3), (2, 3)] do
    for (grow, big) in [(false, false), (true, false), (false, true), (true, true)] do
      IO.println s!"rounds {n} {m} {grow} {big}: {rounds (Array.range n) m grow big}"
  let bigs := (Array.range 6).map (2 ^ 64 + ·)
  IO.println s!"rounds objects: {rounds bigs 3 false false} {rounds bigs 2 true false} {bigs}"
  for n in [0, 1, 4, 5] do
    IO.println s!"rounds last {n}: {rounds ((Array.range n).push (2 ^ 64)) 3 false false}"
  let ts := (List.range 4).map fun i => Task.spawn fun _ => rounds (Array.range (i + 3)) 50 (i % 2 == 0) (i == 3)
  IO.println s!"rounds tasks: {ts.map Task.get}"
  IO.println s!"qs: {qs #[5, 3, 9, 1, 1, 8, 2 ^ 63, 0, 7] 0 9} {qs #[2, 1] 0 2} {qs #[] 0 0} {qs #[3, 2, 1] 1 3}"
  for big in [2 ^ 61 - 1, 2 ^ 61, 2 ^ 61 + 1, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 5, 2 ^ 70] do
    for pos in [0, 3, 6] do
      let a := (Array.range 7).set! pos big
      IO.println s!"esum {big} at {pos}: {esum a 0} {esum a (2 ^ 61 - 10)} {esum a big}"
      IO.println s!"psum {big} at {pos}: {psum a 0} {psum ((Array.range 7).set! pos big) 1} {psum (a.map (· + 2 ^ 60)) 0} {a}"
  IO.println s!"esum small: {esum (Array.range 100) 0} {esum #[] 5} {psum #[] 5} {psum (Array.range 10) 0}"
  let a := Array.range 9
  for k in [0, 1, 2, 5, 8, 9, 20, 41] do
    IO.println s!"flipTo {k}: {flipTo a k}"
    IO.println s!"flipTo own {k}: {flipTo (Array.range (k + 3)) k} {flipTo ((Array.range (k + 2)).map (2 ^ 70 + ·)) k}"
  IO.println s!"flipTo shared: {flipTo a 4} {a}"
  for r in [1, 2, 5, 9, 10, 12] do
    IO.println s!"fill {r}: {fill a r}"
  for (n, lim) in [(0, 10), (1, 10), (2, 10), (3, 100), (5, 7), (6, 1000), (7, 100000), (7, 3)] do
    IO.println s!"perms {n} {lim}: {perms n lim}"
  for s0 in [0, 1, 2 ^ 61, 2 ^ 63, 2 ^ 64, 2 ^ 70 + 1] do
    IO.println s!"drops {s0}: {drops (Array.range 6) s0 3} {drops #[] s0 2} {drops ((Array.range 4).map (2 ^ 64 + ·)) s0 2}"
