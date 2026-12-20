import Leaner.Annot.Expect
structure T3 where
  a : Nat
  b : Nat
  c : Nat
deriving Inhabited, Repr

structure Mixed where
  n : Nat
  w : UInt64
deriving Inhabited, Repr

def big : Nat := 2 ^ 70

@[expect decl,
  c "^/\\* Array \\(Prod Nat Nat\\), strided: 2 words per element \\*/$" "^static inline hpl_s[0-9]+ hpl_a[0-9]+_ld\\(" "^hpl_s[0-9]+ v;$" "^lean_object\\*\\* w = lean_array_cptr\\(a\\) \\+ 2\\*i;$" "^v.f0 = w\\[0\\];$" "^v.f1 = w\\[1\\];$" "^return v;$",
  c "^/\\* Array \\(Prod String Nat\\), strided: 2 words per element \\*/$",
  c "^/\\* Array \\(T3\\), strided: 3 words per element \\*/$" "^static inline hpl_s[0-9]+ hpl_a[0-9]+_ld\\(" "^hpl_s[0-9]+ v;$" "^lean_object\\*\\* w = lean_array_cptr\\(a\\) \\+ 3\\*i;$" "^v.f0 = w\\[0\\];$" "^v.f1 = w\\[1\\];$" "^v.f2 = w\\[2\\];$" "^return v;$",
  c "^/\\* Array \\(Array \\(T3\\)\\), a pointer array of hpl.s layout \\*/$",
  c "set_bang(_u)?\\([^;]*~\\(uint64_t\\)0x3\\)",
  c "set_bang_u\\([^;]*~\\(uint64_t\\)0x1\\)",
  c "^if \\(hpl_m >> 0 & 1\\) \\{$" "^o = w\\[0\\];$" "^w\\[0\\] = v.f0.f0;$" "^if \\(!lean_is_scalar\\(v.f0.f0\\)\\) a->m_other = a->m_other & ~1u;$" "^hpl_dec\\(o\\);$" "^\\} else hpl_dec\\(v.f0.f0\\);$" "^if \\(hpl_m >> 0 & 1\\) \\{$",
  noc "lean_alloc_ctor|hpl_alloc_ctor|hpl_[as][0-9]*_box|hpl_[as][0-9]*_unbox" in "repeatM.*hpush.*_hpl_t\\._hpl_(slow|fast)$",
  c "_swap_if" in "repeatM.*hpush.*_hpl_t\\._hpl_(slow|fast)$",
  noc "strided" under "-Z disable=stride",
  variant "-Z disable=stride",
  noc "Array \\(Mixed\\), strided",
  c "^(x_[0-9]+) = (lean|hpl)_alloc_ctor\\(0, 1, 8\\);$"
    "^lean_ctor_set\\(\\1, 0, x_[0-9]+\\);$"
    "^lean_ctor_set_uint64\\(\\1, sizeof\\(void\\*\\)\\*1, x_[0-9]+\\);$"
    "^x_[0-9]+ = hpl_nc_lean_array_push\\(x_[0-9]+, \\1\\);$" in "mixed\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast$",
  record "take" "*partials.spec_1*_hpl_fast" "x_*" "kept" "array=x_*" "no value computed from the element is consumed",
  oracle "^oracle\t"]
def hpush (a : Array (Nat × Nat)) (x : Nat × Nat) : Array (Nat × Nat) := Id.run do
  let mut a := a.push x
  let mut i := a.size - 1
  while i > 0 do
    let p := (i - 1) / 2
    if a[i]!.1 < a[p]!.1 then
      a := a.swapIfInBounds i p
      i := p
    else break
  return a

@[expect decl]
def hpop (d : Array (Nat × Nat)) : Option ((Nat × Nat) × Array (Nat × Nat)) :=
  if d.isEmpty then none else
  let top := d[0]!
  let last := d.back!
  let a0 := d.pop
  if a0.isEmpty then some (top, a0) else Id.run do
    let mut a := a0.set! 0 last
    let mut i := 0
    let n := a.size
    repeat
      let l := 2 * i + 1
      let r := l + 1
      let mut m := i
      if l < n && a[l]!.1 < a[m]!.1 then m := l
      if r < n && a[r]!.1 < a[m]!.1 then m := r
      if m == i then break
      a := a.swapIfInBounds i m
      i := m
    return some (top, a)

@[expect decl]
def heapSort (n : Nat) : List (Nat × Nat) := Id.run do
  let mut h : Array (Nat × Nat) := Array.mkEmpty 0
  for k in [0:n] do
    h := hpush h ((k * 7919) % 101 + (if k % 3 == 0 then big else 0), k)
  let mut out := []
  for _ in [0:n + 2] do
    match hpop h with
    | some (x, h') => out := x :: out; h := h'
    | none => break
  return out.reverse

@[expect decl]
def names (n : Nat) : Array (String × Nat) × Array (String × Nat) × (String × Nat) := Id.run do
  let mut a : Array (String × Nat) := #[]
  for k in [0:n] do
    a := a.push (s!"n{k}", k * k)
  let b := a.set! 1 ("one", 1)
  let b := b.swapIfInBounds 0 (n - 1)
  let b := b.swapIfInBounds 0 (n + 3)
  let b := b.set! (n + 1) ("never", 0)
  let d := b[n + 2]!
  let mut c := b
  while !c.isEmpty do c := c.pop
  c := c.pop
  return (a, b.push d ++ c, b[2]!)

@[expect decl]
def triples (n : Nat) : Array T3 × Array T3 := Id.run do
  let mut a := Array.replicate (n % 64) { a := 1, b := big, c := 3 : T3 }
  for i in [0:a.size] do
    let t := a[i]!
    a := a.set! i { t with a := t.a + i, c := t.b + i }
  a := a.modify 0 fun t => { t with b := t.b * 2 }
  let s := a
  a := a.reverse ++ s
  a := a.push { a := 0, b := 0, c := 0 }
  let mut sum := 0
  for t in a do sum := sum + t.a + t.c
  return (s, a.push { a := sum, b := 1, c := 2 })

@[expect decl]
def bump (a : Array (Nat × Nat)) : Array (Nat × Nat) := a.map fun (x, y) => (y, x + 1)

@[expect decl]
def total (a : Array T3) : Nat := a.foldl (fun s t => s + t.a + t.b + t.c) 0

@[expect decl]
def swapEnds (a : Array T3) : Array T3 := if h : 1 < a.size then a.swap 0 (a.size - 1) (by omega) (by omega) else a

@[expect decl]
def mixed (n : Nat) : Array Mixed := Id.run do
  let mut a := #[]
  for k in [0:n] do a := a.push { n := k, w := k.toUInt64 * 3 }
  return a.set! 0 { n := 9, w := 9 }

@[expect decl]
def partials (n : Nat) : Array T3 × Array T3 × Array ((Nat × Nat) × Nat) := Id.run do
  let mut a : Array T3 := #[]
  for k in [0:n] do a := a.push { a := k, b := big + k, c := k * 2 }
  let s := a
  for i in [0:a.size] do
    let t := a[i]!
    a := a.set! i { t with c := t.c + t.a }
  let mut q : Array ((Nat × Nat) × Nat) := #[]
  for k in [0:n] do q := q.push ((big + k, k), k)
  for i in [0:q.size] do
    let t := q[i]!
    q := q.set! i (t.1, t.2 + t.1.2 + 1)
  return (s, a, q)

structure G where
  n : Nat
  rows : Array (Array T3)

@[expect decl, noc "lean_array_push|lean_alloc_ctor|hpl_alloc_ctor|hpl_[as][0-9]*_box|hpl_[as][0-9]*_unbox" in "graph\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast$", c "hpl_a[0-9]*_push\\(" in "graph\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast$"]
def graph (n : Nat) : G := Id.run do
  let n := n % 64 + 1
  let mut rows : Array (Array T3) := Array.replicate n #[]
  for u in [0:n] do
    for j in [0:3] do
      let v := (u * 7 + j) % n
      rows := rows.modify u (·.push { a := v, b := big + j, c := u })
      rows := rows.modify v (·.push { a := u, b := j, c := v })
  return { n, rows }

@[expect decl]
def rowSum (g : G) : Nat := Id.run do
  let mut s := 0
  for u in [0:g.n + 2] do
    for t in g.rows[u]! do s := s + t.a + t.b % 1000 + t.c
  return s

@[expect decl]
def rowsEdit (g : G) : Array (Array T3) × Array (Array T3) := Id.run do
  let keep := g.rows
  let mut r := g.rows.set! 0 #[{ a := 1, b := 2, c := 3 }]
  r := r.push (r[1]!.push { a := 4, b := big, c := 6 })
  r := r.swapIfInBounds 0 (r.size - 1)
  r := r.pop
  r := r.set! (r.size + 5) #[]
  return (keep, r)

@[expect run]
def main (args : List String) : IO UInt32 := do
  let n := 9 + args.length
  IO.println s!"{repr (heapSort 40)}"
  let (a, b, x) := names n
  IO.println s!"{repr a} {repr b} {repr x}"
  let (s, t) := triples n
  IO.println s!"{repr s} {t.size} {repr t[t.size - 1]!}"
  let p : Array (Nat × Nat) := (List.range n).toArray.map fun k => (k, big + k)
  IO.println s!"{repr (bump p)} {repr p[0]!}"
  IO.println s!"{total t} {total #[]} {repr (mixed 4)}"
  IO.println s!"{repr (swapEnds s)} {repr (swapEnds #[])}"
  let (s, a, q) := partials n
  IO.println s!"{repr s} {repr a} {repr q}"
  let g := graph n
  let (keep, r) := rowsEdit g
  IO.println s!"{rowSum g} {repr keep} {repr r} {repr g.rows[2]!}"
  return 0
