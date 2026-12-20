import Leaner.Annot.Expect
structure E where
  a : Nat
  b : Nat
  c : Nat
deriving Inhabited

def big : Nat := 2 ^ 70

@[expect decl] def mk (n : Nat) : Array E := Id.run do
  let mut es := #[]
  for i in [0:n] do es := es.push ⟨i * big + 1, (n - i) % 7, i + big⟩
  return es

@[expect decl] def sumB (es : Array E) : Nat := Id.run do
  let mut s := 0
  for e in es do s := s + e.b + e.c % 1000
  return s % 1000000007

@[expect decl] def afterSet (es : Array E) (i : Nat) : Nat × Nat :=
  let e := es[i]!
  let es2 := es.set! i ⟨0, 0, 0⟩
  (e.a % 1000003 + e.c % 1000003, es2[i]!.a + es2.size)

@[expect decl] def shared (es : Array E) : Nat := Id.run do
  let mut t := 0
  for i in [0:es.size] do
    let e := es[i]!
    let es2 := es.push e
    t := t + es2[es.size]!.b + e.c % 11
  return t

@[expect decl] def mkP (n : Nat) : Array (Int × Float) := Id.run do
  let mut xs := #[]
  for i in [0:n] do xs := xs.push (((i % 9 : Nat) : Int) * (big : Int) - 3, i.toFloat / 4.0)
  return xs

@[expect decl] def window (xs : Array (Int × Float)) (lo hi : Nat) (d : Int) : Float × Nat := Id.run do
  let mut s := 0.0
  let mut n := 0
  for (dl, k) in xs[lo:hi] do
    s := s + k
    if dl == d then n := n + 1
  return (s, n)

@[expect decl] def ptrAfterSet (xs : Array (Int × Float)) (i : Nat) : Int × Float :=
  if h : i < xs.size then
    let e := xs[i]
    let xs2 := xs.set i (0, 0.0)
    (e.1 % 1000003 + xs2[i]!.1 + xs2.size, e.2)
  else (0, 0.0)

@[expect run,
  c "= hpl_a[0-9]+_uget_b\\(",
  c "^(x_[0-9]+) = lean_array_fget_borrowed\\(" "= lean_ctor_get\\(\\1, 0\\);" "…" "= lean_ctor_get\\(\\1, 1\\);" in "\\.window\\.spec_0\\._redArg\\._hpl_t\\._hpl_(fast|slow)$" × 2,
  noc "= lean_array_(f|u)?get\\(|(lean|hpl)_inc" in "\\.window\\.spec_0\\._redArg\\._hpl_t\\._hpl_(fast|slow)$"]
def main : IO Unit := do
  let es := mk 50
  IO.println s!"{sumB es} {afterSet es 7} {afterSet es 60} {shared es}"
  let xs := mkP 40
  IO.println s!"{window xs 3 31 (4 * (big : Int) - 3)} {window xs 0 40 (-3)} {ptrAfterSet xs 13} {ptrAfterSet xs 40}"
