import Leaner.Annot.Expect
def big : Nat := 2 ^ 70

@[expect decl] def mk (n : Nat) : Array (Nat × Nat) := Id.run do
  let mut a := #[]
  for i in [0:n] do a := a.push ((i * 7919) % n + (if i % 3 == 0 then big else 0), i)
  return a

@[expect decl] def siftUp (a : Array (Nat × Nat)) (i : Nat) : Array (Nat × Nat) := Id.run do
  let mut a := a
  let mut i := i
  while i > 0 do
    let p := (i - 1) / 2
    if a[i]!.1 < a[p]!.1 then
      a := a.swapIfInBounds i p
      i := p
    else break
  return a

@[expect decl,
  c "_get_bang_b\\(" in "repeatM.*\\.siftUp\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$" × 2,
  c "_get_bang_b\\(" in "repeatM.*\\.siftUp\\.spec_0\\._redArg\\._hpl_t\\._hpl_slow$" × 2,
  noc "(lean|hpl)_inc" in "repeatM.*\\.siftUp\\.",
  noc "lean_inc" in "^.*repeatM.*siftUp.*$" under "-Z disable=dead",
  c "_uget_b\\("]
def heapify (a : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let mut a := a
  for i in [0:a.size] do a := siftUp a i
  return a

@[expect decl] def afterSet (a : Array (Nat × Nat)) (i : Nat) : Nat × Nat :=
  let e := a[i]!
  let a2 := a.set! i (0, 0)
  (e.1 % 1000003 + e.2, a2[i]!.1 + a2.size)

@[expect decl] def fieldAfter (a : Array (Nat × Nat)) (i : Nat) : Nat :=
  let x := a[i]!.1
  let a2 := a.push (1, 1)
  x % 1000003 + a2.size

@[expect decl] def shared (a : Array (Nat × Nat)) : Nat := Id.run do
  let b := a.swapIfInBounds 0 1
  let mut s := 0
  for i in [0:a.size] do s := s + a[i]!.1 % 1000 + b[i]!.2
  return s

@[expect decl] def oob (a : Array (Nat × Nat)) : Nat := a[a.size + 3]!.1 + a[0]!.2

@[expect run] def main : IO Unit := do
  let a := mk 2000
  let h := heapify a
  let ok := (List.range h.size).all fun i => i == 0 || !(h[i]!.1 < h[(i - 1) / 2]!.1)
  IO.println s!"{ok} {h[0]!.1} {(afterSet h 5)} {fieldAfter h 7} {shared h} {oob h} {h.size}"
