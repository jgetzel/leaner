structure UF where
  parent : Array Nat
  size : Array Nat

namespace UF

def create (n : Nat) : UF := ⟨Array.range n, Array.replicate n 1⟩

partial def find (u : UF) (x : Nat) : Nat × UF :=
  let p := u.parent[x]!
  if p == x then (x, u)
  else
    let (r, u') := u.find p
    (r, { u' with parent := u'.parent.set! x r })

def union (u : UF) (a b : Nat) : Bool × UF :=
  let (ra, u1) := u.find a
  let (rb, u2) := u1.find b
  if ra == rb then (false, u2)
  else
    let sa := u2.size[ra]!
    let sb := u2.size[rb]!
    if sa < sb then
      (true, { parent := u2.parent.set! ra rb, size := u2.size.set! rb (sa + sb) })
    else
      (true, { parent := u2.parent.set! rb ra, size := u2.size.set! ra (sa + sb) })

end UF

structure WEdge where
  u : Nat
  v : Nat
  w : Nat
deriving Inhabited

def genEdges (n m : Nat) : Array WEdge := Id.run do
  let mut s : UInt64 := 0x9E3779B97F4A7C15
  let mut es := Array.mkEmpty m
  for _ in [0:m] do
    s := s * 6364136223846793005 + 1442695040888963407
    let a := (s >>> 33).toNat % n
    s := s * 6364136223846793005 + 1442695040888963407
    let b := (s >>> 33).toNat % n
    s := s * 6364136223846793005 + 1442695040888963407
    es := es.push ⟨a, b, (s >>> 40).toNat % 10000⟩
  return es

def kruskal (n : Nat) (es : Array WEdge) : Nat × Nat := Id.run do
  let sorted := es.qsort fun a b => a.w < b.w || (a.w == b.w && (a.u < b.u || (a.u == b.u && a.v < b.v)))
  let mut uf := UF.create n
  let mut total := 0
  let mut used := 0
  for e in sorted do
    let (merged, uf') := uf.union e.u e.v
    uf := uf'
    if merged then
      total := total + e.w
      used := used + 1
  return (total, used)

def componentCurve (n : Nat) (es : Array WEdge) (step : Nat) : Nat := Id.run do
  let mut uf := UF.create n
  let mut comps := n
  let mut acc := 0
  for i in [0:es.size] do
    let e := es[i]!
    let (merged, uf') := uf.union e.u e.v
    uf := uf'
    if merged then comps := comps - 1
    if i % step == 0 then acc := acc * 31 + comps
  return acc % 1000000007

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 100000
  let t0 ← IO.monoNanosNow
  let es := genEdges n (n * 4)
  let (total, used) := kruskal n es
  let curve := componentCurve n es 1000
  let t1 ← IO.monoNanosNow
  IO.println s!"{total * 1000003 + used * 31 + curve} {used} {t1 - t0}"
  return 0
