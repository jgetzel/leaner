structure Rng where
  s : UInt64

namespace Rng
def next (r : Rng) : Rng × UInt64 :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  (⟨s⟩, s >>> 33)
end Rng

structure Edge where
  to : Nat
  w : Nat

structure Graph where
  n : Nat
  adj : Array (Array Edge)

def genGraph (n deg : Nat) (seed : UInt64) : Graph := Id.run do
  let mut adj : Array (Array Edge) := Array.replicate n #[]
  let mut r : Rng := ⟨seed⟩
  for u in [0:n] do
    for _ in [0:deg] do
      let (r1, a) := r.next
      let (r2, b) := r1.next
      r := r2
      let v := a.toNat % n
      let w := b.toNat % 100 + 1
      adj := adj.modify u (·.push ⟨v, w⟩)
      adj := adj.modify v (·.push ⟨u, w⟩)
  return { n, adj }

structure Heap where
  data : Array (Nat × Nat) := #[]

namespace Heap

def push (h : Heap) (x : Nat × Nat) : Heap := Id.run do
  let mut a := h.data.push x
  let mut i := a.size - 1
  while i > 0 do
    let p := (i - 1) / 2
    if a[i]!.1 < a[p]!.1 then
      a := a.swapIfInBounds i p
      i := p
    else break
  return ⟨a⟩

def pop? (h : Heap) : Option ((Nat × Nat) × Heap) :=
  let ⟨d⟩ := h
  if d.isEmpty then none else
  let top := d[0]!
  let last := d.back!
  let a0 := d.pop
  if a0.isEmpty then some (top, ⟨a0⟩) else Id.run do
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
    return some (top, ⟨a⟩)

end Heap

def inf : Nat := 1000000000

def relax (es : Array Edge) (d : Nat) (dist : Array Nat) (heap : Heap) : Array Nat × Heap := Id.run do
  let mut dist := dist
  let mut heap := heap
  for e in es do
    let nd := d + e.w
    if nd < dist[e.to]! then
      dist := dist.set! e.to nd
      heap := heap.push (nd, e.to)
  return (dist, heap)

partial def loop (g : Graph) (dist : Array Nat) (heap : Heap) : Array Nat :=
  match heap.pop? with
  | none => dist
  | some ((d, u), heap') =>
    if d > dist[u]! then loop g dist heap'
    else
      let (dist', heap'') := relax g.adj[u]! d dist heap'
      loop g dist' heap''

def dijkstra (g : Graph) (src : Nat) : Array Nat :=
  loop g ((Array.replicate g.n inf).set! src 0) (Heap.push {} (0, src))

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 20000
  let t0 ← IO.monoNanosNow
  let g := genGraph n 4 12345
  let mut h : UInt64 := 1469598103934665603
  let mut reach := 0
  for k in [0:8] do
    let d := dijkstra g (k * 7919 % n)
    for x in d do
      if x < inf then
        reach := reach + 1
        h := (h ^^^ x.toUInt64) * 1099511628211
  let t1 ← IO.monoNanosNow
  IO.println s!"{h} {reach} {t1 - t0}"
  return 0
