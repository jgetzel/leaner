import Leaner.Annot.Expect
structure E where
  x : Float
  hp : UInt32

def mk (n : Nat) : Array E := (Array.range n).map fun i => { x := i.toFloat, hp := (i % 5).toUInt32 + 1 }
def sumE (es : Array E) : Float := es.foldl (fun a e => a + e.x + e.hp.toFloat * 1000) 0

@[noinline, expect decl] def damage (es : Array E) (d : Array UInt32) : Array E :=
  (Array.zipWith (fun e k => { e with hp := if e.hp > k then e.hp - k else 0 }) es d).filter (·.hp > 0)

@[noinline, expect decl, noc "(lean|hpl)_alloc_ctor" in "^(.*counting\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?)$"]
def counting (cells : Array Nat) : Array Nat := Id.run do
  let mut pos := Array.replicate 5 0
  let mut order := Array.replicate cells.size 0
  for i in [0:cells.size] do
    let c := cells[i]! % 5
    order := order.set! i pos[c]!
    pos := pos.modify c (· + 1)
  return order ++ pos

@[expect run]
def main : IO Unit := do
  for (n, m) in [(0, 0), (3, 0), (0, 3), (7, 4), (4, 7), (10, 10)] do
    let es := mk n
    for k in [0, 1, 9] do
      let d := Array.replicate m (k.toUInt32)
      IO.println s!"{n} {m} k={k}: {(damage es d).size} {sumE (damage es d)} shared {sumE es} {(damage es d).size}"
  IO.println s!"{counting #[]} {counting #[3]} {counting ((Array.range 12).map (· * 7))}"
