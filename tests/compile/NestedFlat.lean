import Leaner.Annot.Expect
structure Ent where
  x : UInt64
  y : UInt64
  vx : UInt64
  vy : UInt64

def stepEnt (f : UInt64) (e : Ent) : Ent :=
  let vx := (e.vx * 5 + e.x + f) &&& 63
  let vy := (e.vy * 3 + e.y + f * 7) &&& 63
  { x := (e.x + vx) &&& 1023, y := (e.y + vy) &&& 1023, vx := vx, vy := vy }

def step (f : UInt64) (w : Array Ent) : Array Ent := w.map (stepEnt f)

def hashW (w : Array Ent) : UInt64 :=
  w.foldl (fun h e => (((h ^^^ e.x) * 31 ^^^ e.y) * 31 ^^^ e.vx) * 31 ^^^ e.vy) 7

def initW (n : Nat) : Array Ent := Id.run do
  let mut w := Array.mkEmpty n
  for i in [0:n] do
    let s := i.toUInt64 * 2654435761
    w := w.push { x := s &&& 1023, y := (s >>> 10) &&& 1023, vx := (s >>> 20) &&& 63, vy := (s >>> 26) &&& 63 }
  return w

@[noinline, expect decl,
  c "^hpl_a[0-9]*_set_bang_u\\(|= hpl_a[0-9]*_set_bang_u\\(" in "ring\\.spec_1\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast$",
  noc "lean_array_|___hpl__k\\(|hpl_[as][0-9]*_box\\(" in "ring\\.spec_1\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast$"] def ring (n F : Nat) : UInt64 := Id.run do
  let mut w := initW n
  let mut hist := Array.replicate 4 w
  let mut acc : UInt64 := 0
  for f in [0:F] do
    w := step f.toUInt64 w
    hist := hist.set! (f % 4) w
    if f % 4 == 3 then
      let mut r := hist[(f + 1) % 4]!
      for g in [f - 2:f + 1] do
        r := step g.toUInt64 r
      acc := acc * 1000003 + hashW r
  return acc * 1000003 + hashW w

@[noinline, expect decl] def rows (n : Nat) : Array (Array UInt64) := Id.run do
  let mut g : Array (Array UInt64) := Array.replicate 5 #[]
  for i in [0:n] do
    g := g.modify (i % 5) (·.push (i.toUInt64 * i.toUInt64))
  return g

@[noinline, expect decl] def rowSums (g : Array (Array UInt64)) (k : Nat) : List UInt64 := Id.run do
  let mut out := []
  for c in [0:k] do
    out := g[c]!.foldl (· + ·) 0 :: out
  return out.reverse

@[noinline, expect decl] def shared (g : Array (Array UInt64)) : Array (Array UInt64) × Array (Array UInt64) :=
  let sh := g
  let a := (g.set! 0 #[1, 2, 3]).modify 1 (·.set! 0 99)
  (a.swapIfInBounds 2 3, sh.pop.push #[7])

@[noinline, expect decl] def floats (n : Nat) : Array (Array Float) :=
  (Array.range n).map fun i => (Array.range (i + 1)).map fun j => i.toFloat / (j.toFloat + 1)

@[noinline, expect decl] def outer (g : Array (Array UInt64)) : Array (Array UInt64) := (g ++ g.reverse).extract 1 6

@[expect run] def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 40
  IO.println s!"ring {ring n 23}"
  let g := rows n
  IO.println s!"rows {g} sums {rowSums g 5} past {rowSums g 7}"
  let (a, b) := shared g
  IO.println s!"shared {a} {b} {g}"
  IO.println s!"floats {(floats 5).map (·.foldl (· + ·) 0)}"
  IO.println s!"outer {outer g}"
