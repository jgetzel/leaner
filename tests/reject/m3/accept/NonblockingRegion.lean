import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
structure P where
  x : Float32
  v : Float32
  k : UInt32
  deriving Inhabited
def W : Nat := 8
@[expect decl] def cell (x y : Float32) : Nat := y.toUInt32.toNat * W + x.toUInt32.toNat
@[expect decl] def kindAt (ps : Array P) (x y : Float32) : UInt32 := ps[cell x y]!.k
@[expect decl] def move (ps : Array P) (p : P) : P :=
  if kindAt ps p.x 1.0 == 1 then { p with v := -p.v } else { p with x := p.x + p.v }
@[expect decl] def fall (ps : Array P) : Array P := Id.run do
  let mut ps := ps
  for i in [0:ps.size] do
    let p := ps[i]!
    ps := ps.set! i { p with v := p.v * 0.75 }
  return ps
@[noinline, nonblocking, expect decl] def tick (ps : unique (Array P)) : unique (Array P) := Id.run do
  let mut ps := fall ps
  for i in [W:ps.size] do
    ps := ps.set! i (move ps ps[i]!)
  return ps
@[noinline, expect decl] def frame (ps : Array P) : Array P := tick (copy ps)

@[expect run,
  twin "unique " ", nonblocking" under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := do
  IO.println (frame #[]).size
  let mut ps : Array P := (Array.range 64).map fun i => { x := (i % 8).toFloat32, v := 0.5, k := if i % 5 == 0 then 1 else 0 }
  let ps0 := ps
  for _ in [0:10] do
    ps := frame ps
  IO.println (ps.foldl (fun s p => s + p.x + p.v) 0.0)
  IO.println (ps0.foldl (fun s p => s + p.x + p.v) 0.0)
