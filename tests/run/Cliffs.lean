structure Body where
  x : Float
  v : Float
  m : Float

partial def advance (dt : Float) : List Body → List Body
  | [] => []
  | b :: bs =>
    let bs' := bs.map fun c => { c with v := c.v + dt * b.m }
    if bs.reverse.isEmpty != bs'.isEmpty then [] else
    { b with x := b.x + b.v * dt } :: advance dt bs'

def calm (n : Nat) (a : Float) : Float := Id.run do
  let mut s := a
  for i in [0:n] do s := s + i.toFloat * 0.5
  return s

@[noinline] def move (b : Body) (dx : Float) : Body := { b with x := b.x + dx }

@[noinline] def inRef (n : Nat) (r : IO.Ref Body) : IO Unit := do
  for i in [0:n] do
    r.modify fun b => move b (i.toFloat * b.v)

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!
  let mut bs := (List.range 5).map fun i => ({ x := i.toFloat, v := 0, m := 1 } : Body)
  for _ in [0:n] do bs := advance 0.01 bs
  IO.println (bs.foldl (fun s b => s + b.x) 0 + calm n 1)
  let r ← IO.mkRef ({ x := 0, v := 0.5, m := 1 } : Body)
  inRef n r
  IO.println (← r.get).x
