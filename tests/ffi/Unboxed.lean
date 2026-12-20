module
public import Leaner.Annot.CLayout

public section

@[unboxed] structure Ent where
  x : Float32
  y : Float32
  vx : Float32
  vy : Float32
  t : Float32
  kind : UInt32
  deriving Inhabited

@[unboxed] structure Named where
  name : String
  hp : UInt32

@[unboxed] structure Duo where
  a : Ent
  b : Ent
  n : UInt32

@[noinline] def step (dt : Float32) (e : Ent) : Ent :=
  { e with x := e.x + e.vx * dt, y := e.y + e.vy * dt, t := e.t - dt }

@[noinline] def stepAll (dt : Float32) (es : Array Ent) : Array Ent := Id.run do
  let mut es := es
  for i in [0:es.size] do
    es := es.set! i (step dt es[i]!)
  return es

@[noinline] def last (es : Array Ent) : Ent := Id.run do
  let mut b : Ent := { x := 0, y := 0, vx := 0, vy := 0, t := -1000, kind := 0 }
  for e in es do
    if e.t > b.t then b := e
  return b

@[noinline] def firstOf (es : Array Ent) (k : UInt32) (i : Nat) : Option Ent :=
  if h : i < es.size then
    if es[i].kind == k then some es[i] else firstOf es k (i + 1)
  else none

@[noinline] def firstFor (es : Array Ent) (k : UInt32) : Option Ent := Id.run do
  for e in es do
    if e.kind == k then return some e
  return none

@[noinline] def swap (d : Duo) : Duo := { d with a := d.b, b := d.a, n := d.n + 1 }

@[noinline] def rename (n : Named) (s : String) : Named := { n with name := n.name ++ s, hp := n.hp + 1 }

@[noinline] def spawn (n : Nat) : Array Ent := Id.run do
  let mut es : Array Ent := Array.mkEmpty n
  for i in [0:n] do
    let f := i.toFloat32
    es := es.push { x := f, y := 2 * f, vx := 1, vy := -1, t := f / 4, kind := i.toUInt32 % 5 }
  return es

def bounce (p v dt : Float32) : Float32 × Float32 :=
  let q := p + v * dt
  if q < 0.0 then (-q, -v) else if q >= 40.0 then (80.0 - q, -v) else (q, v)

@[noinline] def bounceAll (dt : Float32) (es : Array Ent) : Array Ent :=
  es.map fun e =>
    let (x, vx) := bounce e.x e.vx dt
    let (y, vy) := bounce e.y e.vy dt
    { e with x := x, y := y, vx := vx, vy := vy }

@[noinline] def frame (dt : Float32) (es : Array Ent) : Array Ent := stepAll dt (bounceAll dt es)

def resize (es : Array Ent) (k : Nat) : Array Ent := Id.run do
  let mut r := Array.replicate k (default : Ent)
  for i in [0 : min es.size r.size] do
    r := r.set! i es[i]!
  return r

def main : IO Unit := do
  let es := frame 0.5 (frame 0.5 (spawn 100))
  IO.println s!"{(resize #[] 3).size} {(resize es 3)[2]!.x}"
  let b := last es
  IO.println s!"{es.size} {b.x} {b.y} {b.t} {b.kind}"
  match firstOf es 3 0 with
  | some e => IO.println s!"first {e.x} {e.kind}"
  | none => IO.println "none"
  IO.println (match firstOf es 9 0 with | some _ => "some" | none => "none")
  match firstFor es 3 with
  | some e => IO.println s!"firstFor {e.x} {e.kind}"
  | none => IO.println "none"
  IO.println (match firstFor es 9 with | some _ => "some" | none => "none")
  let d := swap { a := es[1]!, b := es[2]!, n := 7 }
  IO.println s!"{d.a.x} {d.b.x} {d.n}"
  let n := rename (rename { name := "a", hp := 1 } "b") "c"
  IO.println s!"{n.name} {n.hp}"
