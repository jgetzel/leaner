module
public import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.CLayout

public section

@[c_layout] structure Entity where
  x : Float32
  y : Float32
  vx : Float32
  vy : Float32
  hp : UInt32
  kind : UInt8
  deriving Inhabited

@[c_layout] structure St where
  rng : UInt64
  frame : UInt64

def W : Float32 := 1000.0
def G : Nat := 64
def CELL : Float32 := W / 64.0
def R2 : Float32 := 9.0

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
def unit (s : UInt64) : Float32 := ((s >>> 40).toFloat32) / 16777216.0

def spawn (s : UInt64) : Entity × UInt64 :=
  let s1 := next s
  let s2 := next s1
  let s3 := next s2
  let s4 := next s3
  let s5 := next s4
  let k := ((s5 >>> 33) % 4).toUInt8
  ({ x := unit s1 * W, y := unit s2 * W, vx := (unit s3 - 0.5) * 120.0, vy := (unit s4 - 0.5) * 120.0,
     hp := 60 + 20 * k.toUInt32, kind := k }, s5)

@[noinline] def spawnTo (n : Nat) (es : unique (Array Entity)) (s : UInt64) : unique (Array Entity) × UInt64 := Id.run do
  let mut es := es
  let mut s := s
  while es.size < n do
    let (e, s') := spawn s
    es := es.push e
    s := s'
  return (es, s)

def bounce (p v dt : Float32) : Float32 × Float32 :=
  let q := p + v * dt
  if q < 0.0 then (-q, -v) else if q >= W then (2.0 * W - q, -v) else (q, v)

@[noinline] def integrate (dt : Float32) (es : unique (Array Entity)) : unique (Array Entity) :=
  es.map fun e =>
    let (x, vx) := bounce e.x e.vx dt
    let (y, vy) := bounce e.y e.vy dt
    { e with x := x, y := y, vx := vx, vy := vy }

def cellOf (e : Entity) : Nat :=
  min (G - 1) (e.x / CELL).toUInt64.toNat * G + min (G - 1) (e.y / CELL).toUInt64.toNat

def broadPhase (es : Array Entity) : Array UInt32 := Id.run do
  let cells := es.map cellOf
  let mut start := Array.replicate (G * G + 1) 0
  for c in cells do
    start := start.modify (c + 1) (· + 1)
  for i in [0:G * G] do
    let s := start[i]!
    start := start.modify (i + 1) (· + s)
  let mut pos := start
  let mut order := Array.replicate es.size 0
  for i in [0:es.size] do
    let c := cells[i]!
    order := order.set! pos[c]! i
    pos := pos.modify c (· + 1)
  let mut dmg := Array.replicate es.size (0 : UInt32)
  for c in [0:G * G] do
    let hi := start[c + 1]!
    for a in [start[c]!:hi] do
      let ea := es[order[a]!]!
      for b in [a + 1:hi] do
        let eb := es[order[b]!]!
        let dx := ea.x - eb.x
        let dy := ea.y - eb.y
        if dx * dx + dy * dy < R2 then
          dmg := dmg.modify order[a]! (· + 1)
          dmg := dmg.modify order[b]! (· + 1)
  return dmg

@[noinline] def applyDamage (es : Array Entity) (dmg : Array UInt32) : unique (Array Entity) :=
  (Array.zipWith (fun e d => { e with hp := if e.hp > d then e.hp - d else 0 }) es dmg).filter (·.hp > 0)

@[noinline] def stepFrame (dt : Float32) (s : St) (es : unique (Array Entity)) : St × unique (Array Entity) :=
  let n := es.size
  let es := integrate dt es
  let es := applyDamage es (broadPhase es)
  let (es, rng) := spawnTo n es s.rng
  ({ rng := rng, frame := s.frame + 1 }, es)

@[noinline, c_callback update_cb]
def update (s : St) (dt : Float32) (es : unique (Array Entity)) : St × unique (Array Entity) :=
  stepFrame dt s es

end
