import Std.Data.HashMap

structure Ent where
  x : Float32
  y : Float32
  vx : Float32
  vy : Float32
  t : Float32
  kind : UInt32
  deriving Inhabited

def LW : Nat := 80
def LH : Nat := 18
def T : Float32 := 32.0
def BS : Float32 := 6.0
def DT : Float32 := 1.0 / 120.0

def rnd (r : UInt32) : UInt32 :=
  let r := r ^^^ (r <<< 13)
  let r := r ^^^ (r >>> 17)
  r ^^^ (r <<< 5)

def unit (r : UInt32) : Float32 := (r >>> 8).toFloat32 / 16777216.0

def solidTile (c r : Nat) : Bool := (r >= 16 && c % 20 < 17) || (r == 11 && c % 16 < 5) || (r >= 13 && c % 32 == 30)

def mkTiles : ByteArray := ByteArray.mk ((Array.range (LW * LH)).map fun i => if solidTile (i % LW) (i / LW) then 1 else 0)

def tileIx (x y : Float32) : Nat := (y / T).toUInt32.toNat * LW + (x / T).toUInt32.toNat

def solid (tiles : ByteArray) (x y : Float32) : Bool :=
  if x < 0.0 || x >= LW.toFloat32 * T then true
  else if y < 0.0 then false
  else tiles[tileIx x y]?.getD 0 == 1

def tileLeft (v : Float32) : Float32 := (v / T).floor * T

def spawnBall (r : UInt32) : Ent :=
  let r1 := rnd r
  let r2 := rnd r1
  { x := unit r * (LW.toFloat32 * T - BS), y := unit r1 * 160.0, vx := (unit r2 - 0.5) * 240.0, vy := 0.0, t := unit (rnd r2), kind := 8 }

def ball (tiles : ByteArray) (e : Ent) (r : UInt32) : Ent :=
  let vy := min 900.0 (e.vy + 900.0 * DT)
  let nx := e.x + e.vx * DT
  let hitx := solid tiles (if e.vx > 0.0 then nx + BS else nx) (e.y + BS * 0.5)
  let x := if hitx then e.x else nx
  let vx := if hitx then -e.vx else e.vx
  let ny := e.y + vy * DT
  if ny > LH.toFloat32 * T then { spawnBall r with t := e.t }
  else if vy > 0.0 && solid tiles (x + BS * 0.5) (ny + BS) then
    { e with x := x, y := tileLeft (ny + BS) - BS, vx := vx, vy := -(250.0 + unit r * 350.0) }
  else if vy < 0.0 && solid tiles (x + BS * 0.5) ny then { e with x := x, vx := vx, vy := 0.0 }
  else { e with x := x, y := ny, vx := vx, vy := vy }

def fnv4 (h : UInt64) (v : UInt32) : UInt64 :=
  let p : UInt64 := 1099511628211
  let h := (h ^^^ (v &&& 255).toUInt64) * p
  let h := (h ^^^ ((v >>> 8) &&& 255).toUInt64) * p
  let h := (h ^^^ ((v >>> 16) &&& 255).toUInt64) * p
  (h ^^^ (v >>> 24).toUInt64) * p

structure Part where
  px : Float32
  py : Float32
  pz : Float32
  vx : Float32
  vy : Float32
  vz : Float32
  deriving Inhabited

structure World where
  tiles : ByteArray := mkTiles
  balls : Array Ent
  heat : Array Float32
  rng : UInt32 := 2463534242
  energy : Float32 := 0.0
  drawn : UInt64 := 14695981039346656037
  rng2 : UInt32 := 88172645
  extra : UInt64 := 0
  prev : Array Ent := #[]
  pairs : Array (UInt32 × UInt32) := #[]
  crowd : Array Ent := #[]
  ids : Array UInt32 := #[]
  byId : Std.HashMap UInt32 Ent := {}
  parts : Array Part := #[]

def roll : StateM UInt32 UInt32 := modifyGet fun r => let r := rnd r; (r, r)

def stress (w : World) : World :=
  let (balls, rng) := (w.balls.mapM (m := StateM UInt32) fun e => do
    let r ← roll
    return if e.kind == 8 then ball w.tiles e r else spawnBall r).run w.rng
  { w with balls := balls, rng := rng }

def warm (w : World) : World :=
  { w with heat := Array.zipWith (fun h e => h * 0.98 + e.vy.abs * DT) w.heat w.balls }

def stats (w : World) : World :=
  { w with energy := w.heat.foldl (· + ·) 0.0 }

def render (w : World) : World :=
  { w with drawn := w.balls.foldl (fun h e => fnv4 (fnv4 h e.x.toBits) e.y.toBits) w.drawn }

def close (a b : Ent) : Bool :=
  let dx := a.x - b.x
  let dy := a.y - b.y
  dx * dx + dy * dy < BS * BS

inductive QT where
  | leaf (ids : Array Nat)
  | node (a b c d : QT)

def QT.build (balls : Array Ent) (ids : Array Nat) (x0 y0 x1 y1 : Float32) : Nat → QT
  | 0 => .leaf ids
  | fuel + 1 =>
    if ids.size <= 8 then .leaf ids
    else
      let mx := (x0 + x1) * 0.5
      let my := (y0 + y1) * 0.5
      let quad (right down : Bool) := ids.filter fun i => (balls[i]!.x >= mx) == right && (balls[i]!.y >= my) == down
      .node (build balls (quad false false) x0 y0 mx my fuel) (build balls (quad true false) mx y0 x1 my fuel)
            (build balls (quad false true) x0 my mx y1 fuel) (build balls (quad true true) mx my x1 y1 fuel)

def QT.count (balls : Array Ent) (i : Nat) (e : Ent) : QT → Float32 → Float32 → Float32 → Float32 → Nat
  | .leaf ids, _, _, _, _ => ids.foldl (fun n j => if j > i && close e balls[j]! then n + 1 else n) 0
  | .node a b c d, x0, y0, x1, y1 =>
    let mx := (x0 + x1) * 0.5
    let my := (y0 + y1) * 0.5
    let l := e.x - BS < mx
    let r := e.x + BS >= mx
    let u := e.y - BS < my
    let v := e.y + BS >= my
    (if l && u then count balls i e a x0 y0 mx my else 0) + (if r && u then count balls i e b mx y0 x1 my else 0) +
    (if l && v then count balls i e c x0 my mx y1 else 0) + (if r && v then count balls i e d mx my x1 y1 else 0)

def trees (w : World) : World :=
  let n := w.balls.size
  let t := QT.build w.balls (Array.range n) 0.0 0.0 2560.0 640.0 10
  let c := (Array.range n).foldl (fun c i => c + t.count w.balls i w.balls[i]! 0.0 0.0 2560.0 640.0) 0
  { w with extra := w.extra + c.toUInt64 }

def GW : Nat := 162

def cellOf (e : Ent) : Nat := ((e.y / 16.0).toUInt32.toNat + 1) * GW + (e.x / 16.0).toUInt32.toNat + 1

def findPairs (w : World) : World :=
  let grid := w.balls.size.fold (fun i _ g => g.modify (cellOf w.balls[i]!) (·.push i)) (Array.replicate (GW * 42) (#[] : Array Nat))
  let pairs := Id.run do
    let mut ps : Array (UInt32 × UInt32) := #[]
    for i in [0:w.balls.size] do
      let e := w.balls[i]!
      let c := cellOf e
      for dy in [0:3] do
        for dx in [0:3] do
          for j in grid[c + dy * GW + dx - GW - 1]! do
            if j > i && close e w.balls[j]! then ps := ps.push (i.toUInt32, j.toUInt32)
    return ps
  { w with pairs := pairs }

def resolve (w : World) : World :=
  { w with extra := w.pairs.foldl (fun s (i, j) => s + i.toUInt64 * 31 + j.toUInt64 + 1) w.extra }

def spawnMany (n : Nat) (r : UInt32) : Array Ent × UInt32 :=
  ((Array.range n).mapM (m := StateM UInt32) fun _ => do let r ← roll; return spawnBall r).run r

def churn (w : World) : World := Id.run do
  let mut r := w.rng2
  let mut out : Array Ent := Array.mkEmpty w.crowd.size
  let mut dead := 0
  let mut s : UInt64 := 0
  for e in w.crowd do
    r := rnd r
    if rnd r % 16 == 0 then dead := dead + 1
    else out := out.push (ball w.tiles e r)
  for _ in [0:dead] do
    r := rnd r
    let e := spawnBall r
    s := s + e.x.toBits.toUInt64
    out := out.push e
  return { w with crowd := out, rng2 := r, extra := w.extra + s + dead.toUInt64 }

def idOf (i : Nat) : UInt32 := rnd (rnd (i.toUInt32 + 1))

def lookups (w : World) : World := Id.run do
  let mut m := w.byId
  let mut r := w.rng2
  let mut s : UInt64 := 0
  let n := w.ids.size
  for i in [0:n] do
    r := rnd r
    let other := w.ids[(i * 17 + 3) % n]!
    s := s + ((m[other]?).map fun e => e.x.toBits.toUInt64).getD 0
    let id := w.ids[i]!
    match m[id]? with
    | some e => m := m.insert id (if e.kind == 8 then ball w.tiles e r else spawnBall r)
    | none => pure ()
  return { w with byId := m, rng2 := r, extra := w.extra + s }

def snapshot (w : World) : World := { w with prev := w.balls }

def interp (w : World) : World := Id.run do
  let mut h := w.extra
  for i in [0:w.balls.size] do
    let p := w.prev[i]!
    let c := w.balls[i]!
    h := fnv4 (fnv4 h ((p.x + c.x) * 0.5).toBits) ((p.y + c.y) * 0.5).toBits
  return { w with extra := h }

def stepPart (p : Part) : Part :=
  let vy := p.vy - 9.75 * DT
  let py := p.py + vy * DT
  if py < 0.0 then { px := p.px + p.vx * DT, py := -py, pz := p.pz + p.vz * DT, vx := p.vx, vy := -vy * 0.5, vz := p.vz }
  else { px := p.px + p.vx * DT, py := py, pz := p.pz + p.vz * DT, vx := p.vx, vy := vy, vz := p.vz }

def particles (w : World) : World := { w with parts := w.parts.map stepPart }

def mkParts (n : Nat) (r : UInt32) : Array Part :=
  ((Array.range n).mapM (m := StateM UInt32) fun _ => do
    let a ← roll; let b ← roll; let c ← roll; let d ← roll; let e ← roll; let f ← roll
    return { px := unit a * 100.0, py := unit b * 100.0, pz := unit c * 100.0,
             vx := (unit d - 0.5) * 20.0, vy := (unit e - 0.5) * 20.0, vz := (unit f - 0.5) * 20.0 : Part }).run' r

def partSum (ps : Array Part) : UInt64 :=
  ps.foldl (fun s p => s + p.px.toBits.toUInt64 + p.py.toBits.toUInt64 + p.pz.toBits.toUInt64 + p.vx.toBits.toUInt64 + p.vy.toBits.toUInt64 + p.vz.toBits.toUInt64) 0

inductive Feature where
  | base | trees | pairs | churn | hashmap | interp | simd
  deriving BEq

def Feature.ofString? : String → Option Feature
  | "base" => some .base | "trees" => some .trees | "pairs" => some .pairs | "churn" => some .churn | "hashmap" => some .hashmap
  | "interp" => some .interp | "simd" => some .simd | _ => none

def baseSystems : List (World → World) := [stress, warm, stats, render]

def Feature.run (f : Feature) (w : World) : World :=
  match f with
  | .trees => _root_.trees w
  | .pairs => resolve (findPairs w)
  | .churn => _root_.churn w
  | .hashmap => lookups w
  | .interp => _root_.interp w
  | .simd => particles w
  | .base => w

def frame (f : Feature) (w : World) : World :=
  let w := if f == .interp then snapshot w else w
  Feature.run f (baseSystems.foldl (fun w sys => sys w) w)

def main (args : List String) : IO UInt32 := do
  let k := (args[0]? >>= String.toNat?).getD 1000
  let steps := (args[1]? >>= String.toNat?).getD 100
  let some feat := Feature.ofString? (args[2]?.getD "base") | IO.eprintln "unknown feature"; return 2
  let mut w : World := { balls := Array.replicate k { x := 0.0, y := 0.0, vx := 0.0, vy := 0.0, t := 0.0, kind := 0 }, heat := Array.replicate k 0.0 }
  match feat with
  | .churn => let (c, r) := spawnMany k w.rng2; w := { w with crowd := c, rng2 := r }
  | .hashmap =>
    let (es, r) := spawnMany k w.rng2
    w := { w with ids := (Array.range k).map idOf, rng2 := r, byId := (Array.range k).foldl (fun m i => m.insert (idOf i) es[i]!) {} }
  | .simd => w := { w with parts := mkParts (32 * k) w.rng2 }
  | _ => pure ()
  for _ in [0:steps] do
    w := frame feat w
  let extra := if feat == .simd then partSum w.parts else w.extra
  if feat == .base then IO.println s!"{w.drawn} {w.energy.toBits}"
  else IO.println s!"{w.drawn} {w.energy.toBits} {extra}"
  return 0
