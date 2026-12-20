@[extern "recupd_count"] opaque allocCount (which : UInt8) : IO UInt64

structure Ent where
  x : Float32
  y : Float32
  kind : UInt32
  deriving Inhabited

structure World where
  ents : Array Ent
  heat : Array Float
  tick : UInt32
  score : UInt64
  name : String

structure Scene where
  world : World
  cam : Float
  frame : UInt32

structure Game where
  scene : Scene
  hud : Array UInt32
  level : UInt32

@[noinline] def mkWorld (k : UInt32) : World := Id.run do
  let mut ents : Array Ent := #[]
  let mut heat : Array Float := #[]
  for i in [0:16] do
    ents := ents.push { x := i.toFloat32, y := 1.0, kind := k + i.toUInt32 }
    heat := heat.push i.toFloat
  return { ents, heat, tick := k, score := 0, name := "w" }

@[noinline] def mkGame (k : UInt32) : Game :=
  { scene := { world := mkWorld k, cam := 0.5, frame := 0 }, hud := #[k, 2, 3, 4], level := 1 }

@[noinline] def World.sum (w : World) : UInt32 := Id.run do
  let mut s := w.tick * 31 + w.score.toUInt32 + w.name.length.toUInt32
  for e in w.ents do s := s * 31 + e.kind + e.x.toUInt32 + e.y.toUInt32
  for h in w.heat do s := s * 31 + h.toUInt32
  return s * 31 + (w.ents.size + 100 * w.heat.size).toUInt32

@[noinline] def Game.sum (g : Game) : UInt32 := Id.run do
  let mut s := g.scene.world.sum * 31 + g.scene.frame + g.scene.cam.toUInt32 + g.level
  for h in g.hud do s := s * 31 + h
  return s

@[noinline] def step (w : World) : World :=
  let j := w.tick.toNat % w.ents.size
  let e := w.ents[j]!
  { w with ents := w.ents.set! j { e with x := e.x + 1.0 }, tick := w.tick + 1 }

-- case scalar
@[noinline] def scalar (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for _ in [0:n] do w := { w with tick := w.tick + 1, score := w.score + 3 }
  return w

-- case arrPush
@[noinline] def arrPush (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for _ in [0:n] do w := { w with heat := (w.heat.push w.tick.toFloat).pop, tick := w.tick + 1 }
  return w

-- case arrSet
@[noinline] def arrSet (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for i in [0:n] do
    let j := i % w.ents.size
    let e := w.ents[j]!
    w := { w with ents := w.ents.set! j { e with x := e.x + 1.0, kind := e.kind + 1 } }
  return w

-- case arrModify
@[noinline] def arrModify (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for i in [0:n] do
    w := { w with ents := w.ents.modify (i % 16) fun e => { e with x := e.x + 1.0, kind := e.kind + 1 } }
  return w

-- case arrMapScalar
@[noinline] def arrMapScalar (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for _ in [0:n] do w := { w with heat := w.heat.map (· * 0.5 + 1.0) }
  return w

-- case arrMapStruct
@[noinline] def arrMapStruct (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for _ in [0:n] do w := { w with ents := w.ents.map fun e => { e with y := e.y * 0.5 + 1.0, kind := e.kind + 1 } }
  return w

-- case nest2Scalar
@[noinline] def nest2Scalar (n : Nat) (s : Scene) : Scene := Id.run do
  let mut s := s
  for _ in [0:n] do s := { s with world.tick := s.world.tick + 1, frame := s.frame + 2 }
  return s

-- case nest2Set
@[noinline] def nest2Set (n : Nat) (s : Scene) : Scene := Id.run do
  let mut s := s
  for i in [0:n] do
    let j := i % s.world.ents.size
    let e := s.world.ents[j]!
    s := { s with world.ents := s.world.ents.set! j { e with x := e.x + 1.0 } }
  return s

-- case nest2Map
@[noinline] def nest2Map (n : Nat) (s : Scene) : Scene := Id.run do
  let mut s := s
  for _ in [0:n] do s := { s with world := { s.world with heat := s.world.heat.map (· * 0.5 + 1.0) }, frame := s.frame + 1 }
  return s

-- case nest3Scalar
@[noinline] def nest3Scalar (n : Nat) (g : Game) : Game := Id.run do
  let mut g := g
  for _ in [0:n] do g := { g with scene.world.tick := g.scene.world.tick + 1, level := g.level + 1 }
  return g

-- case nest3Set
@[noinline] def nest3Set (n : Nat) (g : Game) : Game := Id.run do
  let mut g := g
  for i in [0:n] do
    let j := i % g.scene.world.ents.size
    let e := g.scene.world.ents[j]!
    g := { g with scene.world.ents := g.scene.world.ents.set! j { e with x := e.x + 1.0 }, hud := g.hud.set! 0 e.kind }
  return g

-- case viaFn
@[noinline] def viaFn (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for _ in [0:n] do w := step w
  return w

-- case viaFnNested
@[noinline] def gstep (g : Game) : Game := { g with scene.world := step g.scene.world, level := g.level + 1 }
@[noinline] def viaFnNested (n : Nat) (g : Game) : Game := Id.run do
  let mut g := g
  for _ in [0:n] do g := gstep g
  return g

-- case viaClosure
@[noinline] def iter (f : World → World) (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for _ in [0:n] do w := f w
  return w
@[noinline] def viaClosure (n : Nat) (k : UInt64) (w : World) : World :=
  iter (fun w => let w := step w; { w with score := w.score + k }) n w

-- case viaList
def sysTick (w : World) : World := { w with tick := w.tick + 1 }
def sysHeat (w : World) : World := { w with heat := w.heat.map (· * 0.5 + 1.0) }
def systems : List (World → World) := [step, sysTick, sysHeat]
@[noinline] def viaList (n : Nat) (w : World) : World := Id.run do
  let mut w := w
  for _ in [0:n] do w := systems.foldl (fun w sys => sys w) w
  return w

-- case viaStateM
def frameM : StateM World Unit := do
  modify step
  let w ← get
  set { w with score := w.score + 1 }
  modify fun w => { w with heat := w.heat.set! 0 w.tick.toFloat }
@[noinline] def framesM (n : Nat) : StateM World Unit := do
  for _ in [0:n] do frameM
@[noinline] def viaStateM (n : Nat) (w : World) : World := ((framesM n).run w).2

-- case viaRefModify
@[noinline] def viaRefModify (n : Nat) (r : IO.Ref World) : IO Unit := do
  for _ in [0:n] do r.modify step

-- case viaRefGetSet
@[noinline] def viaRefGetSet (n : Nat) (r : IO.Ref World) : IO Unit := do
  for _ in [0:n] do
    let w ← r.get
    r.set (step w)

-- case viaUnknown
@[noinline] def viaUnknown (n : Nat) (rs : IO.Ref World × IO.Ref World) : IO Unit := do
  for i in [0:n] do (if i % 2 == 0 then rs.1 else rs.2).modify step

-- case sharedScalar
@[noinline] def sharedScalar (n : Nat) (w : World) : UInt32 := Id.run do
  let mut acc := 0
  for i in [0:n] do
    let w2 := { w with tick := w.tick + i.toUInt32 }
    acc := acc * 3 + w2.sum
  return acc + w.sum

-- case sharedSet
@[noinline] def sharedSet (n : Nat) (w : World) : UInt32 := Id.run do
  let mut acc := 0
  for _ in [0:n] do
    let w2 := step w
    acc := acc * 3 + w2.sum
  return acc + w.sum

@[noinline] def run_scalar (n : Nat) : IO UInt32 := do
  return (scalar n (mkWorld 1)).sum

@[noinline] def run_arrPush (n : Nat) : IO UInt32 := do
  return (arrPush n (mkWorld 2)).sum

@[noinline] def run_arrSet (n : Nat) : IO UInt32 := do
  return (arrSet n (mkWorld 3)).sum

@[noinline] def run_arrModify (n : Nat) : IO UInt32 := do
  return (arrModify n (mkWorld 4)).sum

@[noinline] def run_arrMapScalar (n : Nat) : IO UInt32 := do
  return (arrMapScalar n (mkWorld 5)).sum

@[noinline] def run_arrMapStruct (n : Nat) : IO UInt32 := do
  return (arrMapStruct n (mkWorld 6)).sum

@[noinline] def run_nest2Scalar (n : Nat) : IO UInt32 := do
  return (nest2Scalar n (mkGame 7).scene).world.sum

@[noinline] def run_nest2Set (n : Nat) : IO UInt32 := do
  return (nest2Set n (mkGame 8).scene).world.sum

@[noinline] def run_nest2Map (n : Nat) : IO UInt32 := do
  return (nest2Map n (mkGame 9).scene).world.sum

@[noinline] def run_nest3Scalar (n : Nat) : IO UInt32 := do
  return (nest3Scalar n (mkGame 10)).sum

@[noinline] def run_nest3Set (n : Nat) : IO UInt32 := do
  return (nest3Set n (mkGame 11)).sum

@[noinline] def run_viaFn (n : Nat) : IO UInt32 := do
  return (viaFn n (mkWorld 12)).sum

@[noinline] def run_viaFnNested (n : Nat) : IO UInt32 := do
  return (viaFnNested n (mkGame 13)).sum

@[noinline] def run_viaClosure (n : Nat) : IO UInt32 := do
  return (viaClosure n n.toUInt64 (mkWorld 14)).sum

@[noinline] def run_viaList (n : Nat) : IO UInt32 := do
  return (viaList n (mkWorld 15)).sum

@[noinline] def run_viaStateM (n : Nat) : IO UInt32 := do
  return (viaStateM n (mkWorld 16)).sum

@[noinline] def run_viaRefModify (n : Nat) : IO UInt32 := do
  let r ← IO.mkRef (mkWorld 17)
  viaRefModify n r
  return (← r.get).sum

@[noinline] def run_viaRefGetSet (n : Nat) : IO UInt32 := do
  let r ← IO.mkRef (mkWorld 18)
  viaRefGetSet n r
  return (← r.get).sum

@[noinline] def run_viaUnknown (n : Nat) : IO UInt32 := do
  let rs := (← IO.mkRef (mkWorld 21), ← IO.mkRef (mkWorld 22))
  viaUnknown n rs
  return (← rs.1.get).sum + (← rs.2.get).sum

@[noinline] def run_sharedScalar (n : Nat) : IO UInt32 := do
  return sharedScalar n (mkWorld 19)

@[noinline] def run_sharedSet (n : Nat) : IO UInt32 := do
  return sharedSet n (mkWorld 20)

@[noinline] def runCase (i n : Nat) : IO UInt32 :=
  match i with
  | 0 => run_scalar n
  | 1 => run_arrPush n
  | 2 => run_arrSet n
  | 3 => run_arrModify n
  | 4 => run_arrMapScalar n
  | 5 => run_arrMapStruct n
  | 6 => run_nest2Scalar n
  | 7 => run_nest2Set n
  | 8 => run_nest2Map n
  | 9 => run_nest3Scalar n
  | 10 => run_nest3Set n
  | 11 => run_viaFn n
  | 12 => run_viaFnNested n
  | 13 => run_viaClosure n
  | 14 => run_viaList n
  | 15 => run_viaStateM n
  | 16 => run_viaRefModify n
  | 17 => run_viaRefGetSet n
  | 18 => run_sharedScalar n
  | 19 => run_sharedSet n
  | 20 => run_viaUnknown n
  | _ => return 0

def names : Array String := #["scalar", "arrPush", "arrSet", "arrModify", "arrMapScalar", "arrMapStruct", "nest2Scalar", "nest2Set", "nest2Map", "nest3Scalar", "nest3Set", "viaFn", "viaFnNested", "viaClosure", "viaList", "viaStateM", "viaRefModify", "viaRefGetSet", "sharedScalar", "sharedSet", "viaUnknown"]

def allocsNow : IO (Int × Int) := do
  return (((← allocCount 0) + (← allocCount 2)).toNat, ((← allocCount 1) + (← allocCount 3)).toNat)

def main (args : List String) : IO Unit := do
  let n := 1000
  for i in [0:names.size] do
    let name := names[i]!
    let run := runCase i
    let _ ← run n
    let (a0, b0) ← allocsNow
    let r1 ← run n
    let (a1, b1) ← allocsNow
    let r2 ← run (2 * n)
    let (a2, b2) ← allocsNow
    if args.isEmpty then IO.println s!"{name} {r1} {r2}"
    else IO.println s!"recupd case={name} updates={n} allocs={(a2 - a1) - (a1 - a0)} bytes={(b2 - b1) - (b1 - b0)}"
