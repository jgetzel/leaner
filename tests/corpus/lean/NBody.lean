import Leaner.Annot.Expect
structure Body where
  x : Float
  y : Float
  z : Float
  vx : Float
  vy : Float
  vz : Float
  mass : Float
deriving Inhabited

def pi : Float := 3.141592653589793
def solarMass : Float := 4 * pi * pi
def dpy : Float := 365.24

def initBodies : Array Body :=
  let sun : Body := ⟨0, 0, 0, 0, 0, 0, solarMass⟩
  #[sun,
    ⟨4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
     1.66007664274403694e-03*dpy, 7.69901118419740425e-03*dpy, -6.90460016972063023e-05*dpy,
     9.54791938424326609e-04*solarMass⟩,
    ⟨8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
     -2.76742510726862411e-03*dpy, 4.99852801234917238e-03*dpy, 2.30417297573763929e-05*dpy,
     2.85885980666130812e-04*solarMass⟩,
    ⟨1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
     2.96460137564761618e-03*dpy, 2.37847173959480950e-03*dpy, -2.96589568540237556e-05*dpy,
     4.36624404335156298e-05*solarMass⟩,
    ⟨1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
     2.68067772490389322e-03*dpy, 1.62824170038242295e-03*dpy, -9.51592254519715870e-05*dpy,
     5.15138902046611451e-05*solarMass⟩]

def offsetMomentum (bs : Array Body) : Array Body := Id.run do
  let mut px := 0.0
  let mut py := 0.0
  let mut pz := 0.0
  for b in bs do
    px := px + b.vx * b.mass
    py := py + b.vy * b.mass
    pz := pz + b.vz * b.mass
  let s := bs[0]!
  bs.set! 0 { s with vx := -px / solarMass, vy := -py / solarMass, vz := -pz / solarMass }

def advance (bs : Array Body) (dt : Float) : Array Body := Id.run do
  let mut bs := bs
  let n := bs.size
  for i in [0:n] do
    for j in [i+1:n] do
      let bi := bs[i]!
      let bj := bs[j]!
      let dx := bi.x - bj.x
      let dy := bi.y - bj.y
      let dz := bi.z - bj.z
      let d2 := dx*dx + dy*dy + dz*dz
      let mag := dt / (d2 * d2.sqrt)
      let mj := bj.mass * mag
      let mi := bi.mass * mag
      bs := bs.set! i { bi with vx := bi.vx - dx * mj, vy := bi.vy - dy * mj, vz := bi.vz - dz * mj }
      bs := bs.set! j { bj with vx := bj.vx + dx * mi, vy := bj.vy + dy * mi, vz := bj.vz + dz * mi }
  for i in [0:n] do
    let b := bs[i]!
    bs := bs.set! i { b with x := b.x + dt * b.vx, y := b.y + dt * b.vy, z := b.z + dt * b.vz }
  return bs

def energy (bs : Array Body) : Float := Id.run do
  let mut e := 0.0
  let n := bs.size
  for i in [0:n] do
    let b := bs[i]!
    e := e + 0.5 * b.mass * (b.vx*b.vx + b.vy*b.vy + b.vz*b.vz)
    for j in [i+1:n] do
      let c := bs[j]!
      let dx := b.x - c.x
      let dy := b.y - c.y
      let dz := b.z - c.z
      e := e - b.mass * c.mass / (dx*dx + dy*dy + dz*dz).sqrt
  return e

@[expect c "hpl_a[0-9]+_u?set_u\\(" in "advance\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast$" × 2,
  noc "hpl_a[0-9]+_u?set\\(" in "^(.*advance\\.spec_0\\._redArg\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast)$",
  c "^(x_[0-9]+) = lean_is_exclusive\\((x_[0-9]+)\\);" "^switch \\(\\1\\)" "^case 1:" "…" "___hpl__fast\\(.*, \\2, " in "advance\\.spec_0\\._redArg\\._hpl_t$" × 1,
  c "restrict (x_[0-9]+)," "…" "_size\\(\\1\\);" "…" "___hpl__fast___hpl_u\\(.*, \\1, " "…" "___hpl__slow___hpl_u\\(.*, \\1, "
    in "advance\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+$",
  noc "lean_is_exclusive\\(|hpl_ensure_exclusive\\(" in "advance\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl_(fast|slow))?$"]
def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 5000000
  let t0 ← IO.monoNanosNow
  let mut bs := offsetMomentum initBodies
  for _ in [0:n] do
    bs := advance bs 0.01
  let e := energy bs
  let t1 ← IO.monoNanosNow
  IO.println s!"{e.toBits} {t1 - t0}"
  return 0
