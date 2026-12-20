import Leaner.Annot
import Leaner.Annot.Expect
import Leaner.Annot.NoAlloc

structure Vec where
  x : Float
  y : Float
  z : Float

instance : Add Vec := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub Vec := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
instance : HMul Vec Float Vec := ⟨fun a s => ⟨a.x * s, a.y * s, a.z * s⟩⟩

def Vec.dot (a b : Vec) : Float := a.x * b.x + a.y * b.y + a.z * b.z

structure Body where
  pos : Vec
  vel : Vec
  mass : Float

def pi : Float := 3.141592653589793
def solarMass : Float := 4 * pi * pi
def dpy : Float := 365.24

def initBodies : List Body :=
  [⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, solarMass⟩,
   ⟨⟨4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01⟩,
    ⟨1.66007664274403694e-03*dpy, 7.69901118419740425e-03*dpy, -6.90460016972063023e-05*dpy⟩,
    9.54791938424326609e-04*solarMass⟩,
   ⟨⟨8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01⟩,
    ⟨-2.76742510726862411e-03*dpy, 4.99852801234917238e-03*dpy, 2.30417297573763929e-05*dpy⟩,
    2.85885980666130812e-04*solarMass⟩,
   ⟨⟨1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01⟩,
    ⟨2.96460137564761618e-03*dpy, 2.37847173959480950e-03*dpy, -2.96589568540237556e-05*dpy⟩,
    4.36624404335156298e-05*solarMass⟩,
   ⟨⟨1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01⟩,
    ⟨2.68067772490389322e-03*dpy, 1.62824170038242295e-03*dpy, -9.51592254519715870e-05*dpy⟩,
    5.15138902046611451e-05*solarMass⟩]

def offsetMomentum : List Body → List Body
  | [] => []
  | sun :: planets =>
    let p := (sun :: planets).foldl (fun p b => p + b.vel * b.mass) ⟨0, 0, 0⟩
    { sun with vel := ⟨-p.x / solarMass, -p.y / solarMass, -p.z / solarMass⟩ } :: planets

def attract (dt : Float) (a b : Body) : Body × Body :=
  let d := a.pos - b.pos
  let dsq := d.dot d
  let mag := dt / (dsq * dsq.sqrt)
  ({ a with vel := a.vel - d * (b.mass * mag) }, { b with vel := b.vel + d * (a.mass * mag) })

@[noinline, expect decl] def attractAll (dt : Float) (a : Body) (l : unique (List Body)) : Body × unique (List Body) :=
  match l with
  | [] => (a, [])
  | b :: bs =>
    let (a, b) := attract dt a b
    let (a, bs) := attractAll dt a bs
    (a, b :: bs)

@[noinline, no_alloc, expect decl] partial def advance (dt : Float) (l : unique (List Body)) : unique (List Body) :=
  match l with
  | [] => []
  | b :: bs =>
    let (b, bs) := attractAll dt b bs
    { b with pos := b.pos + b.vel * dt } :: advance dt bs

def energy (e : Float) : List Body → Float
  | [] => e
  | b :: bs =>
    energy (bs.foldl (fun e c => let d := b.pos - c.pos; e - (b.mass * c.mass) / (d.dot d).sqrt)
      (e + 0.5 * b.mass * b.vel.dot b.vel)) bs

def fmt9 (x : Float) : String :=
  let n := (x.abs * 1e9).round.toUInt64.toNat
  let frac := toString (n % 1000000000)
  (if x < 0 then "-" else "") ++ toString (n / 1000000000) ++ "." ++ "".pushn '0' (9 - frac.length) ++ frac

@[noinline, no_alloc, expect decl] def incAll (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + 1) :: incAll xs

@[expect run, exec args "20000",
  hout " site advance\\._hpl#[0-9]* alloc .* reuse=unique " under "--report",
  hout " fn advance\\._hpl .* heap-allocs=0$" under "--report",
  hout " site attractAll\\._hpl_t#[0-9]* alloc .* reuse=unique " under "--report",
  hout " fn attractAll\\._hpl_t .* heap-allocs=0$" under "--report",
  hout " site incAll\\._hpl#[0-9]* alloc .* reuse=unique " under "--report",
  hout " fn incAll\\._hpl .* heap-allocs=0$" under "--report",
  hout " site ((advance|incAll)\\._hpl|attractAll\\._hpl_t)#[0-9]+ .* reuse( |$)" under "--report" × 0,
  prof "\"event\":\"(alloc|inc|dec|free|unique)\",\"fn\":\"(advance|attractAll)\\." × 0,
  prof "\"fn\":\"(advance|attractAll)\\."]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 1000
  let bs := offsetMomentum initBodies
  IO.println (fmt9 (energy 0 bs))
  IO.println (fmt9 (energy 0 (Nat.repeat (advance 0.01) n (copy bs))))
  let xs := List.range 1000 |>.map (·.toUInt64)
  IO.println s!"{(incAll (copy xs)).foldl (· + ·) 0} {xs.foldl (· + ·) 0}"
