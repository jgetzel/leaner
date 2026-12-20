structure V3 where
  x : Float
  y : Float
  z : Float
deriving Inhabited

instance : Add V3 := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub V3 := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
instance : HMul Float V3 V3 := ⟨fun k a => ⟨k * a.x, k * a.y, k * a.z⟩⟩

def V3.dot (a b : V3) : Float := a.x * b.x + a.y * b.y + a.z * b.z
def V3.norm (a : V3) : V3 := (1.0 / Float.sqrt (a.dot a)) * a

def fmax (a b : Float) : Float := if a < b then b else a
def fmin (a b : Float) : Float := if a < b then a else b

structure Sphere where
  c : V3
  r : Float
  albedo : Float
deriving Inhabited

structure Hit where
  t : Float
  idx : Nat

def hitSphere (s : Sphere) (o d : V3) : Option Float :=
  let oc := o - s.c
  let b := oc.dot d
  let c := oc.dot oc - s.r * s.r
  let disc := b * b - c
  if disc < 0.0 then none
  else
    let t := -b - Float.sqrt disc
    if t > 1e-4 then some t else none

def closest (spheres : Array Sphere) (o d : V3) : Option Hit := Id.run do
  let mut best : Option Hit := none
  for i in [0:spheres.size] do
    match hitSphere spheres[i]! o d with
    | none => pure ()
    | some t =>
      match best with
      | some h => if t < h.t then best := some ⟨t, i⟩
      | none => best := some ⟨t, i⟩
  return best

def light : V3 := ⟨5.0, 8.0, -3.0⟩

def shade (spheres : Array Sphere) (o d : V3) : Float :=
  match closest spheres o d with
  | none => 0.1 + 0.2 * (d.y + 1.0)
  | some h =>
    let s := spheres[h.idx]!
    let p := o + h.t * d
    let n := (p - s.c).norm
    let l := (light - p).norm
    let lit := match closest spheres p l with
      | some _ => 0.2
      | none => 1.0
    let diff := fmax 0.0 (n.dot l)
    s.albedo * (0.15 + 0.85 * diff * lit)

def scene (k : Nat) : Array Sphere := Id.run do
  let mut a := #[⟨⟨0.0, -1000.0, 0.0⟩, 999.0, 0.6⟩]
  for i in [0:k] do
    let f := i.toFloat
    a := a.push ⟨⟨(f - k.toFloat / 2.0) * 1.3, 0.3 * Float.sin (f * 1.7), 6.0 + Float.cos (f * 0.9) * 2.0⟩,
                0.5 + 0.2 * Float.sin f, 0.4 + 0.5 * Float.abs (Float.sin (f * 2.3))⟩
  return a

def render (w h : Nat) (spheres : Array Sphere) : UInt64 := Id.run do
  let mut acc : UInt64 := 1469598103934665603
  let o : V3 := ⟨0.0, 1.0, -4.0⟩
  for j in [0:h] do
    for i in [0:w] do
      let u := (i.toFloat + 0.5) / w.toFloat * 2.0 - 1.0
      let v := 1.0 - (j.toFloat + 0.5) / h.toFloat * 2.0
      let d : V3 := (V3.mk u (v * h.toFloat / w.toFloat) 1.5).norm
      let c := shade spheres o d
      let q := (Float.floor (255.0 * fmin 1.0 (fmax 0.0 c))).toUInt8
      acc := (acc ^^^ q.toUInt64) * 1099511628211
  return acc

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 400
  let t0 ← IO.monoNanosNow
  let h := render n (n * 3 / 4) (scene 24)
  let t1 ← IO.monoNanosNow
  IO.println s!"{h} {n} {t1 - t0}"
  return 0
