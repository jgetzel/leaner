import Leaner.Annot.Expect
structure V where
  x : Float32
  y : Float32
  deriving Inhabited

def dt : Float32 := 1.0 / 120.0

@[expect emitted,
  allocs hpl peak 2 "flat 1000 12" ≤ 0,
  allocs hpl peak 2 "flat 4000 12" ≤ 0]
def runFlat (n steps : Nat) : IO Float32 := do
  let mut s := (Array.range n).map fun i => ({ x := i.toFloat32, y := 1.0 } : V)
  let _ ← IO.monoNanosNow
  for _ in [0:steps] do
    let _ ← IO.monoNanosNow
    s := s.map fun p => { p with x := p.x + dt }
    let _ ← IO.monoNanosNow
  return s.foldl (· + ·.x) 0.0

def timed (steps : Nat) (s : σ) (f : σ → σ) : IO σ := do
  let _ ← IO.monoNanosNow
  let mut s := s
  for _ in [0:steps] do
    let _ ← IO.monoNanosNow
    s := f s
    let _ ← IO.monoNanosNow
  return s

@[expect emitted,
  allocs hpl peak 2 "hof 1000 12" ≤ 0,
  allocs hpl peak 2 "hof 4000 12" ≤ 0]
def runHof (n steps : Nat) : IO Float32 := do
  let s ← timed steps ((Array.range n).map fun i => ({ x := i.toFloat32, y := 1.0 } : V)) (·.map fun p => { p with x := p.x + dt })
  return s.foldl (· + ·.x) 0.0

@[expect emitted,
  allocs hpl peak 2 "task 1000 12" ≤ 8,
  allocs hpl peak 2 "task 1000 12" - hpl peak 2 "task 4000 12" within 0,
  c "^static const hpl_cdesc ([A-Za-z0-9_]*) = .*\\(void\\*\\)hpl_[A-Za-z0-9_]*___hpl__c3\\};$" "…" "^(x_[0-9]+) = lean_alloc_closure\\(\\(void\\*\\)hpl_ft_[A-Za-z0-9_]*_3, 5, 4\\);$" "^lean_closure_set\\(\\2, 0, \\(lean_object\\*\\)&\\1\\);$"]
def runTask (n steps : Nat) : IO Float32 := do
  let mut s := (Array.range n).map fun i => ({ x := i.toFloat32, y := 1.0 } : V)
  let mut acc : Float32 := 0.0
  let _ ← IO.monoNanosNow
  for _ in [0:steps] do
    let _ ← IO.monoNanosNow
    let old := s
    let t := Task.spawn fun _ => old.foldl (· + ·.y) 0.0
    s := s.map fun p => { p with x := p.x + dt }
    acc := acc + t.get
    let _ ← IO.monoNanosNow
  return acc + s.foldl (· + ·.x) 0.0

def run (mode : String) (n steps : Nat) : IO Float32 :=
  match mode with
  | "flat" => runFlat n steps
  | "hof" => runHof n steps
  | "task" => runTask n steps
  | _ => pure 0.0

@[expect run] def main (args : List String) : IO UInt32 := do
  match args with
  | m :: n :: steps :: _ => IO.println s!"{m} sum={← run m n.toNat! steps.toNat!}"
  | _ =>
    IO.println s!"flat sum={← runFlat 1000 7}"
    IO.println s!"hof sum={← runHof 1000 7}"
    IO.println s!"task sum={← runTask 1000 7}"
  return 0
