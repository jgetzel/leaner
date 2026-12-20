structure P where
  x : Float
  v : Float

def step (ps : Array P) (dt : Float) : Array P :=
  ps.map fun p => { p with x := p.x + p.v * dt, v := p.v - p.x * dt }

def energy (ps : Array P) : Float := ps.foldl (fun e p => e + p.x * p.x + p.v * p.v) 0

def work (n : Nat) : IO Unit := do
  let mut ps : Array P := #[⟨1, 0⟩, ⟨0, 1⟩, ⟨0.5, 0.25⟩]
  for _ in [0:n] do
    ps := step ps 0.001
  IO.println s!"energy {energy ps}"
  let strs := (List.range 2000).map toString
  IO.println s!"strings {strs.length} {(String.intercalate "," strs).length}"
  let t0 ← IO.monoNanosNow
  let t1 ← IO.monoNanosNow
  IO.println s!"clock {decide (t1 ≥ t0)}"

def oom : IO Unit := do
  let mut xs : Array String := #[]
  for i in [0:4000000] do
    xs := xs.push (toString (i * 7))
  IO.println s!"unreachable {xs.size} {xs[xs.size - 1]!}"

def churn : IO Unit := do
  let r ← IO.mkRef (Array.mkEmpty 0 : Array Nat)
  let mut s := 0
  for i in [0:200] do
    let n := if i % 3 == 0 then 700000 else if i % 3 == 1 then 300000 else 400000
    r.set (Array.replicate n i)
    let a ← r.get
    s := s + a.size + a[n - 1]!
  IO.println s!"churn {s}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["oom"] => oom
  | ["churn"] => churn
  | _ =>
    work 20000
    IO.eprintln "to stderr"
  return 0
