@[noinline] def work (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := (s + i * i) % 1000003
  return s

@[noinline] def pause (ms : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  while (← IO.monoMsNow) < t0 + ms do pure ()

@[noinline] def manySpawn (k : Nat) : Nat :=
  let ts := (List.range k).map fun i => Task.spawn fun _ => work (2000 + i)
  ts.foldl (fun s t => s + t.get) 0

@[noinline] def chain (n : Nat) : Nat :=
  let t0 := Task.spawn fun _ => work 3000
  let t := (List.range n).foldl (fun t i => t.map (sync := i % 3 == 0) (· + i)) t0
  (t.bind fun v => Task.spawn fun _ => v * 2).get

@[noinline] def drops (k : Nat) : Nat :=
  let ts := (List.range k).map fun i => Task.spawn fun _ => work (3000 + i)
  let ms := ts.map fun t => t.map (· + 1)
  let bs := ms.map fun m => m.bind fun v => Task.spawn fun _ => v + 1
  ts.length + ms.length + bs.length

@[noinline] def dedicated (n : Nat) : Nat :=
  (Task.spawn (prio := .dedicated) fun _ => work n).get

@[noinline] def prints (k : Nat) : IO Nat := do
  let ts ← (List.range k).mapM fun i => IO.asTask do
    IO.println s!"p task {i}"
    return i
  let mut s := 0
  for t in ts do
    match ← IO.wait t with
    | .ok v => s := s + v
    | .error _ => pure ()
  return s

@[noinline] def blocked (n k : Nat) : IO Nat := do
  let p ← IO.Promise.new
  let t0 := p.result?.map fun o => o.getD 0
  let t := (List.range n).foldl (fun t i => t.map (· + i)) t0
  let gs := (List.range k).map fun i => Task.spawn fun _ => t.get + i
  pause 20
  p.resolve (5 : Nat)
  return gs.foldl (fun s g => s + g.get) 0

@[noinline] def resolvedByTask : IO Nat := do
  let p ← IO.Promise.new
  let w := Task.spawn fun _ => (p.result?.get).getD 0 + 1
  let _ ← IO.asTask (p.resolve (41 : Nat))
  return w.get

@[noinline] def lateResolver : IO Nat := do
  let p ← IO.Promise.new
  let w := Task.spawn fun _ => (p.result?.get).getD 0 + 1
  pause 20
  let _ ← IO.asTask (p.resolve (7 : Nat))
  return w.get

@[noinline] def anyOf : IO Nat := do
  let p ← IO.Promise.new
  let slow := p.result?.map fun o => o.getD 0 + 1000
  let fast := Task.spawn fun _ => work 100
  let v ← IO.waitAny [slow, fast]
  p.resolve 0
  return v + slow.get

@[noinline] def dropped : IO String := do
  let t ← (do let p : IO.Promise Nat ← IO.Promise.new; return p.result?)
  return match t.get with
    | some v => s!"some {v}"
    | none => "none"

@[noinline] def resultBang : IO Nat := do
  let p : IO.Promise Nat ← IO.Promise.new
  let t := p.result!.map (· + 1)
  p.resolve 9
  return t.get

def stateName : IO.TaskState → String
  | .waiting => "waiting"
  | .running => "running"
  | .finished => "finished"

@[noinline] def states : IO String := do
  let p : IO.Promise Nat ← IO.Promise.new
  let d := p.result?.map fun o => o.getD 0
  let a ← IO.getTaskState p.result?
  let b ← IO.getTaskState d
  let c ← IO.getTaskState (Task.pure 3)
  p.resolve 1
  let _ ← IO.wait d
  let e ← IO.getTaskState d
  return s!"{stateName a} {stateName b} {stateName c} {stateName e}"

@[noinline] def canceled : IO String := do
  let started ← IO.Promise.new
  let t ← IO.asTask (prio := .dedicated) do
    started.resolve ()
    let mut n := 0
    while !(← IO.checkCanceled) && n < 1000000000 do n := n + 1
    return (← IO.checkCanceled)
  let _ := started.result?.get
  IO.cancel t
  return match ← IO.wait t with
    | .ok b => s!"canceled {b}"
    | .error e => s!"error {e}"

@[noinline] def shared (k : Nat) : IO Nat := do
  let r ← IO.mkRef (0 : Nat)
  let s ← IO.mkRef (0 : Nat)
  let th : Thunk Nat := Thunk.mk fun _ => work 2500
  let ts ← (List.range k).mapM fun i => IO.asTask do
    for _ in [0:50] do r.modify (· + i)
    let old ← s.swap (i + 1)
    r.modify (· + old)
    return th.get
  let mut t := 0
  for x in ts do
    match ← IO.wait x with
    | .ok v => t := t + v
    | .error _ => pure ()
  let same ← ST.Ref.ptrEq r s
  return (← r.get) + (← s.get) + t + (if same then 1 else 0)

def main (args : List String) : IO Unit := do
  IO.println s!"{manySpawn 64} {chain 40} {dedicated 5000} {drops 40}"
  IO.println s!"prints {← prints 16}"
  IO.println s!"shared {← shared 8}"
  unless args.contains "seq" do
    IO.println s!"blocked {← blocked 30 24}"
    IO.println s!"resolvedByTask {← resolvedByTask}"
    IO.println s!"lateResolver {← lateResolver}"
    IO.println s!"anyOf {← anyOf}"
    IO.println s!"states {← states}"
    IO.println s!"{← canceled}"
  IO.println s!"dropped {← dropped}"
  IO.println s!"resultBang {← resultBang}"
  let _ ← IO.asTask do
    pause 30
    IO.println "p late"
