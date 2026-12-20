import Leaner.Annot.Expect
structure P where
  x : UInt64
  y : UInt64
  f : Float

@[noinline] def mkP (n : UInt64) : P := { x := n, y := n * 3 + 1, f := n.toFloat / 2 }
@[noinline] def mkArr (n : Nat) : Array UInt64 := Array.range n |>.map (·.toUInt64 * 7 + 1)
@[noinline] def sumArr (a : Array UInt64) : UInt64 := a.foldl (· + ·) 0
@[noinline] def useP (p : P) (a : Array UInt64) : UInt64 := p.x + p.y + p.f.toUInt64 + sumArr a

@[noinline] def spawnGet (n : UInt64) : UInt64 :=
  let p := mkP n; let a := mkArr 50
  (Task.spawn fun _ => useP p a).get

@[noinline] def taskMap (n : UInt64) : UInt64 :=
  let p := mkP n; let a := mkArr 40
  ((Task.spawn fun _ => p.x + 1).map fun v => v + useP p a).get

@[noinline] def taskBind (n : UInt64) : UInt64 :=
  let p := mkP n; let a := mkArr 30
  ((Task.spawn fun _ => p.y).bind fun v => Task.spawn fun _ => v + useP p a).get

@[noinline] def asTaskWait (n : UInt64) : IO UInt64 := do
  let p := mkP n; let a := mkArr 20
  let t ← IO.asTask (pure (useP p a))
  match ← IO.wait t with
  | .ok v => pure v
  | .error _ => pure 0

@[noinline] def asTaskErr (n : UInt64) : IO String := do
  let p := mkP n
  let t ← IO.asTask (do if p.x > 3 then throw (IO.userError s!"big {p.x}") else pure p.y)
  match ← IO.wait t with
  | .ok v => pure s!"ok {v}"
  | .error e => pure s!"err {e}"

@[noinline] def bindTask (n : UInt64) : IO UInt64 := do
  let p := mkP n; let a := mkArr 25
  let t ← IO.asTask (pure p.x)
  let t2 ← IO.bindTask t fun
    | .ok v => IO.asTask (pure (v + useP p a))
    | .error e => throw e
  match ← IO.wait t2 with
  | .ok v => pure v
  | .error _ => pure 0

@[noinline] def mapTaskIO (n : UInt64) : IO UInt64 := do
  let p := mkP n
  let t ← IO.mapTask (fun v => pure (v + p.y)) (Task.spawn fun _ => p.x)
  match ← IO.wait t with
  | .ok v => pure v
  | .error _ => pure 0

@[noinline] def thunks (n : UInt64) : UInt64 :=
  let p := mkP n; let a := mkArr 35
  let t1 : Thunk UInt64 := Thunk.mk fun _ => useP p a
  let t2 : Thunk UInt64 := Thunk.mk fun _ => useP p a + 1
  let ts := #[t2, t2, t2]
  t1.get + ts.foldl (fun s t => s + t.get) 0 + t2.get

@[noinline] def refLoop (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (mkP 1)
  let s ← IO.mkRef (0 : UInt64)
  let a := mkArr 8
  for i in [0:n] do
    r.modify fun p => { p with x := p.x + i.toUInt64, f := p.f + 1.0 }
    let q ← r.get
    s.modify (· + useP q a)
    if i % 5 == 0 then r.set (mkP i.toUInt64)
    if i % 7 == 0 then
      let old ← r.swap (mkP (i.toUInt64 + 100))
      s.modify (· + old.y)
  return (← s.get) + (← r.get).x

@[noinline] def stLoop (n : Nat) : UInt64 := runST fun σ => do
  let r : ST.Ref σ (Array UInt64) ← ST.mkRef (mkArr 4)
  let mut acc : UInt64 := 0
  for i in [0:n] do
    r.modify fun a => a.modify (i % 4) (· + i.toUInt64)
    acc := acc + sumArr (← r.get)
  return acc

@[noinline] def timed (n : UInt64) : IO UInt64 := do
  let p := mkP n; let a := mkArr 10
  timeit "rtapply" (pure (useP p a))

@[noinline] def dbgShared (n : UInt64) : UInt64 :=
  let a := mkArr 6
  let b := dbgTraceIfShared "rtapply-excl" a
  let c := dbgTraceIfShared "rtapply-shared" a
  sumArr b + sumArr c + n

@[noinline] def dbgApply (n : UInt64) : UInt64 :=
  let p := mkP n; let a := mkArr 5
  let v := dbgTrace s!"rtapply-trace {n}" fun _ => useP p a
  dbgSleep 1 fun _ => v + 1

@[expect run,
  ignore "^rtapply [0-9.e-]*m?s$" "^shared RC ",
  err "^rtapply [0-9.e-]*m?s$" × 1,
  err "^rtapply-trace 13$"]
def main : IO Unit := do
  IO.println s!"{spawnGet 3} {taskMap 4} {taskBind 5}"
  IO.println s!"{← asTaskWait 6} {← asTaskErr 2} {← asTaskErr 9}"
  IO.println s!"{← bindTask 7} {← mapTaskIO 8}"
  IO.println s!"{thunks 9}"
  IO.println s!"{← refLoop 100} {stLoop 100}"
  IO.println s!"{← timed 11} {dbgShared 12} {dbgApply 13}"
