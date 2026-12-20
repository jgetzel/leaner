import Leaner.Annot.Expect
@[extern "hpl_io_tick"] opaque ioTick (x : UInt64) : IO UInt64
@[extern "hpl_io_check"] opaque ioCheck (x : UInt64) : IO UInt64
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

structure IoAcc where
  sum : UInt64
  cnt : Nat
  mx : Float

inductive MyErr where
  | tooBig (n : Nat)
  | odd (k : UInt64) (msg : String)

@[noinline, expect decl] def ioLoop (buf : ByteArray) (r : IO.Ref UInt64) (s : IO.Ref Nat) (a : Array UInt64) : IO (Array UInt64) := do
  let mut a := a
  for i in [0:buf.size] do
    let b := buf[i]!
    r.modify (· + b.toUInt64)
    s.set ((← s.get) + 1)
    a := a.set! (i % a.size) (← ioTick b.toUInt64)
  return a

@[noinline, expect decl] def thrower (n : Nat) (msg : String) : IO Nat := do
  if n > 5 then throw (IO.userError msg)
  return n + 1

@[noinline, expect decl] def throwLit (n : Nat) : IO Nat := do
  try
    if n % 3 == 1 then throw (IO.userError "throwLit: n % 3 = 1")
    return n * 5
  catch e => return (toString e).length + n

@[noinline, expect decl] def catcher (n : Nat) (msg : String) : IO Nat := do
  try
    let x ← thrower n msg
    return x * 2
  catch _ => return 0

@[noinline, expect decl] def catchMsg (n : Nat) (msg : String) : IO String := do
  try
    let x ← thrower n msg
    return toString x
  catch e => return toString e

@[noinline, expect decl] def ffiLoop (n : UInt64) (acc : IO.Ref UInt64) : IO UInt64 := do
  let mut k : UInt64 := 1
  while k < n do
    let v ← ioCheck k
    acc.modify (· * 31 + v)
    k := k + 1
  return (← acc.get)

@[noinline, expect decl] def ffiCatchLoop (n : UInt64) : IO (UInt64 × Nat) := do
  let mut s : UInt64 := 0
  let mut errs := 0
  for i in [0:n.toNat] do
    try
      s := s + (← ioCheck i.toUInt64)
    catch _ =>
      errs := errs + 1
  return (s, errs)

@[noinline, expect decl] def refLoop (n : Nat) (st : IO.Ref IoAcc) (arr : IO.Ref (Array Float)) (stop : Nat) : IO Nat := do
  for i in [0:n] do
    if i == stop then return i
    st.modify fun a => { a with sum := a.sum + i.toUInt64, cnt := a.cnt + i * i, mx := if i.toFloat > a.mx then i.toFloat else a.mx }
    arr.modify (·.push (i.toFloat * 0.5))
  return n

@[noinline] def pairRef (n : Nat) (r : IO.Ref (UInt64 × Float)) (cell : IO.Ref UInt64) (msg : String) : IO (UInt64 × Float) := do
  for j in [0:n] do
    let acc ← r.get
    r.set ((#[acc].push acc)[j % 2]!.1 + j.toUInt64, (#[acc].push acc)[j % 2]!.2)
    if j % 7 == 5 then throw (IO.userError msg)
    cell.modify (· + j.toUInt64)
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline, expect decl] def nestedThrow (n : Nat) (msg : String) : IO Nat := do
  let mut t := 0
  for i in [0:n] do
    t := t + (← thrower i msg)
  return t

@[noinline, expect decl] def eioStep (n : Nat) (k : UInt64) (msg : String) : EIO MyErr UInt64 := do
  if n > 100 then throw (.tooBig n)
  if k % 2 == 1 then throw (.odd k msg)
  return k * 3 + n.toUInt64

@[noinline, expect decl] def eioRun (n : Nat) (k : UInt64) (msg : String) : EIO MyErr UInt64 := do
  try eioStep n k msg
  catch
    | .tooBig m => return m.toUInt64
    | .odd k' _ => if k' > 50 then throw (.tooBig 0) else return k' + 1

@[noinline, expect decl] def printer (n : Nat) (x : UInt64) : IO Unit := do
  for i in [0:n] do
    IO.println (toString (x + i.toUInt64))

@[noinline, expect decl] def sharedRef (r : IO.Ref UInt64) (f : IO.Ref Float) (n : Nat) : IO (List UInt64 × List Float) := do
  let mut keep := []
  let mut keepF := []
  for _ in [0:n] do
    let v ← r.get
    keep := v :: keep
    r.modify (· * 3 + 1)
    f.modify (· * 0.5 + 1.0)
    if v % 2 == 0 then keepF := (← f.get) :: keepF
  return (keep, keepF)

@[noinline, expect decl] def staticLits (n : Nat) : IO (Array UInt64 × Array Float × UInt64 × USize) := do
  let mut a : Array UInt64 := #[]
  let mut b : Array Float := #[]
  for i in [0:n] do
    a := a.push 7
    b := b.push 2.5
    a := a.set! (i / 2) (a[i / 2]! + 1)
  let r ← IO.mkRef (9 : UInt64)
  r.modify (· + a.size.toUInt64)
  let u ← IO.mkRef (3 : USize)
  u.modify (· * 5)
  return (a, b, ← r.get, ← u.get)

def showErr : MyErr → String
  | .tooBig n => "tooBig " ++ toString n
  | .odd k m => "odd " ++ toString k ++ " " ++ m

def workload (z : Nat) : IO Unit := do
  let msg := "boom " ++ toString z
  let buf := ByteArray.mk ((List.range (300 + z)).toArray.map fun i => (i * 37 + z).toUInt8)
  let r ← IO.mkRef (5 + z.toUInt64)
  let s ← IO.mkRef (z * 3)
  let a ← ioLoop buf r s (Array.replicate (17 + z) 0)
  IO.println s!"ioLoop {a.toList} {← r.get} {← s.get}"
  let a0 ← ioLoop ByteArray.empty r s #[]
  IO.println s!"ioLoop0 {a0.size} {← r.get}"
  for n in [0:9] do
    IO.println s!"catcher {n} {← catcher (n + z) msg} {← catchMsg (n + z) msg} {← throwLit (n + z)}"
    try
      IO.println s!"thrower {n} {← thrower (n + z) msg}"
    catch e => IO.println s!"thrower {n} caught {e}"
  for n in [3, 6, 7, 14, 20] do
    let acc ← IO.mkRef (z.toUInt64 + 1)
    try IO.println s!"ffiLoop {n} {← ffiLoop (n.toUInt64 + z.toUInt64) acc}"
    catch e => IO.println s!"ffiLoop {n} caught {e} acc={← acc.get}"
  let (fs, fe) ← ffiCatchLoop (30 + z.toUInt64)
  IO.println s!"ffiCatchLoop {fs} {fe}"
  for stop in [3, 50, 1000] do
    let st ← IO.mkRef ({ sum := z.toUInt64, cnt := z, mx := -1.0 } : IoAcc)
    let arr ← IO.mkRef (#[] : Array Float)
    let k ← refLoop (100 + z) st arr (stop + z)
    let v ← st.get
    IO.println s!"refLoop {stop} {k} {v.sum} {v.cnt} {v.mx} {(← arr.get).size} {(← arr.get).foldl (· + ·) 0.0}"
  for n in [3, 6, 10] do
    let c ← IO.mkRef (z.toUInt64 + 1)
    try IO.println s!"pairRef {n} {← pairRef (n + z) (← IO.mkRef ((z.toUInt64, 0.5) : UInt64 × Float)) c msg}"
    catch e => IO.println s!"pairRef {n} caught {e}"
  for n in [0, 5, 6, 9] do
    try IO.println s!"nestedThrow {n} {← nestedThrow (n + z) msg}"
    catch e => IO.println s!"nestedThrow {n} caught {e}"
  for (n, k) in [(1, 2), (200, 2), (3, 5), (3, 51), (0, 0)] do
    match ← (eioRun (n + z) (k + z.toUInt64) msg).toBaseIO with
    | .ok v => IO.println s!"eioRun {n} {k} ok {v}"
    | .error e => IO.println s!"eioRun {n} {k} error {showErr e}"
    match ← (eioStep (n + z) (k + z.toUInt64) msg).toBaseIO with
    | .ok v => IO.println s!"eioStep {n} {k} ok {v}"
    | .error e => IO.println s!"eioStep {n} {k} error {showErr e}"
  printer (3 + z) (40 + z.toUInt64)
  for n in [0, 1, 7] do
    let (k, kf) ← sharedRef (← IO.mkRef (z.toUInt64 + 2)) (← IO.mkRef 0.25) (n + z)
    IO.println s!"sharedRef {n} {k} {kf}"
    let (a, b, x, u) ← staticLits (n + z)
    IO.println s!"staticLits {n} {a} {b} {x} {u}"

@[expect flags "--runtime" "lean", run,
  out "^leak 0 0$",
  c "hpl_box_reuse_uint64\\(" in "ioLoop\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$" ≥ 1,
  noc "lean_box_uint64\\(" in "ioLoop\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast(\\._hpl)?$",
  c "static const struct" in "staticLits(\\._hpl)?$" ≥ 1,
  mutant "if \\(LEAN_LIKELY\\(lean_is_exclusive\\(o\\)\\)\\)" with "if (1)"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  workload z
  let a ← liveBlocks
  workload z
  let b ← liveBlocks
  workload z
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
  return 0
