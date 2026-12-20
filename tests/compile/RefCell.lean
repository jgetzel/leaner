import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

structure W where
  xs : Array UInt64
  fs : Array Float
  ok : Bool
  n : UInt32
  name : String

@[noinline] def mkW (k : Nat) : W :=
  { xs := (Array.range (k + 3)).map (·.toUInt64 * 7), fs := (Array.range 4).map (·.toFloat + 0.5), ok := k % 2 == 0, n := k.toUInt32, name := s!"w{k}" }

def W.sum (w : W) : UInt64 :=
  w.xs.foldl (· + ·) 0 + (w.fs.foldl (· + ·) 0).toUInt64 + w.n.toUInt64 * 1000 + (if w.ok then 500000 else 0) + w.name.length.toUInt64 * 1000000

@[noinline] def step (w : W) : W :=
  let j := w.n.toNat % w.xs.size
  { w with xs := w.xs.set! j (w.xs[j]! + 3), fs := w.fs.set! 0 (w.fs[0]! + 1.0), n := w.n + 1, ok := !w.ok }

@[noinline] def modLoop (n : Nat) (r : IO.Ref W) : IO Unit := do
  for _ in [0:n] do r.modify step

@[noinline, expect emitted] def runMod (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (mkW 5)
  modLoop n r
  return (← r.get).sum

@[noinline, expect emitted] def runGetSet (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (mkW 2)
  for _ in [0:n] do
    let w ← r.get
    r.set (step w)
  return (← r.get).sum

@[noinline, expect emitted] def runSwap (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (mkW 3)
  let mut acc := 0
  for i in [0:n] do
    let old ← r.swap (mkW i)
    acc := acc + old.sum
  return acc + (← r.get).sum

structure Holder where
  r : IO.Ref W
  k : Nat

@[noinline] def useHolder (h : Holder) : IO UInt64 := do
  h.r.modify step
  return (← h.r.get).sum + h.k.toUInt64

@[noinline, expect emitted] def runHolder (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (mkW 4)
  r.modify step
  useHolder { r, k := n }

@[noinline] def applyAll (fs : Array (Nat → IO Unit)) (n : Nat) : IO Unit := do
  for f in fs do f n

@[noinline, expect emitted] def runClosure (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (mkW 6)
  applyAll #[fun _ => r.modify step, fun k => r.modify fun w => { w with n := w.n + k.toUInt32 }] n
  return (← r.get).sum

@[noinline] def mkRefW (k : Nat) : IO (IO.Ref W) := IO.mkRef (mkW k)

@[noinline, expect emitted] def runReturned (n : Nat) : IO UInt64 := do
  let r ← mkRefW 7
  modLoop n r
  return (← r.get).sum

@[noinline, expect emitted] def runPtrEq (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (mkW 8)
  modLoop n r
  let same ← r.ptrEq r
  return (← r.get).sum + (if same then 1 else 0)

@[noinline] def bump2 (a b : IO.Ref W) : IO Unit := do
  a.modify step
  b.modify fun w => { w with xs := w.xs.push 9 }

@[noinline, expect emitted] def runBoth (n : Nat) : IO UInt64 := do
  let p ← IO.mkRef (mkW 9)
  let e ← mkRefW 10
  bump2 p e
  bump2 e p
  modLoop n p
  modLoop n e
  return (← p.get).sum * 3 + (← e.get).sum

@[noinline, expect emitted] def runNat (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (0 : Nat)
  for i in [0:n] do r.modify (· + i)
  return (← r.get).toUInt64

def round (n : Nat) : IO Unit := do
  IO.println s!"mod {← runMod n}"
  IO.println s!"getset {← runGetSet n}"
  IO.println s!"swap {← runSwap n}"
  IO.println s!"holder {← runHolder n}"
  IO.println s!"closure {← runClosure n}"
  IO.println s!"returned {← runReturned n}"
  IO.println s!"ptreq {← runPtrEq n}"
  IO.println s!"both {← runBoth n}"
  IO.println s!"nat {← runNat n}"

@[expect flags "--runtime" "lean", run,
  out "^leak 0 0$",
  variant "-Z" "disable=refcell",
  herr "^refcell\\trunMod\\tx_[0-9]+\\tprivate\\tcell=W$" under "--explain",
  herr "^refcell\\trunGetSet\\tx_[0-9]+\\tprivate\\tcell=W$" under "--explain",
  herr "^refcell\\trunSwap\\tx_[0-9]+\\tprivate\\tcell=W$" under "--explain",
  herr "^refcell\\trunBoth\\tx_[0-9]+\\tprivate\\tcell=W$" under "--explain" × 2,
  herr "^refcell\\trunClosure\\tx_[0-9]+\\tkept\\tpassed to a closure$" under "--explain",
  herr "^refcell\\trunPtrEq\\tx_[0-9]+\\tkept\\tan argument of `ST.Prim.Ref.ptrEq`$" under "--explain",
  herr "^refcell\\trunReturned\\tx_[0-9]+\\tprivate\\tcell=W$" under "--explain" × 1,
  herr "^refcell\\t(runBoth|runReturned)\\tx_[0-9]+\\tcall\\tcallee=mkRefW\\tcopy=mkRefW\\._hpl_pr[0-9]+$" under "--explain" × 2,
  herr "^refcell.*runNat" under "--explain" × 0,
  herr "note: [^ ]*_hpl_pr[0-9_]*[.:].*(keeps its arrays|box W|unbox W)" under "--explain" × 0]
def main (args : List String) : IO UInt32 := do
  let n := 20 + args.length
  round n
  let a ← liveBlocks
  round n
  let b ← liveBlocks
  round n
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
  return 0
