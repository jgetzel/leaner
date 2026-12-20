module

public import HplRt.Raw
public import HplRt.Wf

@[expose] public section

namespace HplRt.Par
open HplRt.Raw

@[extern "hpl_thr_limit"] opaque thrLimit : BaseIO USize
@[extern "hpl_thr_more"] opaque thrMore (job : USize) : BaseIO UInt8
@[extern "hpl_thr_stays"] opaque thrStays : BaseIO Bool
@[extern "hpl_thr_park"] opaque thrPark (a v : USize) : BaseIO UInt8
@[extern "hpl_thr_unpark"] opaque thrUnpark (a : USize) : BaseIO UInt8
@[extern "hpl_par_pool"] opaque pool : BaseIO USize

@[inline] def oRun : USize := 0
@[inline] def oState : USize := 8
@[inline] def oPrev : USize := 16
@[inline] def oNext : USize := 24

@[inline] def pHead : USize := 8
@[inline] def pTail : USize := 16
@[inline] def pActive : USize := 24
@[inline] def pParked : USize := 32
@[inline] def pWake : USize := 40
@[inline] def pLimit : USize := 48
@[inline] def pDone : USize := 56
@[inline] def pLive : USize := 64
@[inline] def pWaiters : USize := 72
@[inline] def pShut : USize := 80

@[inline] def queued : USize := 1
@[inline] def running : USize := 2
@[inline] def done : USize := 3
@[inline] def abandoned : USize := 4
@[inline] def queuedOwn : USize := 5
@[inline] def runningOwn : USize := 6

@[inline] def spins : USize := 100

partial def lockSlow (l : USize) : BaseIO UInt8 := do
  if ← cas l 0 2 then return 0
  let _ ← cas l 1 2
  let _ ← thrPark l 2
  lockSlow l

def lockSpin (l n : USize) : BaseIO UInt8 := do
  if _h : n == 0 then lockSlow l else
  if (← load l) == 0 then
    if ← cas l 0 1 then return 0
  lockSpin l (n - 1)
termination_by n.toNat

@[inline] def lock (l : USize) : BaseIO UInt8 := do
  if ← cas l 0 1 then return 0
  lockSpin l spins

@[inline] def unlock (l : USize) : BaseIO UInt8 := do
  if ← cas l 1 0 then return 0
  let _ ← store l 0
  thrUnpark l

@[inline] def enqueue (p j : USize) : BaseIO UInt8 := do
  let t ← load (p + pTail)
  let _ ← store (j + oPrev) t
  let _ ← store (j + oNext) 0
  let _ ← if t == 0 then store (p + pHead) j else store (t + oNext) j
  store (p + pTail) j

@[inline] def unlink (p j : USize) : BaseIO UInt8 := do
  let pr ← load (j + oPrev)
  let nx ← load (j + oNext)
  let _ ← if pr == 0 then store (p + pHead) nx else store (pr + oNext) nx
  if nx == 0 then store (p + pTail) pr else store (nx + oPrev) pr

@[inline] def runOnce (j : USize) : BaseIO UInt8 := do
  call (← load (j + oRun)) j

def finish (j : USize) : BaseIO UInt8 := do
  let s := j + oState
  if ← cas s running done then thrUnpark s
  else runOnce j

def runJob (j : USize) : BaseIO UInt8 := do
  if (← load (j + oState)) == runningOwn then runOnce j else
  let _ ← runOnce j
  finish j

@[inline] def takeState (j : USize) : BaseIO UInt8 := do
  let s ← load (j + oState)
  store (j + oState) (if s == queuedOwn then runningOwn else running)

def limit (p : USize) : BaseIO USize := do
  let l ← load (p + pLimit)
  if l != 0 then return l
  let l ← thrLimit
  let l := if l == 0 then 1 else l
  let _ ← store (p + pLimit) l
  return l

def wake (p : USize) : BaseIO UInt8 := do
  if (← load (p + pParked)) != 0 then
    let _ ← store (p + pWake) ((← load (p + pWake)) + 1)
    let _ ← unlock p
    thrUnpark (p + pWake)
  else
    let a ← load (p + pActive)
    if a + 1 < (← load (p + pLimit)) then
      let _ ← store (p + pActive) (a + 1)
      let _ ← unlock p
      thrMore 0
    else unlock p

def fork (j : USize) : BaseIO UInt8 := do
  let p ← pool
  if (← limit p) ≤ 1 then
    let _ ← store (j + oState) running
    let _ ← runOnce j
    store (j + oState) done
  else
    let _ ← lock p
    let _ ← store (j + oState) queued
    let _ ← enqueue p j
    wake p

partial def wait (s n : USize) : BaseIO UInt8 := do
  if (← load s) == done then return 0
  if n != 0 then wait s (n - 1) else
  let _ ← thrPark s running
  wait s 0

def join (j : USize) : BaseIO UInt8 := do
  let s := j + oState
  if (← load s) == done then return 0
  let p ← pool
  let _ ← lock p
  if (← load s) == queued then
    let _ ← unlink p j
    let _ ← store s running
    let _ ← unlock p
    let _ ← runOnce j
    store s done
  else
    let _ ← unlock p
    wait s spins

partial def take (p : USize) : BaseIO UInt8 := do
  let j ← load (p + pHead)
  if j != 0 then
    let _ ← unlink p j
    let _ ← takeState j
    let _ ← unlock p
    let _ ← runJob j
    let _ ← lock p
    take p
  else if ← thrStays then
    let _ ← store (p + pParked) ((← load (p + pParked)) + 1)
    let w ← load (p + pWake)
    let _ ← unlock p
    let _ ← thrPark (p + pWake) w
    let _ ← lock p
    let _ ← store (p + pParked) ((← load (p + pParked)) - 1)
    take p
  else
    let _ ← store (p + pActive) ((← load (p + pActive)) - 1)
    unlock p

def work : BaseIO UInt8 := do
  let p ← pool
  let _ ← lock p
  take p

def detach (j : USize) (dedicated : Bool) : BaseIO UInt8 := do
  if dedicated then
    let _ ← store (j + oState) running
    thrMore j
  else fork j

def drop (j : USize) : BaseIO USize := do
  let s := j + oState
  let p ← pool
  let _ ← lock p
  if (← load s) == queued then
    let _ ← unlink p j
    let _ ← unlock p
    return queued
  let _ ← unlock p
  if ← cas s running abandoned then return running
  return done

end HplRt.Par
