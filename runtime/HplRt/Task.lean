module

public import HplRt.Par
public import HplRt.Layout

@[expose] public section

namespace HplRt.Task
open HplRt.Layout
open HplRt.Raw HplRt.Par

@[extern "hpl_tk_alloc"] opaque alloc (bytes tag mt : USize) : BaseIO USize
@[extern "hpl_tk_free"] opaque free (o : USize) : BaseIO UInt8
@[extern "hpl_tk_inc"] opaque inc (o : USize) : BaseIO UInt8
@[extern "hpl_tk_dec"] opaque dec (o : USize) : BaseIO UInt8
@[extern "hpl_tk_mark_mt"] opaque markMt (o : USize) : BaseIO UInt8
@[extern "hpl_tk_apply1"] opaque apply1 (f a : USize) : BaseIO USize
@[extern "hpl_tk_apply2"] opaque apply2 (f a b : USize) : BaseIO USize
@[extern "hpl_tk_some"] opaque mkSome (v : USize) : BaseIO USize
@[extern "hpl_tk_cur"] opaque cur : BaseIO USize
@[extern "hpl_tk_set_cur"] opaque setCur (t : USize) : BaseIO UInt8
@[extern "hpl_tk_std"] opaque stdWords : BaseIO USize
@[extern "hpl_tk_run_code"] opaque runCode : BaseIO USize

@[inline] def box0 : USize := 1

@[inline] def kSpawn : USize := 0
@[inline] def kMap : USize := 1
@[inline] def kMapIO : USize := 2
@[inline] def kBind : USize := 3
@[inline] def kBindIO : USize := 4
@[inline] def kInner : USize := 5
@[inline] def kPromise : USize := 6

@[inline] def fKeep : USize := 1
@[inline] def fDeleted : USize := 2
@[inline] def fCanceled : USize := 4
@[inline] def fSync : USize := 8
@[inline] def fDedicated : USize := 16

@[inline] def maxPrio : USize := 8

@[inline] def flagsOf (prio sync keep : USize) : USize :=
  (if keep != 0 then fKeep else 0) ||| (if sync != 0 then fSync else 0) ||| (if prio > maxPrio then fDedicated else 0)

@[inline] def setFlag (t f : USize) : BaseIO UInt8 := do
  store (t + Tk.flags) ((← load (t + Tk.flags)) ||| f)

def mkPure (v : USize) : BaseIO USize := do
  let t ← alloc Tk.pureBytes Tag.task.toUSize 0
  let _ ← store (t + Tk.value) v
  let _ ← store (t + Tk.imp) 0
  return t

def cell (fn src kind flags : USize) : BaseIO USize := do
  let t ← alloc Tk.cellBytes Tag.task.toUSize 1
  let _ ← store (t + Tk.value) 0
  let _ ← store (t + Tk.imp) (t + Tk.job)
  let _ ← store (t + Tk.job + oRun) (← runCode)
  let _ ← store (t + Tk.job + oState) 0
  let _ ← store (t + Tk.job + oPrev) 0
  let _ ← store (t + Tk.job + oNext) 0
  let _ ← store (t + Tk.fn) fn
  let _ ← store (t + Tk.src) src
  let _ ← store (t + Tk.kind) kind
  let _ ← store (t + Tk.flags) flags
  let _ ← store (t + Tk.deps) 0
  let _ ← store (t + Tk.nextDep) 0
  if flags &&& fKeep != 0 then
    let _ ← inc t
  return t

def liveEndLocked (p : USize) : BaseIO Bool := do
  let n := (← load (p + pLive)) - 1
  let _ ← store (p + pLive) n
  if n == 0 && (← load (p + pWaiters)) != 0 then
    let _ ← store (p + pDone) ((← load (p + pDone)) + 1)
    return true
  return false

@[inline] def unparkIf (p : USize) (b : Bool) : BaseIO UInt8 :=
  if b then thrUnpark (p + pDone) else pure 0

def startLocked (p t : USize) : BaseIO UInt8 := do
  let _ ← store (p + pLive) ((← load (p + pLive)) + 1)
  let fl ← load (t + Tk.flags)
  if fl &&& fSync != 0 then
    let _ ← store (t + Tk.job + oState) runningOwn
    let _ ← unlock p
    runOnce (t + Tk.job)
  else if fl &&& fDedicated != 0 then
    let _ ← store (t + Tk.job + oState) runningOwn
    let _ ← unlock p
    thrMore (t + Tk.job)
  else
    let _ ← store (t + Tk.job + oState) queuedOwn
    let _ ← enqueue p (t + Tk.job)
    let w ← load (p + pWaiters)
    let _ ← if w != 0 then store (p + pDone) ((← load (p + pDone)) + 1) else pure 0
    let _ ← wake p
    unparkIf p (w != 0)

def addDepLocked (p t d : USize) : BaseIO UInt8 := do
  if (← load (t + Tk.value)) != 0 then startLocked p d else
  let _ ← store (d + Tk.nextDep) (← load (t + Tk.deps))
  let _ ← store (t + Tk.deps) d
  unlock p

partial def freeDeps (d : USize) : BaseIO UInt8 := do
  if d == 0 then return 0
  let n ← load (d + Tk.nextDep)
  let _ ← free d
  freeDeps n

partial def startDeps (p d canceled : USize) : BaseIO UInt8 := do
  if d == 0 then return 0
  let n ← load (d + Tk.nextDep)
  let _ ← store (d + Tk.nextDep) 0
  let _ ← lock p
  if (← load (d + Tk.flags)) &&& fDeleted != 0 then
    let _ ← unlock p
    let _ ← free d
    startDeps p n canceled
  else
    let _ ← if canceled != 0 then setFlag d fCanceled else pure 0
    let _ ← startLocked p d
    startDeps p n canceled

def publishLocked (p t v live : USize) : BaseIO UInt8 := do
  let deps ← load (t + Tk.deps)
  let canceled := (← load (t + Tk.flags)) &&& fCanceled
  let _ ← store (t + Tk.deps) 0
  let _ ← store (t + Tk.imp) 0
  let _ ← store (t + Tk.job + oState) done
  let _ ← store (t + Tk.value) v
  let _ ← store (p + pDone) ((← load (p + pDone)) + 1)
  let w ← load (p + pWaiters)
  let _ ← unlock p
  let _ ← unparkIf p (w != 0)
  let _ ← startDeps p deps canceled
  if live == 0 then return 0
  let _ ← lock p
  let wk ← liveEndLocked p
  let _ ← unlock p
  unparkIf p wk

def complete (p t v : USize) : BaseIO UInt8 := do
  let _ ← markMt v
  let _ ← lock p
  if (← load (t + Tk.flags)) &&& fDeleted != 0 then
    let deps ← load (t + Tk.deps)
    let wk ← liveEndLocked p
    let _ ← unlock p
    let _ ← unparkIf p wk
    let _ ← dec v
    let _ ← freeDeps deps
    free t
  else publishLocked p t v 1

def takeValue (t : USize) : BaseIO USize := do
  let v ← load (t + Tk.value)
  let _ ← inc v
  let _ ← dec t
  return v

def waitInner (p t t2 : USize) : BaseIO UInt8 := do
  let _ ← lock p
  if (← load (t + Tk.flags)) &&& fDeleted != 0 then
    let deps ← load (t + Tk.deps)
    let wk ← liveEndLocked p
    let _ ← unlock p
    let _ ← unparkIf p wk
    let _ ← dec t2
    let _ ← freeDeps deps
    free t
  else
    let _ ← store (t + Tk.kind) kInner
    let _ ← store (t + Tk.fn) t2
    let _ ← store (t + Tk.job + oState) 0
    let wk ← liveEndLocked p
    let _ ← addDepLocked p t2 t
    unparkIf p wk

def finishRun (p t v : USize) : BaseIO UInt8 := do
  let _ ← if (← load (t + Tk.flags)) &&& fKeep != 0 then dec t else pure 0
  complete p t v

def swapStd (a i v : USize) : BaseIO USize := do
  let o ← load (a + i * w)
  let _ ← store (a + i * w) v
  return o

def restoreStd (a i v : USize) : BaseIO UInt8 := do
  let o ← swapStd a i v
  if o != 0 then dec o else return 0

def applyTask (f x io : USize) : BaseIO USize := do
  let a ← stdWords
  if a == 0 then return (← if io != 0 then apply2 f x box0 else apply1 f x)
  let s0 ← swapStd a 0 0
  let s1 ← swapStd a 1 0
  let s2 ← swapStd a 2 0
  let r ← if io != 0 then apply2 f x box0 else apply1 f x
  let _ ← restoreStd a 0 s0
  let _ ← restoreStd a 1 s1
  let _ ← restoreStd a 2 s2
  return r

def run (j : USize) : BaseIO UInt8 := do
  let t := j - Tk.job
  let p ← pool
  let kind ← load (t + Tk.kind)
  let fn ← load (t + Tk.fn)
  let _ ← store (t + Tk.fn) 0
  let src ← load (t + Tk.src)
  let _ ← store (t + Tk.src) 0
  let old ← cur
  let _ ← setCur t
  let r ← if kind == kSpawn then applyTask fn box0 0
    else if kind == kInner then pure fn
    else do
      let a ← takeValue src
      applyTask fn a (if kind == kMap || kind == kBind then 0 else 1)
  let _ ← setCur old
  if kind == kBind || kind == kBindIO || kind == kInner then
    if (← load (r + Tk.value)) == 0 then waitInner p t r
    else finishRun p t (← takeValue r)
  else finishRun p t r

def spawn (c prio keep : USize) : BaseIO USize := do
  let p ← pool
  if (← limit p) ≤ 1 then mkPure (← applyTask c box0 0) else
  let _ ← markMt c
  let t ← cell c 0 kSpawn (flagsOf prio 0 keep)
  let _ ← lock p
  let _ ← startLocked p t
  return t

def target (t fuel : USize) : BaseIO USize := do
  if (← load (t + Tk.job + oState)) != 0 then return t
  if _h : fuel == 0 then return t
  let k ← load (t + Tk.kind)
  let s ← if k == kInner then load (t + Tk.fn) else if k == kPromise || k == kSpawn then pure 0 else load (t + Tk.src)
  if s == 0 then return t
  if (← load (s + Tk.value)) != 0 then return t
  target s (fuel - 1)
termination_by fuel.toNat

@[inline] def reach (l : USize) : USize := if l ≤ 1 then 0 - 1 else 16

def parkLocked (p : USize) (grow : Bool) : BaseIO UInt8 := do
  let c ← cur
  let grow ← if grow && c != 0 then do
      let f ← load (c + Tk.flags)
      pure (f &&& fDedicated == 0)
    else pure false
  let _ ← store (p + pWaiters) ((← load (p + pWaiters)) + 1)
  let w ← load (p + pDone)
  let _ ← if grow then do
      let _ ← store (p + pLimit) ((← load (p + pLimit)) + 1)
      if (← load (p + pHead)) != 0 then wake p else unlock p
    else unlock p
  let _ ← thrPark (p + pDone) w
  let _ ← lock p
  let _ ← store (p + pWaiters) ((← load (p + pWaiters)) - 1)
  let _ ← if grow then store (p + pLimit) ((← load (p + pLimit)) - 1) else pure 0
  unlock p

def runHere (p u : USize) : BaseIO UInt8 := do
  let _ ← unlink p (u + Tk.job)
  let _ ← store (u + Tk.job + oState) runningOwn
  let _ ← unlock p
  runOnce (u + Tk.job)

partial def get (t : USize) : BaseIO USize := do
  let v ← load (t + Tk.value)
  if v != 0 then return v
  let p ← pool
  let _ ← lock p
  let v ← load (t + Tk.value)
  if v != 0 then
    let _ ← unlock p
    return v
  let u ← target t (reach (← load (p + pLimit)))
  let _ ← if (← load (u + Tk.job + oState)) == queuedOwn then runHere p u else parkLocked p true
  get t

def getOwn (t : USize) : BaseIO USize := do
  let v ← get t
  let _ ← inc v
  let _ ← dec t
  return v

def pureTask (v : USize) : BaseIO USize := mkPure v

def map (f t prio sync keep io : USize) : BaseIO USize := do
  let p ← pool
  let l ← limit p
  if (← load (t + Tk.value)) != 0 && (l ≤ 1 || sync != 0) then
    let a ← getOwn t
    mkPure (← if io != 0 then apply2 f a box0 else apply1 f a)
  else
  let _ ← markMt f
  let _ ← markMt t
  let d ← cell f t (if io != 0 then kMapIO else kMap) (flagsOf prio sync keep)
  let _ ← lock p
  let _ ← addDepLocked p t d
  return d

def bind (x f prio sync keep io : USize) : BaseIO USize := do
  let p ← pool
  let l ← limit p
  if (← load (x + Tk.value)) != 0 && (l ≤ 1 || sync != 0) then
    let a ← getOwn x
    if io != 0 then apply2 f a box0 else apply1 f a
  else
  let _ ← markMt f
  let _ ← markMt x
  let d ← cell f x (if io != 0 then kBindIO else kBind) (flagsOf prio sync keep)
  let _ ← lock p
  let _ ← addDepLocked p x d
  return d

def cancel (t : USize) : BaseIO UInt8 := do
  if (← load (t + Tk.value)) != 0 then return 0
  let p ← pool
  let _ ← lock p
  let _ ← if (← load (t + Tk.value)) == 0 then setFlag t fCanceled else pure 0
  unlock p

def checkCanceled : BaseIO UInt8 := do
  let t ← cur
  if t == 0 then return 0
  if (← load (t + Tk.flags)) &&& fCanceled != 0 then return 1
  let p ← pool
  return if (← load (p + pShut)) != 0 then 1 else 0

def state (t : USize) : BaseIO UInt8 := do
  if (← load (t + Tk.value)) != 0 then return 2
  let p ← pool
  let _ ← lock p
  let v ← load (t + Tk.value)
  let fn ← load (t + Tk.fn)
  let _ ← unlock p
  return if v != 0 then 2 else if fn != 0 then 0 else 1

partial def firstDone (l : USize) : BaseIO USize := do
  if l &&& 1 != 0 then return 0
  let t ← load (l + 8)
  if (← load (t + Tk.value)) != 0 then return t
  firstDone (← load (l + 8 + w))

partial def firstQueued (l fuel : USize) : BaseIO USize := do
  if l &&& 1 != 0 then return 0
  let t ← load (l + 8)
  if (← load (t + Tk.value)) == 0 then
    let u ← target t fuel
    if (← load (u + Tk.job + oState)) == queuedOwn then return u
  firstQueued (← load (l + 8 + w)) fuel

partial def waitAny (l : USize) : BaseIO USize := do
  let t ← firstDone l
  if t != 0 then return t
  let p ← pool
  let _ ← lock p
  let t ← firstDone l
  if t != 0 then
    let _ ← unlock p
    return t
  let u ← firstQueued l (reach (← load (p + pLimit)))
  let _ ← if u != 0 then runHere p u else parkLocked p false
  waitAny l

def promiseNew : BaseIO USize := do
  let _ ← limit (← pool)
  let t ← cell 0 0 kPromise 0
  let o ← alloc 16 Tag.promise.toUSize 0
  let _ ← store (o + 8) t
  return o

def promiseResolve (v o : USize) : BaseIO UInt8 := do
  let t ← load (o + 8)
  if (← load (t + Tk.value)) != 0 then return (← dec v)
  let s ← mkSome v
  let _ ← markMt s
  let p ← pool
  let _ ← lock p
  if (← load (t + Tk.value)) != 0 then
    let _ ← unlock p
    dec s
  else publishLocked p t s 0

def promiseResult (o : USize) : BaseIO USize := do
  let t ← load (o + 8)
  let _ ← inc t
  return t

def promiseRelease (o : USize) : BaseIO UInt8 := do
  let t ← load (o + 8)
  let p ← pool
  let _ ← lock p
  let _ ← if (← load (t + Tk.value)) != 0 then unlock p else publishLocked p t box0 0
  let _ ← dec t
  free o

def release (t : USize) : BaseIO UInt8 := do
  let v ← load (t + Tk.value)
  if v != 0 then
    let _ ← dec v
    return (← free t)
  let p ← pool
  let _ ← lock p
  let v ← load (t + Tk.value)
  if v != 0 then
    let _ ← unlock p
    let _ ← dec v
    return (← free t)
  let s ← load (t + Tk.job + oState)
  let _ ← setFlag t (fDeleted ||| fCanceled)
  if s == runningOwn then return (← unlock p)
  let fn ← load (t + Tk.fn)
  let _ ← store (t + Tk.fn) 0
  let src ← load (t + Tk.src)
  let _ ← store (t + Tk.src) 0
  let deps ← load (t + Tk.deps)
  let _ ← store (t + Tk.deps) 0
  let k ← load (t + Tk.kind)
  let wk ← if s == queuedOwn then do
      let _ ← unlink p (t + Tk.job)
      liveEndLocked p
    else pure false
  let _ ← unlock p
  let _ ← unparkIf p wk
  let _ ← freeDeps deps
  let _ ← if fn != 0 then dec fn else pure 0
  let _ ← if src != 0 then dec src else pure 0
  if s == queuedOwn || k == kPromise then free t else return 0

partial def drain (p : USize) : BaseIO UInt8 := do
  let _ ← lock p
  let j ← load (p + pHead)
  if j != 0 then
    let _ ← unlink p j
    let _ ← takeState j
    let _ ← unlock p
    let _ ← runJob j
    drain p
  else if (← load (p + pLive)) == 0 then unlock p
  else
    let _ ← store (p + pWaiters) ((← load (p + pWaiters)) + 1)
    let w ← load (p + pDone)
    let _ ← unlock p
    let _ ← thrPark (p + pDone) w
    let _ ← lock p
    let _ ← store (p + pWaiters) ((← load (p + pWaiters)) - 1)
    let _ ← unlock p
    drain p

def finalize : BaseIO UInt8 := do
  let p ← pool
  if (← load (p + pLimit)) == 0 then return 0
  let _ ← store (p + pShut) 1
  drain p

end HplRt.Task
