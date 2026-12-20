module

public import HplRt.Release
public import HplRt.Obj
public import HplRt.Wf
public import HplRt.Loop

@[expose] public section

namespace HplRt.Apply
open HplRt.Layout
open HplRt.Release (ioLoadW ioLoad16 ioLoad32)
open HplRt.Obj (ioStoreW ioAlloc ioFree ioOutOfMemory)
open HplRt.Mem (ioInc ioDecRef ioObjFree)

@[extern "hpl_mem_o_alloc_closure"] opaque allocClosure (fn arity fixed : USize) : BaseIO USize
@[extern "hpl_mem_o_apply_call"] opaque call (fn n buf : USize) : BaseIO USize

@[inline] def maxArgs : USize := 16

@[inline] def dec (o : USize) : BaseIO UInt8 := if o &&& 1 != 0 then pure 0 else ioDecRef o

def decWords (s so i k : USize) : BaseIO UInt8 :=
  Loop.up i k () (fun j _ => do
    let _ ← dec (← ioLoadW s (so + w * j))
    return .next ()) fun _ => return 0

def moveWords (d dof s so i k : USize) (share : Bool) : BaseIO UInt8 :=
  Loop.up i k () (fun j _ => do
    let x ← ioLoadW s (so + w * j)
    let _ ← ioStoreW d (dof + w * j) x
    if share then let _ ← ioInc x
    return .next ()) fun _ => return 0

@[inline] def words (n : USize) : BaseIO USize := do
  let b ← ioAlloc (w * n)
  if b == 0 then ioOutOfMemory else pure b

mutual
@[inline] partial def core (f n as aoff buf : USize) : BaseIO USize := do
  if f &&& 1 != 0 then
    let _ ← decWords as aoff 0 n
    return f
  let arity := (← ioLoad16 f Clo.arity).toUSize
  let fixed := (← ioLoad16 f Clo.fixed).toUSize
  let fn ← ioLoadW f Clo.fn
  if arity > fixed + n then
    let r ← allocClosure fn arity (fixed + n)
    if (← ioLoad32 f 0) == 1 then
      let _ ← moveWords r Clo.objs f Clo.objs 0 fixed false
      let _ ← ioObjFree f
    else
      let _ ← moveWords r Clo.objs f Clo.objs 0 fixed true
      let _ ← ioDecRef f
    let _ ← moveWords r (Clo.objs + w * fixed) as aoff 0 n false
    return r
  let m := arity - fixed
  let big := arity > maxArgs
  let ex ← if big then pure false else do pure ((← ioLoad32 f 0) == 1)
  let b ← if big then words arity else pure buf
  let _ ← moveWords b 0 f Clo.objs 0 fixed (!ex)
  let _ ← moveWords b (w * fixed) as aoff 0 m false
  let r ← call fn arity b
  if big then let _ ← ioFree b
  let _ ← if ex then ioObjFree f else ioDecRef f
  if m == n then return r
  more r (n - m) as (aoff + w * m) buf

partial def more (f n as aoff buf : USize) : BaseIO USize := core f n as aoff buf
end

def applyIO (f n as buf : USize) : BaseIO USize := core f n as 0 buf

end HplRt.Apply
