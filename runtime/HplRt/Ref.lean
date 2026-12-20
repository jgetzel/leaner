module

public import HplRt.Apply

@[expose] public section

namespace HplRt.Ref
open HplRt.Layout
open HplRt.Mem (ioLoadW ioLoad32 ioStoreW ioStore8 ioStore32 ioXchgW ioAloadW ioAstoreW ioAcasW ioInc)
open HplRt.Obj (allocSmallCore)
open HplRt.Apply (dec)

@[extern "hpl_mem_o_apply1"] opaque apply1 (f a : USize) : BaseIO USize
@[extern "hpl_mem_o_mark_mt"] opaque markMt (o : USize) : BaseIO UInt8
@[extern "hpl_mem_o_null_ref"] opaque nullRef : BaseIO USize

@[inline] def box0 : USize := 1

@[inline] def maybeMt (o : USize) : BaseIO Bool := do return (← ioLoad32 .mt o 0) - 1 ≥ 0x7FFFFFFF

partial def waitValue (t : USize) : BaseIO USize := do
  let r ← ioAloadW t Cell.value
  if r != 0 then return r
  waitValue t

def thunkGetCore (t : USize) : BaseIO USize := do
  if unlikely (← maybeMt t) then
    let c ← ioXchgW t Cell.closure 0
    if c == 0 then return (← waitValue t)
    let r ← apply1 c box0
    let _ ← markMt r
    let _ ← ioAstoreW t Cell.value r
    return r
  let c ← ioLoadW t Cell.closure
  let _ ← ioStoreW t Cell.closure 0
  let r ← apply1 c box0
  let _ ← ioStoreW t Cell.value r
  return r

def mkRef (a : USize) : BaseIO USize := do
  let o ← allocSmallCore 16
  let _ ← ioStore32 o 0 1
  let _ ← ioStore8 o Hdr.other 0
  let _ ← ioStore8 o Hdr.tag Tag.ref
  let _ ← ioStoreW o Cell.value a
  return o

partial def takeShared (r : USize) : BaseIO USize := do
  let v ← ioXchgW r Cell.value 0
  if v != 0 then return v
  takeShared r

def get (r : USize) : BaseIO USize := do
  if unlikely (← maybeMt r) then
    let v ← takeShared r
    let _ ← ioInc v
    let _ ← ioXchgW r Cell.value v
    return v
  let v ← ioLoadW r Cell.value
  let _ ← ioInc v
  return v

def take (r : USize) : BaseIO USize := do
  if unlikely (← maybeMt r) then return (← takeShared r)
  let v ← ioLoadW r Cell.value
  let _ ← ioStoreW r Cell.value 0
  return v

def put (r a : USize) : BaseIO UInt8 := do
  if unlikely (← maybeMt r) then
    let _ ← markMt a
    let _ ← ioXchgW r Cell.value a
    return 0
  let old ← ioLoadW r Cell.value
  if old != 0 then let _ ← dec old
  ioStoreW r Cell.value a

partial def swapShared (r a : USize) : BaseIO USize := do
  let old ← ioAloadW r Cell.value
  if old != 0 then
    if ← ioAcasW r Cell.value old a then return old
  swapShared r a

def swapMt (r a : USize) : BaseIO USize := do
  let _ ← markMt a
  swapShared r a

def swap (r a : USize) : BaseIO USize := do
  if unlikely (← maybeMt r) then return (← swapMt r a)
  let old ← ioLoadW r Cell.value
  if unlikely (old == 0) then
    let _ ← nullRef
  let _ ← ioStoreW r Cell.value a
  return old

def sameRef (r1 r2 : USize) : BaseIO Bool := return r1 == r2

def thunkGetCoreIO (t : USize) : BaseIO USize := thunkGetCore t
def mkRefIO (a : USize) : BaseIO USize := mkRef a
def getIO (r : USize) : BaseIO USize := get r
def takeIO (r : USize) : BaseIO USize := take r
def putIO (r a : USize) : BaseIO UInt8 := put r a
def swapIO (r a : USize) : BaseIO USize := swap r a
def sameRefIO (r1 r2 : USize) : BaseIO Bool := sameRef r1 r2

end HplRt.Ref
