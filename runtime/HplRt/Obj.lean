module

public import HplRt.Copy
public import HplRt.Hint

@[expose] public section

namespace HplRt.Obj
open HplRt.Layout

class ObjMem (m : Type → Type) extends Mem.RawMem m where
  load8 : USize → USize → m UInt8
  load16 : USize → USize → m UInt16
  load32 : Mem.Threads → USize → USize → m UInt32
  loadW : USize → USize → m USize
  load64 : USize → USize → m UInt64
  store8 : USize → USize → UInt8 → m UInt8
  store16 : USize → USize → UInt16 → m UInt8
  store32 : USize → USize → UInt32 → m UInt8
  storeW : USize → USize → USize → m UInt8
  store64 : USize → USize → UInt64 → m UInt8
  copy : USize → USize → USize → m UInt8
  zero : USize → USize → USize → m UInt8
  outOfMemory : m USize
  heartbeat : m UInt8
  allocSmall : USize → m USize
  alloc : USize → m USize
  free : USize → m UInt8
  leanFreeLinked : m Bool
  leanFree : USize → m UInt8

export Mem (ioStoreW ioOutOfMemory)

@[extern "hpl_mem_o_heartbeat"] opaque ioHeartbeat : BaseIO UInt8
@[extern "hpl_mem_o_small"] opaque ioAllocSmall (n : USize) : BaseIO USize
@[extern "hpl_mem_o_alloc"] opaque ioAlloc (n : USize) : BaseIO USize
@[extern "hpl_mem_o_free"] opaque ioFree (o : USize) : BaseIO UInt8
@[extern "hpl_mem_o_lean_free_linked"] opaque ioLeanFreeLinked : BaseIO Bool
@[extern "hpl_mem_o_lean_free"] opaque ioLeanFree (o : USize) : BaseIO UInt8

instance : ObjMem BaseIO where
  toRawMem := inferInstance
  load8 := Mem.ioLoad8
  load16 := Mem.ioLoad16
  load32 := Mem.ioLoad32
  loadW := Mem.ioLoadW
  load64 := Mem.ioLoad64
  store8 := Mem.ioStore8
  store16 := Mem.ioStore16
  store32 := Mem.ioStore32
  storeW := Mem.ioStoreW
  store64 := Mem.ioStore64
  copy := Mem.ioCopy
  zero := Mem.ioZero
  outOfMemory := Mem.ioOutOfMemory
  heartbeat := ioHeartbeat
  allocSmall := ioAllocSmall
  alloc := ioAlloc
  free := ioFree
  leanFreeLinked := ioLeanFreeLinked
  leanFree := ioLeanFree

@[inline] def smallMax : USize := 128 * w

variable {m : Type → Type} [Monad m] [ObjMem m]

@[inline] def orPanic (p : USize) : m USize := do
  if unlikely (p == 0) then
    let _ ← ObjMem.outOfMemory (m := m)
  return p

@[inline] def allocSmallCore (sz : UInt32) : m USize := do
  let _ ← ObjMem.heartbeat (m := m)
  let o ← orPanic (← ObjMem.allocSmall sz.toUSize)
  let _ ← ObjMem.store16 o Hdr.csSz sz.toUInt16
  return o

@[inline] def allocObject (sz : USize) : m USize := do
  let o ← orPanic (← ObjMem.alloc sz)
  let _ ← ObjMem.store16 o Hdr.csSz 0
  return o

@[inline] def freeObject (o : USize) : m UInt8 := do
  let t ← ObjMem.load8 o Hdr.tag
  let linked ← ObjMem.leanFreeLinked (m := m)
  if t == Tag.mpz && linked then ObjMem.leanFree o else ObjMem.free o

@[inline] def allocCtor (tag numObjs scalarSz : UInt32) : m USize := do
  let sz0 := Hdr.size + w * numObjs.toUSize + scalarSz.toUSize
  let sz := (sz0 + 7) &&& ~~~7
  let _ ← ObjMem.heartbeat (m := m)
  let p ← if sz ≤ smallMax then ObjMem.allocSmall sz else ObjMem.alloc sz
  let o ← orPanic p
  let _ ← ObjMem.store16 o Hdr.csSz sz.toUInt16
  if sz > sz0 then
    let _ ← ObjMem.storeW o (sz - w) 0
  let _ ← ObjMem.store32 o 0 1
  let _ ← ObjMem.store8 o Hdr.other numObjs.toUInt8
  let _ ← ObjMem.store8 o Hdr.tag tag.toUInt8
  return o

def allocSmallCoreIO (sz : UInt32) : BaseIO USize := allocSmallCore sz
def allocObjectIO (sz : USize) : BaseIO USize := allocObject sz
def freeObjectIO (o : USize) : BaseIO UInt8 := freeObject o
def allocCtorIO (tag numObjs scalarSz : UInt32) : BaseIO USize := allocCtor tag numObjs scalarSz
def incHeartbeatIO : BaseIO UInt8 := ObjMem.heartbeat

end HplRt.Obj
