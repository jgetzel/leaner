module

public import HplRt.Obj
public import HplRt.Loop

@[expose] public section

namespace HplRt.Release
open HplRt.Layout
open HplRt.Obj

class RelMem (m : Type → Type) extends ObjMem m where
  rcAdd : USize → UInt32 → m UInt32
  rcSub : USize → UInt32 → m UInt8
  freeSmall : USize → m UInt8
  taskRelease : USize → m UInt8
  promiseRelease : USize → m UInt8
  taskWait : USize → m USize
  finalize : USize → USize → m UInt8
  foreach : USize → USize → USize → m UInt8
  lsanIgnore : USize → m UInt8
  unreachable : m UInt8

export Mem (ioLoadW ioLoad16)

@[inline] def ioLoad32 (o off : USize) : BaseIO UInt32 := Mem.ioLoad32 .mt o off

@[extern "hpl_mem_o_rc_add"] opaque ioRcAdd (o : USize) (v : UInt32) : BaseIO UInt32
@[extern "hpl_mem_o_rc_sub"] opaque ioRcSub (o : USize) (v : UInt32) : BaseIO UInt8
@[extern "hpl_mem_o_free_small"] opaque ioFreeSmall (o : USize) : BaseIO UInt8
@[extern "hpl_mem_o_task_release"] opaque ioTaskRelease (o : USize) : BaseIO UInt8
@[extern "hpl_mem_o_promise_release"] opaque ioPromiseRelease (o : USize) : BaseIO UInt8
@[extern "hpl_mem_o_task_wait"] opaque ioTaskWait (o : USize) : BaseIO USize
@[extern "hpl_mem_o_finalize"] opaque ioFinalize (f d : USize) : BaseIO UInt8
@[extern "hpl_mem_o_foreach"] opaque ioForeach (f d c : USize) : BaseIO UInt8
@[extern "hpl_mem_o_lsan_ignore"] opaque ioLsanIgnore (o : USize) : BaseIO UInt8
@[extern "hpl_mem_o_unreachable"] opaque ioUnreachable : BaseIO UInt8

instance : RelMem BaseIO where
  toObjMem := inferInstance
  rcAdd := ioRcAdd
  rcSub := ioRcSub
  freeSmall := ioFreeSmall
  taskRelease := ioTaskRelease
  promiseRelease := ioPromiseRelease
  taskWait := ioTaskWait
  finalize := ioFinalize
  foreach := ioForeach
  lsanIgnore := ioLsanIgnore
  unreachable := ioUnreachable

@[inline] def stickyDropU : UInt32 := 0xA0000000

@[inline] def neverFreed (rc : UInt32) : Bool := rc ≤ stickyDropU

@[inline] def aboveOne (rc : UInt32) : Bool := rc - 2 < 0x7FFFFFFE

variable {m : Type → Type} [Monad m] [RelMem m]

@[inline] def next (o : USize) : m USize := do
  if w == 8 then
    let lo ← ObjMem.load32 .mt o 0
    let hi ← ObjMem.load16 o 4
    return lo.toUSize ||| (hi.toUSize <<< 32)
  else ObjMem.loadW o 0

@[inline] def push (o todo : USize) : m USize := do
  if w == 8 then
    let hi ← ObjMem.load16 o 6
    let _ ← ObjMem.storeW o 0 ((hi.toUSize <<< 48) ||| todo)
  else
    let _ ← ObjMem.storeW o 0 todo
  return o

def decField (o todo : USize) : m USize := do
  if o &&& 1 == 1 then return todo
  let rc ← ObjMem.load32 .mt o 0
  if unlikely (!aboveOne rc) then
    if rc == 1 then push o todo
    else if neverFreed rc then return todo
    else if (← RelMem.rcAdd o 1) == 0xFFFFFFFF then push o todo
    else return todo
  else
    let _ ← ObjMem.store32 o 0 (rc - 1)
    return todo

@[inline] def tagOf (h : UInt16) : UInt8 := (h >>> 8).toUInt8

@[inline] def header (o : USize) : m UInt16 := ObjMem.load16 o Hdr.other

@[inline] def words {α : Type} (p n : USize) (a : α) (f : USize → α → m α) : m α :=
  Loop.up 0 n a (fun i a => do return .next (← f (← ObjMem.loadW p (w * i)) a)) pure

@[inline] def optWord {α : Type} (o off : USize) (a : α) (f : USize → α → m α) : m α := do
  let v ← ObjMem.loadW o off
  if v == 0 then return a else f v a

@[inline] def fields {α : Type} (o : USize) (h : UInt16) (a : α) (f : USize → α → m α) : m α :=
  words (o + Ctor.fields) h.toUInt8.toUSize a f

@[inline] def children {α : Type} (o : USize) (h : UInt16) (a : α) (f : USize → α → m α) : m α := do
  let tag := tagOf h
  if unlikely (tag > Tag.maxCtor) then
    if tag == Tag.closure then words (o + Clo.objs) (← ObjMem.load16 o Clo.fixed).toUSize a f
    else if tag == Tag.array then words (o + Buf.data) (← ObjMem.loadW o Buf.size) a f
    else if tag == Tag.thunk then optWord o Cell.value (← optWord o Cell.closure a f) f
    else if tag == Tag.ref then optWord o Cell.value a f
    else return a
  else fields o h a f

def delOther (o : USize) (h : UInt16) (todo : USize) : m USize := do
  let tag := tagOf h
  let todo ← children o h todo decField
  if tag == Tag.closure || tag == Tag.array || tag == Tag.sarray || tag == Tag.string then
    let _ ← ObjMem.free o
  else if tag == Tag.mpz then
    let _ ← if ← ObjMem.leanFreeLinked (m := m) then ObjMem.leanFree o else ObjMem.free o
  else if tag == Tag.thunk || tag == Tag.ref then
    let _ ← RelMem.freeSmall o
  else if tag == Tag.task then
    let _ ← RelMem.taskRelease o
  else if tag == Tag.promise then
    let _ ← RelMem.promiseRelease o
  else if tag == Tag.external then
    let c ← ObjMem.loadW o Ext.cls
    let _ ← RelMem.finalize (← ObjMem.loadW c 0) (← ObjMem.loadW o Ext.data)
    let _ ← RelMem.freeSmall o
  else
    let _ ← RelMem.unreachable (m := m)
  return todo

@[inline] def del (o todo : USize) : m USize := do
  let h ← header o
  if unlikely (tagOf h > Tag.maxCtor) then delOther o h todo
  else
    let todo ← fields o h todo decField
    let _ ← RelMem.freeSmall o
    return todo

partial def drain [Inhabited (m UInt8)] (o todo : USize) : m UInt8 := do
  let todo ← del o todo
  if todo == 0 then return 0
  drain todo (← next todo)

@[inline] def decRefCold [Inhabited (m UInt8)] (o : USize) : m UInt8 := do
  let rc ← ObjMem.load32 .mt o 0
  if rc != 1 then
    if unlikely (neverFreed rc) then return 0
    if (← RelMem.rcAdd o 1) != 0xFFFFFFFF then return 0
  drain o 0

@[inline] def dec [Inhabited (m UInt8)] (o : USize) : m UInt8 := do
  let rc ← ObjMem.load32 .mt o 0
  if aboveOne rc then ObjMem.store32 o 0 (rc - 1)
  else if rc != 0 then decRefCold o
  else return 0

@[inline] def incMax : USize := 0x10000
@[inline] def stuckSt : UInt32 := 0x80010000
@[inline] def sticky : UInt32 := 0x90000000

def incHugeMt [Inhabited (m UInt8)] (o n : USize) : m UInt8 := do
  if _h : n == 0 then return 0
  if !((← ObjMem.load32 .mt o 0) > sticky) then return 0
  let chunk := if n < incMax then n else incMax
  let _ ← RelMem.rcSub o chunk.toUInt32
  incHugeMt o (n - chunk)
termination_by n.toNat
decreasing_by exact HplRt.usize_sub_ite_lt _h (HplRt.usize_lit_ne_zero (by decide) (by decide))

def incRefHugeN [Inhabited (m UInt8)] (o n : USize) : m UInt8 := do
  let rc ← ObjMem.load32 .mt o 0
  if rc - 1 < 0x7FFFFFFF then
    if n > (0x7FFFFFFF - rc).toUSize then ObjMem.store32 o 0 stuckSt
    else ObjMem.store32 o 0 (rc + n.toUInt32)
  else incHugeMt o n

@[inline] def todoInit (t cap : USize) : m UInt8 := do
  let _ ← ObjMem.storeW t 0 (t + 3 * w)
  let _ ← ObjMem.storeW t w 0
  ObjMem.storeW t (2 * w) cap

@[noinline] def todoGrow (t : USize) : m UInt8 := do
  let a ← ObjMem.loadW t 0
  let n ← ObjMem.loadW t w
  let cap := 2 * (← ObjMem.loadW t (2 * w))
  let b ← orPanic (← ObjMem.alloc (w * cap))
  let _ ← ObjMem.copy b a (w * n)
  if a != t + 3 * w then
    let _ ← ObjMem.free a
  let _ ← ObjMem.storeW t 0 b
  ObjMem.storeW t (2 * w) cap

@[inline] def todoPush (t v : USize) : m UInt8 := do
  let n ← ObjMem.loadW t w
  if unlikely (n == (← ObjMem.loadW t (2 * w))) then
    let _ ← todoGrow t
  let _ ← ObjMem.storeW (← ObjMem.loadW t 0) (w * n) v
  ObjMem.storeW t w (n + 1)

@[inline] def todoPop (t : USize) : m USize := do
  let n ← ObjMem.loadW t w
  if n == 0 then return 0
  let _ ← ObjMem.storeW t w (n - 1)
  ObjMem.loadW (← ObjMem.loadW t 0) (w * (n - 1))

@[inline] def todoDone (t : USize) : m UInt8 := do
  let a ← ObjMem.loadW t 0
  if a != t + 3 * w then ObjMem.free a else return 0

def todoChildren (t o : USize) (h : UInt16) : m UInt8 := children o h 0 fun c _ => todoPush t c

@[inline] def closure1 (f : USize) : m USize := do
  let c ← allocObject Clo.objs
  let _ ← ObjMem.store32 c 0 1
  let _ ← ObjMem.store8 c Hdr.other 0
  let _ ← ObjMem.store8 c Hdr.tag Tag.closure
  let _ ← ObjMem.storeW c Clo.fn f
  let _ ← ObjMem.store16 c Clo.arity 1
  let _ ← ObjMem.store16 c Clo.fixed 0
  return c

def externalEach [Inhabited (m UInt8)] (o f : USize) : m UInt8 := do
  let fn ← closure1 f
  let c ← ObjMem.loadW o Ext.cls
  let _ ← RelMem.foreach (← ObjMem.loadW c w) (← ObjMem.loadW o Ext.data) fn
  dec fn

partial def markPersistentLoop [Inhabited (m UInt8)] (t f : USize) : m UInt8 := do
  let o ← todoPop t
  if o == 0 then return 0
  if o &&& 1 == 1 then return ← markPersistentLoop t f
  if (← ObjMem.load32 .mt o 0) == 0 then return ← markPersistentLoop t f
  let h ← header o
  let tag := tagOf h
  let _ ← ObjMem.store32 o 0 0
  if tag == Tag.task then
    let _ ← todoPush t (← RelMem.taskWait o)
  else if tag == Tag.promise then
    let _ ← todoPush t (← ObjMem.loadW o Prom.result)
  else
    let _ ← RelMem.lsanIgnore o
    if tag == Tag.external then
      let _ ← externalEach o f
    else
      let _ ← todoChildren t o h
  markPersistentLoop t f

def markPersistent [Inhabited (m UInt8)] (o t cap f : USize) : m UInt8 := do
  let _ ← todoInit t cap
  let _ ← todoPush t o
  let _ ← markPersistentLoop t f
  todoDone t

@[inline] def unshared (rc : UInt32) : Bool := rc - 1 < 0x7FFFFFFF || rc - 0x80000000 ≤ stuckSt - 0x80000000

@[inline] def markMtRc (rc : UInt32) : UInt32 := if rc - 1 < 0x5FFFFFFF then 0 - rc else sticky

partial def markMtLoop [Inhabited (m UInt8)] (t f : USize) : m UInt8 := do
  let o ← todoPop t
  if o == 0 then return 0
  if o &&& 1 == 1 then return ← markMtLoop t f
  let rc ← ObjMem.load32 .mt o 0
  if !unshared rc then return ← markMtLoop t f
  let h ← header o
  let tag := tagOf h
  let _ ← ObjMem.store32 o 0 (markMtRc rc)
  if tag == Tag.task then
    let _ ← optWord o Prom.result 0 fun v _ => todoPush t v
  else if tag == Tag.promise then
    let _ ← todoPush t (← ObjMem.loadW o Prom.result)
  else if tag == Tag.external then
    let _ ← externalEach o f
  else
    let _ ← todoChildren t o h
  markMtLoop t f

def markMt [Inhabited (m UInt8)] (o t cap f : USize) : m UInt8 := do
  if o &&& 1 == 1 then return 0
  if !unshared (← ObjMem.load32 .mt o 0) then return 0
  let _ ← todoInit t cap
  let _ ← todoPush t o
  let _ ← markMtLoop t f
  todoDone t

@[inline] def elemSize (o : USize) : m USize := do return ((← ObjMem.load8 o Hdr.other) &&& 0x7F).toUSize

def byteSize (o field : USize) : m USize := do
  let tag ← ObjMem.load8 o Hdr.tag
  if tag == Tag.array then return Buf.data + w * (← ObjMem.loadW o field)
  else if tag == Tag.sarray then return Buf.data + (← elemSize o) * (← ObjMem.loadW o field)
  else if tag == Tag.string then return Str.chars + (← ObjMem.loadW o field)
  else if tag == Tag.closure then return Clo.objs + w * (← ObjMem.load16 o Clo.fixed).toUSize
  else return (← ObjMem.load16 o Hdr.csSz).toUSize

def registerExternalClass (fin each : USize) : m USize := do
  let c ← orPanic (← ObjMem.alloc (2 * w))
  let _ ← ObjMem.storeW c 0 fin
  let _ ← ObjMem.storeW c w each
  return c

def decRefColdIO (o : USize) : BaseIO UInt8 := decRefCold o
def incRefHugeNIO (o n : USize) : BaseIO UInt8 := incRefHugeN o n
def markPersistentIO (o t cap f : USize) : BaseIO UInt8 := markPersistent o t cap f
def markMtIO (o t cap f : USize) : BaseIO UInt8 := markMt o t cap f
def forgetIO (o : USize) : BaseIO UInt8 := RelMem.lsanIgnore o
def objectByteSizeIO (o : USize) : BaseIO USize := byteSize o Buf.cap
def objectDataByteSizeIO (o : USize) : BaseIO USize := byteSize o Buf.size
def registerExternalClassIO (fin each : USize) : BaseIO USize := registerExternalClass fin each

end HplRt.Release