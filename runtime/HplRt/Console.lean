module

public import HplRt.Ref
public import HplRt.Once
public import HplRt.ErrKind

@[expose] public section

set_option compiler.extract_closed false

namespace HplRt.Console
open HplRt.Layout
open HplRt.Mem (ioLoadW ioLoad32 ioStoreW ioStore8 ioLoad8 ioCopy ioInc)
open HplRt.Obj (ioAlloc ioFree)
open HplRt.Apply (dec)
open HplRt.Once (store32)
open HplRt.Ref (apply1)

@[extern "hpl_mem_con"] opaque con : BaseIO USize
@[extern "hpl_mem_plat_write"] opaque platWrite (fd : UInt32) (p n : USize) : BaseIO UInt8
@[extern "hpl_mem_plat_buffer_size"] opaque bufferSize (fd : UInt32) : BaseIO USize
@[extern "hpl_mem_plat_is_terminal"] opaque isTerminal (fd : UInt32) : BaseIO Bool
@[extern "hpl_mem_abort_on_panic"] opaque abortOnPanic : BaseIO Bool
@[extern "hpl_mem_plat_abort"] opaque platAbort : BaseIO UInt8
@[extern "hpl_mem_sleep_ns"] opaque sleepNs (ns : UInt64) : BaseIO UInt8
@[extern "hpl_mem_str_data"] opaque strData (s : @& String) : BaseIO USize
@[extern "hpl_mem_ba_data"] opaque baData (b : @& ByteArray) : BaseIO USize
@[extern "hpl_mem_keep"] opaque keepStr (s : @& String) : BaseIO UInt8
@[extern "hpl_mem_keep"] opaque keepBa (b : @& ByteArray) : BaseIO UInt8
@[extern "hpl_mem_h_flush_all"] opaque flushFiles : BaseIO UInt8
@[extern "hpl_mem_cur_std"] opaque curStd : BaseIO USize

@[inline] def oN : USize := 0
@[inline] def oCap : USize := w
@[inline] def oMode : USize := 2 * w
@[inline] def oLock : USize := 3 * w
@[inline] def oQuiet : USize := 4 * w
@[inline] def oBuf : USize := 5 * w
@[inline] def outMax : USize := 8192
@[inline] def stdout : UInt32 := 1
@[inline] def stderr : UInt32 := 2
@[inline] def strBytes (s : USize) : BaseIO USize := do return (← ioLoadW s Buf.size) - 1

def flushL (c : USize) : BaseIO UInt8 := do
  let n ← ioLoadW c oN
  if n == 0 then return 0
  let _ ← ioStoreW c oN 0
  platWrite stdout (c + oBuf) n

def outFlush : BaseIO UInt8 := do
  let c ← con
  let _ ← Once.lock (c + oLock)
  let _ ← flushL c
  store32 (c + oLock) 0

def outFlushLine : BaseIO UInt8 := do
  let c ← con
  let _ ← Once.lock (c + oLock)
  let _ ← if (← ioLoadW c oMode) == 1 then flushL c else pure 0
  store32 (c + oLock) 0

def lastNl (p i : USize) : BaseIO USize := do
  if _h : i == 0 then return 0
  if (← ioLoad8 p (i - 1)) == 10 then return i
  lastNl p (i - 1)
termination_by i.toNat

def firstNl (p i n : USize) : BaseIO {r : USize // r = 0 ∨ (n - r).toNat < (n - i).toNat} := do
  if h : i == n then return ⟨0, .inl rfl⟩ else
  if (← ioLoad8 p i) == 10 then return ⟨i + 1, .inr (HplRt.usize_sub_succ_lt h)⟩
  let ⟨r, hr⟩ ← firstNl p (i + 1) n
  return ⟨r, hr.imp id fun hr => Nat.lt_trans hr (HplRt.usize_sub_succ_lt h)⟩
termination_by (n - i).toNat

def restL (c p n : USize) : BaseIO UInt8 := do
  let ⟨i, _hi⟩ ← firstNl p 0 n
  if _h : i == 0 then
    let _ ← ioCopy (c + oBuf) p n
    return (← ioStoreW c oN n)
  let _ ← platWrite stdout p i
  restL c (p + i) (n - i)
termination_by n.toNat
decreasing_by simpa using HplRt.or_ne_zero _hi _h

def setUp (c : USize) : BaseIO UInt8 := do
  let b ← bufferSize stdout
  let _ ← ioStoreW c oCap (if b == 0 || b > outMax then outMax else b)
  ioStoreW c oMode (if ← isTerminal stdout then 1 else 2)

def bytesL (c p n : USize) : BaseIO UInt8 := do
  if (← ioLoadW c oMode) == 0 then let _ ← setUp c
  let cap ← ioLoadW c oCap
  let used ← ioLoadW c oN
  let room := cap - used
  let nl ← if (← ioLoadW c oMode) == 1 && n ≤ room then lastNl p n else pure 0
  let k := if nl != 0 then nl else min n room
  let _ ← ioCopy (c + oBuf + used) p k
  let _ ← ioStoreW c oN (used + k)
  let p := p + k
  let n := n - k
  if n == 0 && nl == 0 then return 0
  let _ ← flushL c
  let direct := n - (if cap ≥ 128 then n % cap else 0)
  if direct != 0 then let _ ← platWrite stdout p direct
  if (← ioLoadW c oMode) == 1 then restL c (p + direct) (n - direct) else
  let _ ← ioCopy (c + oBuf) (p + direct) (n - direct)
  ioStoreW c oN (n - direct)

def bytes (fd : UInt32) (p n : USize) : BaseIO UInt8 := do
  if fd != stdout then return (← platWrite fd p n)
  let c ← con
  let _ ← Once.lock (c + oLock)
  let _ ← bytesL c p n
  store32 (c + oLock) 0

def errSet (p n : USize) : BaseIO Bool := do
  let e ← ioLoadW (← curStd) (2 * w)
  if e == 0 then return false
  let s ← Copy.mkStringFrom p n
  let f ← ioLoadW e (8 + 4 * w)
  let _ ← ioInc f
  let r ← apply1 (← apply1 f s) 1
  let _ ← dec r
  return true

def errLine2 (p1 n1 p2 n2 : USize) (direct : Bool := false) : BaseIO UInt8 := do
  let b ← ioAlloc (n1 + n2 + 1)
  if b == 0 then
    let _ ← platWrite stderr p1 n1
    let _ ← platWrite stderr p2 n2
    let nl ← strData "\n"
    return (← platWrite stderr nl 1)
  let _ ← ioCopy b p1 n1
  let _ ← ioCopy (b + n1) p2 n2
  let _ ← ioStore8 b (n1 + n2) 10
  if !direct then
    if ← errSet b (n1 + n2 + 1) then return (← ioFree b)
  let _ ← platWrite stderr b (n1 + n2 + 1)
  ioFree b

def errLine (s : USize) (direct : Bool := false) : BaseIO UInt8 := do errLine2 (s + Str.chars) (← strBytes s) 0 0 direct

def panicLine (s : USize) : BaseIO UInt8 := do
  if (← ioLoad8 (← con) oQuiet) == 0 then let _ ← errLine s (← abortOnPanic)
  if ← abortOnPanic then let _ ← platAbort
  return 0

def panicStr (s : @& String) : BaseIO UInt8 := do
  if (← ioLoad8 (← con) oQuiet) == 0 then
    let _ ← errLine2 (← strData s) s.utf8ByteSize.toUSize 0 0 (← abortOnPanic)
    let _ ← keepStr s
  if ← abortOnPanic then let _ ← platAbort
  return 0

def ttyOf (fd : UInt32) : BaseIO Bool := isTerminal fd

def fdStream (fd : UInt32) : IO.FS.Stream where
  flush := do let _ ← if fd == stdout then outFlush else pure 0
  read := fun _ => throw (.invalidArgument none HplRt.Errno.badf "Bad file descriptor")
  write := fun b => do
    let _ ← bytes fd (← baData b) b.size.toUSize
    let _ ← keepBa b
  getLine := throw (.invalidArgument none HplRt.Errno.badf "Bad file descriptor")
  putStr := fun s => do
    let _ ← bytes fd (← strData s) s.utf8ByteSize.toUSize
    let _ ← keepStr s
  isTty := ttyOf fd

@[extern "hpl_mem_as_str"] opaque asStream (a : USize) : BaseIO IO.FS.Stream
@[extern "hpl_mem_obj_addr"] opaque stdAddr (s : IO.FS.Stream) : BaseIO USize

@[inline] def getStd (i : USize) (dflt : BaseIO IO.FS.Stream) : BaseIO IO.FS.Stream := do
  let s ← ioLoadW (← curStd) (i * w)
  if s == 0 then dflt else
  let _ ← ioInc s
  asStream s

@[inline] def setStd (i : USize) (dflt : BaseIO IO.FS.Stream) (s : IO.FS.Stream) : BaseIO IO.FS.Stream := do
  let a ← curStd
  let o ← ioLoadW a (i * w)
  let _ ← ioStoreW a (i * w) (← stdAddr s)
  if o == 0 then dflt else asStream o

def getStdout : BaseIO IO.FS.Stream := getStd 1 (pure (fdStream stdout))

def getStderr : BaseIO IO.FS.Stream := getStd 2 (pure (fdStream stderr))

def setStdout (s : IO.FS.Stream) : BaseIO IO.FS.Stream := setStd 1 (pure (fdStream stdout)) s

def setStderr (s : IO.FS.Stream) : BaseIO IO.FS.Stream := setStd 2 (pure (fdStream stderr)) s

def getStdoutIO : BaseIO USize := do stdAddr (← getStdout)

def getStderrIO : BaseIO USize := do stdAddr (← getStderr)

def setStdoutIO (s : USize) : BaseIO USize := do stdAddr (← setStdout (← asStream s))

def setStderrIO (s : USize) : BaseIO USize := do stdAddr (← setStderr (← asStream s))

def panicFnIO (d msg : USize) : BaseIO USize := do
  let _ ← panicLine msg
  let _ ← dec msg
  return d

def panicFnBorrowedIO (d msg : USize) : BaseIO USize := do
  let _ ← ioInc d
  panicFnIO d msg

def setPanicMessagesIO (flag : UInt8) : BaseIO UInt8 := do
  ioStore8 (← con) oQuiet (if flag == 0 then 1 else 0)

def arrayGetPanicIO (d : USize) : BaseIO USize := do
  let _ ← panicStr "Error: index out of bounds"
  return d

def arraySetPanicIO (a v : USize) : BaseIO USize := do
  let _ ← dec v
  let _ ← panicStr "Error: index out of bounds"
  return a

def dbgTraceIO (s fn : USize) : BaseIO USize := do
  let _ ← errLine s
  let _ ← dec s
  apply1 fn 1

def dbgTraceIfSharedIO (s a : USize) : BaseIO USize := do
  if a &&& 1 == 0 && (← ioLoad32 .mt a 0) != 1 then
    let pre := "shared RC "
    let _ ← errLine2 (← strData pre) pre.utf8ByteSize.toUSize (s + Str.chars) (← strBytes s)
  return a

partial def block : BaseIO USize := do
  let _ ← sleepNs ((1 : UInt64) <<< 62)
  block

def optionGetOrBlockIO (o : USize) : BaseIO USize := do
  if o &&& 1 == 0 then
    let v ← ioLoadW o 8
    let _ ← ioInc v
    let _ ← dec o
    return v
  let m := "PANIC: Promise.result!: promise has been dropped without ever being resolved"
  let _ ← errLine2 (← strData m) m.utf8ByteSize.toUSize 0 0 true
  if ← abortOnPanic then let _ ← platAbort
  block

def dbgSleepIO (ms : UInt32) (fn : USize) : BaseIO USize := do
  let _ ← sleepNs (ms.toUInt64 * 1000000)
  apply1 fn 1

def exitFlushIO : BaseIO UInt8 := do
  let _ ← outFlush
  flushFiles

end HplRt.Console
