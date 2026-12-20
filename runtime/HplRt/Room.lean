module

public import HplRt.Copy
public import HplRt.Hint

@[expose] public section

namespace HplRt.Room
open HplRt.Layout
open HplRt.Mem (ioLoad8 ioStore8 ioLoad32 ioLoadW ioStoreW ioCopy ioObjFree ioDecRef ioStrCheck)
open HplRt.Copy

@[extern "hpl_mem_usable"] opaque usable (o : USize) : BaseIO USize
@[extern "hpl_mem_inplace"] opaque inplace (str : Bool) : BaseIO UInt8
@[extern "hpl_mem_alloc_string"] opaque allocString (sz cap len : USize) : BaseIO USize
@[extern "hpl_mem_alloc_sarray"] opaque allocSArray (es sz cap : USize) : BaseIO USize
@[extern "hpl_mem_copy_string"] opaque rtCopyString (s cap : USize) : BaseIO USize
@[extern "hpl_mem_copy_string_nonlinear"] opaque rtCopyStringNl (s cap : USize) : BaseIO USize
@[extern "hpl_mem_copy_sarray"] opaque rtCopySArray (a cap : USize) : BaseIO USize
@[extern "hpl_mem_copy_sarray_nonlinear"] opaque rtCopySArrayNl (a cap : USize) : BaseIO USize

@[inline] def hdr (str : Bool) : USize := if str then Str.chars else Buf.data

@[inline] def alloc (str : Bool) (es sz cap len : USize) : BaseIO USize :=
  if str then allocString sz cap len else allocSArray es sz cap

@[inline] def unshare (str : Bool) (es s n extra : USize) (exact : Bool) : BaseIO USize := do
  let sz ← ioLoadW s Buf.size
  if str then
    let cap := 2 * (sz + extra)
    if unlikely ((← ioLoad8 s Hdr.other) &&& Hdr.linMark != 0) then return ← rtCopyStringNl s cap
    let r ← alloc true 1 sz cap (← ioLoadW s Str.len)
    if sz > 1 then
      let _ ← ioCopy (r + Str.chars) (s + Str.chars) (sz - 1)
    let _ ← ioStore8 r (Str.chars + sz - 1) 0
    let _ ← ioDecRef s
    return r
  else
    let c ← ioLoadW s Buf.cap
    let cap := if sz + n ≤ c then c else if exact then sz + n else 2 * (sz + n)
    if unlikely ((← ioLoad8 s Hdr.other) &&& Hdr.linMark != 0) then return ← rtCopySArrayNl s cap
    let r ← alloc false es sz cap 0
    let _ ← ioCopy (r + Buf.data) (s + Buf.data) (es * sz)
    let _ ← ioDecRef s
    return r

@[inline] def grow (str : Bool) (es s n extra : USize) (exact : Bool) : BaseIO USize := do
  let sz ← ioLoadW s Buf.size
  let c ← ioLoadW s Buf.cap
  let b := ((← usable s) - hdr str) / es
  if sz + n ≤ b then
    let _ ← ioStoreW s Buf.cap b
    let _ ← inplace str
    return s
  let cap := if str then c + sz + extra else if exact then sz + n else 2 * (sz + n)
  if unlikely ((← ioLoad8 s Hdr.other) &&& Hdr.linMark != 0) then
    return ← (if str then rtCopyString s cap else rtCopySArray s cap)
  let len ← if str then ioLoadW s Str.len else pure 0
  let r ← alloc str es sz cap len
  let _ ← ioCopy (r + hdr str) (s + hdr str) (es * sz)
  let _ ← ioObjFree s
  return r

def strGrow (s n extra : USize) : BaseIO USize := grow true 1 s n extra false
def baGrow (a n : USize) (exact : Bool) : BaseIO USize := grow false 1 a n 0 exact
def faGrow (a n : USize) (exact : Bool) : BaseIO USize := grow false 8 a n 0 exact

@[inline] def reserve (str : Bool) (es s n extra : USize) (exact : Bool) : BaseIO USize := do
  if unlikely ((← ioLoad32 .st s 0) != 1) then return ← unshare str es s n extra exact
  if unlikely ((← ioLoadW s Buf.size) + n > (← ioLoadW s Buf.cap)) then
    return ← (if str then strGrow s n extra else if es == 1 then baGrow s n exact else faGrow s n exact)
  return s

def strReserveIO (s n extra : USize) : BaseIO USize := reserve true 1 s n extra false
def baReserveIO (a n : USize) (exact : Bool) : BaseIO USize := reserve false 1 a n 0 exact
def faReserveIO (a n : USize) (exact : Bool) : BaseIO USize := reserve false 8 a n 0 exact
def baGrowIO (a n : USize) (exact : Bool) : BaseIO USize := baGrow a n exact
def faGrowIO (a n : USize) (exact : Bool) : BaseIO USize := faGrow a n exact
def strPushCharIO (s : USize) (c : UInt32) : BaseIO USize := do
  let _ ← ioStrCheck s 4
  pushAt s (← ioLoadW s Buf.size) c
def strOfArrayIO (a : USize) : BaseIO USize := ofCharArray a
def utf8CountIO (p n : USize) : BaseIO USize := utf8Length p n

end HplRt.Room
