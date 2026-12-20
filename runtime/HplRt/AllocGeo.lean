module

public import HplRt.Mem

@[expose] public section

namespace HplRt.Alloc
open HplRt.Mem

@[inline] def hdr : USize := 64
@[inline] def oOwner : USize := 8
@[inline] def oSlot : USize := 16
@[inline] def oSize : USize := 24
@[inline] def oBytes : USize := 32

@[inline] def smallMax : USize := 1024
@[inline] def medMax : USize := 16384
@[inline] def hRemote : USize := 1280
@[inline] def hNext : USize := 1288
@[inline] def hMade : USize := 1296
@[inline] def hCur : USize := 1304
@[inline] def hLeft : USize := 1312
@[inline] def hEmpty : USize := 1320
@[inline] def chunkBytes : USize := 4194304
@[inline] def slotMax : USize := 1216
@[inline] def cutBytes : USize := 4096
@[inline] def heapWords : USize := 166
@[inline] def pFresh : USize := 32
@[inline] def pFree : USize := 0
@[inline] def pUsed : USize := 40
@[inline] def pNext : USize := 48
@[inline] def pPrev : USize := 56

@[inline] def rOrphans : USize := 0
@[inline] def rLock : USize := 8
@[inline] def rLarge : USize := 16

@[inline] def fuel : USize := 0 - 1

@[inline] def pageOf (p : USize) : USize := p - (p &&& (pageAlign - 1))

@[inline] def roundUp (n a : USize) : USize := (n + (a - 1)) - ((n + (a - 1)) &&& (a - 1))

@[inline] def medSize (n : USize) : USize :=
  if n ≤ 4096 then roundUp n 256 else roundUp n 1024

@[inline] def medSlot (b : USize) : USize :=
  if b ≤ 4096 then 1024 + (b - 1024) / 32 else 1120 + (b - 4096) / 128

@[inline] def largeMax : USize := (0 - 1) / 2

end HplRt.Alloc
