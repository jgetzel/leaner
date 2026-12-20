module

public import HplRt.Release

@[expose] public section

namespace HplRt.Once
open HplRt.Mem (ioLoadW)

@[extern "hpl_mem_a32_load"] opaque load32 (a : USize) : BaseIO UInt32
@[extern "hpl_mem_a32_store"] opaque store32 (a : USize) (v : UInt32) : BaseIO UInt8
@[extern "hpl_mem_a32_cas"] opaque cas32 (a : USize) (e n : UInt32) : BaseIO Bool
@[extern "hpl_mem_once_init"] opaque init (k loc f : USize) : BaseIO UInt8
@[extern "hpl_mem_o_mark_persistent"] opaque markPersistent (o : USize) : BaseIO UInt8

@[inline] def oState : USize := 0
@[inline] def oLock : USize := 4
@[inline] def kObj : USize := 0

partial def lock (a : USize) : BaseIO UInt8 := do
  if ← cas32 a 0 1 then return 0
  lock a

def coldIO (k loc tok f : USize) : BaseIO UInt8 := do
  let _ ← lock (tok + oLock)
  if (← load32 (tok + oState)) != 1 then
    let _ ← init k loc f
    if k == kObj then let _ ← markPersistent (← ioLoadW loc 0)
    let _ ← store32 (tok + oState) 1
  store32 (tok + oLock) 0

end HplRt.Once
