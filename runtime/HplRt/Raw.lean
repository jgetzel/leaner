module


@[expose] public section

namespace HplRt.Raw

@[extern "hpl_raw_load"] opaque load (a : USize) : BaseIO USize

@[extern "hpl_raw_store"] opaque store (a v : USize) : BaseIO UInt8

@[extern "hpl_raw_cas"] opaque cas (a e n : USize) : BaseIO Bool

@[extern "hpl_raw_call"] opaque call (f x : USize) : BaseIO UInt8

@[extern "hpl_raw_code_of"] opaque codeOf (f : USize → BaseIO UInt8) : BaseIO USize

end HplRt.Raw
