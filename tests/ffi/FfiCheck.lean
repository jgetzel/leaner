import Leaner.Annot.CLayout

@[c_layout] structure Vec2 where
  x : Float32
  y : Float32
  deriving Inhabited

@[extern "l_ck_open", c_ffi ck_open] opaque ckOpen (title : @& String) (w h : Int32) (flags : UInt64) : IO Leaner.CPtr
@[extern "l_ck_close", c_ffi ck_close] opaque ckClose (w : Leaner.CPtr) : IO Unit
@[extern "l_ck_ready", c_ffi ck_ready] opaque ckReady (w : Leaner.CPtr) : IO Bool
@[extern "l_ck_scale", c_ffi ck_scale] opaque ckScale (v : Vec2) (k : Float32) : Vec2
@[extern "l_ck_set_mode", c_ffi ck_set_mode] opaque ckSetMode (w : Leaner.CPtr) (m : UInt32) : IO Int32
@[extern "l_ck_fill", c_ffi ck_fill] opaque ckFill (xs : @& Array Float32) : IO Unit
@[extern "l_ck_size", c_ffi ck_size] opaque ckSize (w : Leaner.CPtr) (a b : Leaner.COut Int32) : IO (Int32 × Int32)
@[extern "l_ck_watch", c_ffi ck_watch] opaque ckWatch (w : Leaner.CPtr) (f : Leaner.CPtr) (user : Leaner.CPtr) : IO Unit
@[extern "l_ck_handle", c_ffi ck_handle] opaque ckHandle : IO Leaner.CPtr
@[extern "l_ck_status", c_ffi ck_status] opaque ckStatusIgnored : IO Unit
@[extern "l_malloc", c_ffi malloc] opaque malloc (n : USize) : IO Leaner.CPtr
@[extern "l_free", c_ffi free] opaque free (p : Leaner.CPtr) : IO Unit

@[extern "l_ck_open2", c_ffi ck_open] opaque ckOpenCount (title : @& String) (w h : Int32) : IO Leaner.CPtr
@[extern "l_ck_ticks", c_ffi ck_ticks] opaque ckTicksWidth : IO Int32
@[extern "l_ck_flags", c_ffi ck_flags] opaque ckFlagsSign : IO Int32
@[extern "l_ck_ready2", c_ffi ck_ready] opaque ckReadyInt (w : Leaner.CPtr) : IO UInt8
@[extern "l_ck_status2", c_ffi ck_status] opaque ckStatusBool : IO Bool
@[extern "l_ck_config_init", c_ffi ck_config_init] opaque ckConfigInit (kind : UInt32) : IO Leaner.CPtr
@[extern "l_ck_ipos", c_ffi ck_ipos] opaque ckIpos (w : Leaner.CPtr) : IO Vec2
@[extern "l_ck_open3", c_ffi ck_open] opaque ckOpenUSize (title : @& String) (w h : Int32) (flags : UInt64) : IO USize
@[extern "l_ck_fill2", c_ffi ck_fill] opaque ckFillDouble (xs : @& Array Float) : IO Unit
@[extern "l_ck_scale2", c_ffi ck_scale] opaque ckScalePtr (v : Leaner.CPtr) (k : Float32) : Vec2
@[extern "l_ck_log", c_ffi ck_log] opaque ckLog (fmt : @& String) : IO Int32
@[extern "l_ck_gone", c_ffi ck_gone] opaque ckGone (x : UInt32) : IO Unit

def useMalloc : IO Unit := do
  let p ← malloc 16
  free p
