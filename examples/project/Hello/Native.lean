module
public import Leaner.Annot.CLayout

public section
namespace Hello

@[c_layout] structure Color where
  r : UInt8
  g : UInt8
  b : UInt8
  a : UInt8
  deriving Inhabited

def red : Color := ⟨230, 41, 55, 255⟩

@[extern "hello_ColorToInt", c_ffi ColorToInt] opaque colorToInt (c : Color) : Int32
@[extern "hello_Fade", c_ffi Fade] opaque fade (c : Color) (alpha : Float32) : Color

@[extern "hello_PQlibVersion", c_ffi PQlibVersion] opaque pqLibVersion : BaseIO Int32
@[extern "hello_PQconnectdb", c_ffi PQconnectdb] opaque pqConnectdb (conninfo : @& String) : IO Leaner.CPtr
@[extern "hello_PQstatus", c_ffi PQstatus] opaque pqStatus (conn : Leaner.CPtr) : IO UInt32
@[extern "hello_PQfinish", c_ffi PQfinish] opaque pqFinish (conn : Leaner.CPtr) : IO Unit

def connectStatus (conninfo : @& String) : IO UInt32 := do
  let c ← pqConnectdb conninfo
  let s ← pqStatus c
  pqFinish c
  return s

end Hello
