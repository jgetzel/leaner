module

public import HplRt.Wf

@[expose] public section

namespace HplRt.Mem

class RawMem (m : Type → Type) where
  load : USize → m USize
  store : USize → USize → m UInt8
  aload : USize → m USize
  cas : USize → USize → USize → m Bool
  pages : USize → m USize
  purge : USize → USize → m UInt8
  tls : m USize
  tlsSet : USize → m UInt8
  root : m USize

export RawMem (load store aload cas pages purge tls tlsSet root)

@[inline] def pageAlign : USize := 65536

@[inline] def rootEmpty : USize := 64

inductive Threads where
  | st
  | mt

@[extern "hpl_mem_load8"] opaque ioLoad8 (o off : USize) : BaseIO UInt8
@[extern "hpl_mem_load16"] opaque ioLoad16 (o off : USize) : BaseIO UInt16
@[extern "hpl_mem_load32"] opaque ioLoad32 (t : Threads) (o off : USize) : BaseIO UInt32
@[extern "hpl_mem_loadw"] opaque ioLoadW (o off : USize) : BaseIO USize
@[extern "hpl_mem_load64"] opaque ioLoad64 (o off : USize) : BaseIO UInt64
@[extern "hpl_mem_store8"] opaque ioStore8 (o off : USize) (v : UInt8) : BaseIO UInt8
@[extern "hpl_mem_store16"] opaque ioStore16 (o off : USize) (v : UInt16) : BaseIO UInt8
@[extern "hpl_mem_store32"] opaque ioStore32 (o off : USize) (v : UInt32) : BaseIO UInt8
@[extern "hpl_mem_storew"] opaque ioStoreW (o off v : USize) : BaseIO UInt8
@[extern "hpl_mem_store64"] opaque ioStore64 (o off : USize) (v : UInt64) : BaseIO UInt8
@[extern "hpl_mem_aloadw"] opaque ioAloadW (o off : USize) : BaseIO USize
@[extern "hpl_mem_astorew"] opaque ioAstoreW (o off v : USize) : BaseIO UInt8
@[extern "hpl_mem_acasw"] opaque ioAcasW (o off e n : USize) : BaseIO Bool
@[extern "hpl_mem_xchgw"] opaque ioXchgW (o off v : USize) : BaseIO USize
@[extern "hpl_mem_copy"] opaque ioCopy (d s n : USize) : BaseIO UInt8
@[extern "hpl_mem_zero"] opaque ioZero (o off n : USize) : BaseIO UInt8
@[extern "hpl_mem_eq"] opaque ioEq (a b n : USize) : BaseIO Bool
@[extern "hpl_mem_cmp"] opaque ioCmp (a b n : USize) : BaseIO UInt8
@[extern "hpl_mem_oom"] opaque ioOutOfMemory : BaseIO USize
@[extern "hpl_mem_pages"] opaque ioPages (n : USize) : BaseIO USize
@[extern "hpl_mem_purge"] opaque ioPurge (a n : USize) : BaseIO UInt8
@[extern "hpl_mem_tls"] opaque ioTls : BaseIO USize
@[extern "hpl_mem_tls_set"] opaque ioTlsSet (h : USize) : BaseIO UInt8
@[extern "hpl_mem_root"] opaque ioRoot : BaseIO USize
@[extern "hpl_mem_obj_alloc"] opaque ioObjAlloc (n : USize) : BaseIO USize
@[extern "hpl_mem_obj_free"] opaque ioObjFree (o : USize) : BaseIO UInt8
@[extern "hpl_mem_small_alloc"] opaque ioSmallAlloc (n : USize) : BaseIO USize
@[extern "hpl_mem_small_free"] opaque ioSmallFree (o : USize) : BaseIO UInt8
@[extern "hpl_mem_inc"] opaque ioInc (o : USize) : BaseIO UInt8
@[extern "hpl_mem_inc_ref"] opaque ioIncRef (o : USize) : BaseIO UInt8
@[extern "hpl_mem_dec_ref"] opaque ioDecRef (o : USize) : BaseIO UInt8
@[extern "hpl_mem_overflow"] opaque ioOverflow : BaseIO USize
@[extern "hpl_mem_panic"] opaque ioPanic (msg : @& String) : BaseIO USize
@[extern "hpl_mem_str_check"] opaque ioStrCheck (s n : USize) : BaseIO UInt8

instance : RawMem BaseIO where
  load a := ioLoadW a 0
  store a v := ioStoreW a 0 v
  aload a := ioAloadW a 0
  cas a e n := ioAcasW a 0 e n
  pages := ioPages
  purge := ioPurge
  tls := ioTls
  tlsSet := ioTlsSet
  root := ioRoot

abbrev Region := USize × USize

structure Mem where
  bytes : USize → UInt8
  got : List Region
  asked : Nat
  src : Nat → List Region → USize → USize
  junk : Nat → USize → UInt8
  tls : USize
  root : USize

def Mem.word (m : Mem) (a : USize) : USize :=
  USize.ofNat ((m.bytes a).toNat + (m.bytes (a + 1)).toNat * 2 ^ 8 + (m.bytes (a + 2)).toNat * 2 ^ 16 + (m.bytes (a + 3)).toNat * 2 ^ 24
    + (m.bytes (a + 4)).toNat * 2 ^ 32 + (m.bytes (a + 5)).toNat * 2 ^ 40 + (m.bytes (a + 6)).toNat * 2 ^ 48 + (m.bytes (a + 7)).toNat * 2 ^ 56)

def byteOf (v : USize) (i : USize) : UInt8 := UInt8.ofNat (v.toNat / 2 ^ (8 * i.toNat))

def Mem.setWord (m : Mem) (a v : USize) : Mem :=
  { m with bytes := fun b => if b - a < 8 then byteOf v (b - a) else m.bytes b }

def M (α : Type) : Type := Mem → α × Mem

instance : Monad M where
  pure a := fun m => (a, m)
  bind x f := fun m => let r := x m; f r.1 r.2

instance : RawMem M where
  load a := fun m => (m.word a, m)
  store a v := fun m => (0, m.setWord a v)
  aload a := fun m => (m.word a, m)
  cas a e n := fun m => if m.word a = e then (true, m.setWord a n) else (false, m)
  pages n := fun m =>
    let a := m.src m.asked m.got n
    if a = 0 then (0, { m with asked := m.asked + 1 }) else (a, { m with asked := m.asked + 1, got := (a, n) :: m.got })
  purge a n := fun m => (0, { m with asked := m.asked + 1, bytes := fun b => if b - a < n then m.junk m.asked b else m.bytes b })
  tls := fun m => (m.tls, m)
  tlsSet h := fun m => (0, { m with tls := h })
  root := fun m => (m.root, m)

end HplRt.Mem
