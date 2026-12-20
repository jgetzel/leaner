module


@[expose] public section

namespace HplRt.ByteArray

@[extern "hpl_rt_ba_reserve"] opaque reserve (a : ByteArray) (n : USize) (exact : Bool) : ByteArray

@[extern "hpl_rt_ba_store"] opaque store (a : ByteArray) (b : UInt8) : ByteArray

@[extern "hpl_rt_ba_copy"] opaque copy (dest : ByteArray) (src : @& ByteArray) (so d l : USize) : ByteArray

@[extern "hpl_rt_nat_size"] opaque natSize (n : @& Nat) : USize

end HplRt.ByteArray

namespace HplRt.FloatArray

@[extern "hpl_rt_fa_reserve"] opaque reserve (a : FloatArray) (n : USize) (exact : Bool) : FloatArray

@[extern "hpl_rt_fa_store"] opaque store (a : FloatArray) (x : Float) : FloatArray

end HplRt.FloatArray

namespace HplRt.ScalarArray

class Machine : Prop where
  ba_reserve_eq : ∀ (a : ByteArray) (n : USize) (exact : Bool), HplRt.ByteArray.reserve a n exact = a
  ba_store_eq : ∀ (a : ByteArray) (b : UInt8), HplRt.ByteArray.store a b = a.push b
  ba_copy_eq : ∀ (dest src : ByteArray) (so d l : USize), HplRt.ByteArray.copy dest src so d l =
    ⟨dest.data.extract 0 d.toNat ++ src.data.extract so.toNat (so.toNat + l.toNat) ++ dest.data.extract (d.toNat + l.toNat) dest.size⟩
  natSize_eq : ∀ n : Nat, HplRt.ByteArray.natSize n = n.toUSize
  fa_reserve_eq : ∀ (a : FloatArray) (n : USize) (exact : Bool), HplRt.FloatArray.reserve a n exact = a
  fa_store_eq : ∀ (a : FloatArray) (x : Float), HplRt.FloatArray.store a x = a.push x

end HplRt.ScalarArray
