module


@[expose] public section

namespace HplRt.String

@[extern "hpl_rt_str_size"] opaque size (s : @& String) : USize

@[extern "hpl_rt_str_length"] opaque length (s : @& String) : USize

@[extern "hpl_rt_str_index"] opaque index (s : @& String) (p : @& Nat) : USize

@[extern "hpl_rt_str_bound"] opaque bound (s : @& String) (p : @& Nat) : USize

@[extern "hpl_rt_str_byte"] opaque byte (s : @& String) (i : USize) (h : i < size s) : UInt8

@[extern "hpl_rt_str_reserve"] opaque reserve (s : String) (n extra : USize) : String

@[extern "hpl_rt_str_alloc"] opaque alloc (n : USize) : String

@[extern "hpl_rt_str_push_byte"] opaque pushByte (s : String) (b : UInt8) : String

@[extern "hpl_rt_str_push_char"] opaque pushChar (s : String) (c : Char) : String

@[extern "hpl_rt_str_copy"] opaque copy (s : String) (t : @& String) (b e len : USize) : String

class Machine : Prop where
  size_eq : ∀ s : String, size s = s.utf8ByteSize.toUSize
  length_eq : ∀ s : String, length s = s.length.toUSize
  index_eq : ∀ (s : String) (p : Nat), index s p = if p < s.utf8ByteSize then p.toUSize else size s
  bound_eq : ∀ (s : String) (p : Nat), bound s p = if p ≤ s.utf8ByteSize then p.toUSize else size s + 1
  byte_eq : ∀ (s : String) (i : USize) (h : i < size s) (h' : i.toNat < s.utf8ByteSize),
    byte s i h = s.getUTF8Byte ⟨i.toNat⟩ (by simpa [String.Pos.Raw.lt_iff] using h')
  reserve_eq : ∀ (s : String) (n extra : USize), reserve s n extra = s
  alloc_eq : ∀ n : USize, alloc n = ""
  pushByte_eq : ∀ (s : String) (b : UInt8), pushByte s b = s.push (Char.ofNat b.toNat)
  pushChar_eq : ∀ (s : String) (c : Char), pushChar s c = s.push c
  copy_eq : ∀ (s t : String) (b e len : USize), copy s t b e len = s ++ String.Pos.Raw.extract t ⟨b.toNat⟩ ⟨e.toNat⟩

end HplRt.String
