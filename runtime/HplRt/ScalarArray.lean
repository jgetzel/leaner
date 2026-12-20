module

public import HplRt.ScalarArrayMachine

@[expose] public section

namespace HplRt.ByteArray

@[inline] def push (a : ByteArray) (b : UInt8) : ByteArray := store (reserve a 1 false) b

@[inline] def copySlice (src : @& ByteArray) (srcOff : Nat) (dest : ByteArray) (destOff len : Nat) (exact : Bool) : ByteArray :=
  let ssz := src.usize
  let so := natSize srcOff
  if so > ssz then dest
  else
    let dsz := dest.usize
    let l := min (natSize len) (ssz - so)
    let d := min (natSize destOff) dsz
    let e := d + l
    copy (reserve dest (if e > dsz then e - dsz else 0) exact) src so d l

def mk (a : Array UInt8) : ByteArray := a.foldl ByteArray.push (ByteArray.emptyWithCapacity a.size)

def data (b : @& ByteArray) : Array UInt8 := Id.run do
  let mut r := Array.emptyWithCapacity b.size
  for h : i in [0:b.size] do
    r := r.push b[i]
  return r

def ByteArraySpec : Prop :=
  (∀ a : Array UInt8, mk a = ByteArray.mk a) ∧ (∀ b : ByteArray, data b = b.data)

end HplRt.ByteArray

namespace HplRt.FloatArray

@[inline] def push (a : FloatArray) (x : Float) : FloatArray := store (reserve a 1 false) x

def mk (a : Array Float) : FloatArray := a.foldl FloatArray.push (FloatArray.emptyWithCapacity a.size)

def data (b : @& FloatArray) : Array Float := Id.run do
  let mut r := Array.emptyWithCapacity b.size
  for h : i in [0:b.size] do
    r := r.push b[i]
  return r

def FloatArraySpec : Prop :=
  (∀ a : Array Float, mk a = FloatArray.mk a) ∧ (∀ b : FloatArray, data b = b.data)

end HplRt.FloatArray
