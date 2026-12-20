namespace LeanerSimd

structure F64x2 where
  (x0 x1 : Float)
deriving Inhabited

namespace F64x2
@[noinline] def splat (v : Float) : F64x2 := ⟨v, v⟩
def zero : F64x2 := ⟨0.0, 0.0⟩
@[noinline] def add (a b : F64x2) : F64x2 := ⟨a.x0 + b.x0, a.x1 + b.x1⟩
@[noinline] def sub (a b : F64x2) : F64x2 := ⟨a.x0 - b.x0, a.x1 - b.x1⟩
@[noinline] def mul (a b : F64x2) : F64x2 := ⟨a.x0 * b.x0, a.x1 * b.x1⟩
@[noinline] def div (a b : F64x2) : F64x2 := ⟨a.x0 / b.x0, a.x1 / b.x1⟩
@[noinline] def hsum (a : F64x2) : Float := (a.x0 + a.x1)
@[noinline] def load (a : @& FloatArray) (i : USize) : F64x2 :=
  let n := i.toNat
  if n + 2 ≤ a.size then ⟨a.get! (n + 0), a.get! (n + 1)⟩ else zero
@[noinline] def store (a : FloatArray) (i : USize) (v : F64x2) : FloatArray :=
  let n := i.toNat
  if n + 2 ≤ a.size then a |>.set! (n + 0) v.x0 |>.set! (n + 1) v.x1 else a
end F64x2

structure F64x4 where
  (x0 x1 x2 x3 : Float)
deriving Inhabited

namespace F64x4
@[noinline] def splat (v : Float) : F64x4 := ⟨v, v, v, v⟩
def zero : F64x4 := ⟨0.0, 0.0, 0.0, 0.0⟩
@[noinline] def add (a b : F64x4) : F64x4 := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩
@[noinline] def sub (a b : F64x4) : F64x4 := ⟨a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩
@[noinline] def mul (a b : F64x4) : F64x4 := ⟨a.x0 * b.x0, a.x1 * b.x1, a.x2 * b.x2, a.x3 * b.x3⟩
@[noinline] def div (a b : F64x4) : F64x4 := ⟨a.x0 / b.x0, a.x1 / b.x1, a.x2 / b.x2, a.x3 / b.x3⟩
@[noinline] def hsum (a : F64x4) : Float := ((a.x0 + a.x1) + (a.x2 + a.x3))
@[noinline] def load (a : @& FloatArray) (i : USize) : F64x4 :=
  let n := i.toNat
  if n + 4 ≤ a.size then ⟨a.get! (n + 0), a.get! (n + 1), a.get! (n + 2), a.get! (n + 3)⟩ else zero
@[noinline] def store (a : FloatArray) (i : USize) (v : F64x4) : FloatArray :=
  let n := i.toNat
  if n + 4 ≤ a.size then a |>.set! (n + 0) v.x0 |>.set! (n + 1) v.x1 |>.set! (n + 2) v.x2 |>.set! (n + 3) v.x3 else a
end F64x4

structure U32x4 where
  (x0 x1 x2 x3 : UInt32)
deriving Inhabited

namespace U32x4
@[noinline] def splat (v : UInt32) : U32x4 := ⟨v, v, v, v⟩
def zero : U32x4 := ⟨0, 0, 0, 0⟩
@[noinline] def add (a b : U32x4) : U32x4 := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩
@[noinline] def sub (a b : U32x4) : U32x4 := ⟨a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩
@[noinline] def mul (a b : U32x4) : U32x4 := ⟨a.x0 * b.x0, a.x1 * b.x1, a.x2 * b.x2, a.x3 * b.x3⟩
@[noinline] def and (a b : U32x4) : U32x4 := ⟨a.x0 &&& b.x0, a.x1 &&& b.x1, a.x2 &&& b.x2, a.x3 &&& b.x3⟩
@[noinline] def or (a b : U32x4) : U32x4 := ⟨a.x0 ||| b.x0, a.x1 ||| b.x1, a.x2 ||| b.x2, a.x3 ||| b.x3⟩
@[noinline] def xor (a b : U32x4) : U32x4 := ⟨a.x0 ^^^ b.x0, a.x1 ^^^ b.x1, a.x2 ^^^ b.x2, a.x3 ^^^ b.x3⟩
@[noinline] def shl (a : U32x4) (s : UInt32) : U32x4 := ⟨a.x0 <<< s, a.x1 <<< s, a.x2 <<< s, a.x3 <<< s⟩
@[noinline] def shr (a : U32x4) (s : UInt32) : U32x4 := ⟨a.x0 >>> s, a.x1 >>> s, a.x2 >>> s, a.x3 >>> s⟩
@[noinline] def hsum (a : U32x4) : UInt32 := ((a.x0 + a.x1) + (a.x2 + a.x3))
def byteAt (a : ByteArray) (p : Nat) : UInt32 := a.get! p |>.toUInt32
def lane (a : ByteArray) (p : Nat) : UInt32 := byteAt a p ||| (byteAt a (p+1) <<< 8) ||| (byteAt a (p+2) <<< 16) ||| (byteAt a (p+3) <<< 24)
@[noinline] def load (a : @& ByteArray) (i : USize) : U32x4 :=
  let n := i.toNat
  if n + 16 ≤ a.size then ⟨lane a (n + 0), lane a (n + 4), lane a (n + 8), lane a (n + 12)⟩ else zero
@[noinline] def store (a : ByteArray) (i : USize) (v : U32x4) : ByteArray :=
  let n := i.toNat
  if n + 16 ≤ a.size then
    a
      |>.set! (n + 0) (v.x0 >>> 0).toUInt8
      |>.set! (n + 1) (v.x0 >>> 8).toUInt8
      |>.set! (n + 2) (v.x0 >>> 16).toUInt8
      |>.set! (n + 3) (v.x0 >>> 24).toUInt8
      |>.set! (n + 4) (v.x1 >>> 0).toUInt8
      |>.set! (n + 5) (v.x1 >>> 8).toUInt8
      |>.set! (n + 6) (v.x1 >>> 16).toUInt8
      |>.set! (n + 7) (v.x1 >>> 24).toUInt8
      |>.set! (n + 8) (v.x2 >>> 0).toUInt8
      |>.set! (n + 9) (v.x2 >>> 8).toUInt8
      |>.set! (n + 10) (v.x2 >>> 16).toUInt8
      |>.set! (n + 11) (v.x2 >>> 24).toUInt8
      |>.set! (n + 12) (v.x3 >>> 0).toUInt8
      |>.set! (n + 13) (v.x3 >>> 8).toUInt8
      |>.set! (n + 14) (v.x3 >>> 16).toUInt8
      |>.set! (n + 15) (v.x3 >>> 24).toUInt8
  else a
end U32x4

structure U32x8 where
  (x0 x1 x2 x3 x4 x5 x6 x7 : UInt32)
deriving Inhabited

namespace U32x8
@[noinline] def splat (v : UInt32) : U32x8 := ⟨v, v, v, v, v, v, v, v⟩
def zero : U32x8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
@[noinline] def add (a b : U32x8) : U32x8 := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4, a.x5 + b.x5, a.x6 + b.x6, a.x7 + b.x7⟩
@[noinline] def sub (a b : U32x8) : U32x8 := ⟨a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4, a.x5 - b.x5, a.x6 - b.x6, a.x7 - b.x7⟩
@[noinline] def mul (a b : U32x8) : U32x8 := ⟨a.x0 * b.x0, a.x1 * b.x1, a.x2 * b.x2, a.x3 * b.x3, a.x4 * b.x4, a.x5 * b.x5, a.x6 * b.x6, a.x7 * b.x7⟩
@[noinline] def and (a b : U32x8) : U32x8 := ⟨a.x0 &&& b.x0, a.x1 &&& b.x1, a.x2 &&& b.x2, a.x3 &&& b.x3, a.x4 &&& b.x4, a.x5 &&& b.x5, a.x6 &&& b.x6, a.x7 &&& b.x7⟩
@[noinline] def or (a b : U32x8) : U32x8 := ⟨a.x0 ||| b.x0, a.x1 ||| b.x1, a.x2 ||| b.x2, a.x3 ||| b.x3, a.x4 ||| b.x4, a.x5 ||| b.x5, a.x6 ||| b.x6, a.x7 ||| b.x7⟩
@[noinline] def xor (a b : U32x8) : U32x8 := ⟨a.x0 ^^^ b.x0, a.x1 ^^^ b.x1, a.x2 ^^^ b.x2, a.x3 ^^^ b.x3, a.x4 ^^^ b.x4, a.x5 ^^^ b.x5, a.x6 ^^^ b.x6, a.x7 ^^^ b.x7⟩
@[noinline] def shl (a : U32x8) (s : UInt32) : U32x8 := ⟨a.x0 <<< s, a.x1 <<< s, a.x2 <<< s, a.x3 <<< s, a.x4 <<< s, a.x5 <<< s, a.x6 <<< s, a.x7 <<< s⟩
@[noinline] def shr (a : U32x8) (s : UInt32) : U32x8 := ⟨a.x0 >>> s, a.x1 >>> s, a.x2 >>> s, a.x3 >>> s, a.x4 >>> s, a.x5 >>> s, a.x6 >>> s, a.x7 >>> s⟩
@[noinline] def hsum (a : U32x8) : UInt32 := (((a.x0 + a.x1) + (a.x2 + a.x3)) + ((a.x4 + a.x5) + (a.x6 + a.x7)))
def byteAt (a : ByteArray) (p : Nat) : UInt32 := a.get! p |>.toUInt32
def lane (a : ByteArray) (p : Nat) : UInt32 := byteAt a p ||| (byteAt a (p+1) <<< 8) ||| (byteAt a (p+2) <<< 16) ||| (byteAt a (p+3) <<< 24)
@[noinline] def load (a : @& ByteArray) (i : USize) : U32x8 :=
  let n := i.toNat
  if n + 32 ≤ a.size then ⟨lane a (n + 0), lane a (n + 4), lane a (n + 8), lane a (n + 12), lane a (n + 16), lane a (n + 20), lane a (n + 24), lane a (n + 28)⟩ else zero
@[noinline] def store (a : ByteArray) (i : USize) (v : U32x8) : ByteArray :=
  let n := i.toNat
  if n + 32 ≤ a.size then
    a
      |>.set! (n + 0) (v.x0 >>> 0).toUInt8
      |>.set! (n + 1) (v.x0 >>> 8).toUInt8
      |>.set! (n + 2) (v.x0 >>> 16).toUInt8
      |>.set! (n + 3) (v.x0 >>> 24).toUInt8
      |>.set! (n + 4) (v.x1 >>> 0).toUInt8
      |>.set! (n + 5) (v.x1 >>> 8).toUInt8
      |>.set! (n + 6) (v.x1 >>> 16).toUInt8
      |>.set! (n + 7) (v.x1 >>> 24).toUInt8
      |>.set! (n + 8) (v.x2 >>> 0).toUInt8
      |>.set! (n + 9) (v.x2 >>> 8).toUInt8
      |>.set! (n + 10) (v.x2 >>> 16).toUInt8
      |>.set! (n + 11) (v.x2 >>> 24).toUInt8
      |>.set! (n + 12) (v.x3 >>> 0).toUInt8
      |>.set! (n + 13) (v.x3 >>> 8).toUInt8
      |>.set! (n + 14) (v.x3 >>> 16).toUInt8
      |>.set! (n + 15) (v.x3 >>> 24).toUInt8
      |>.set! (n + 16) (v.x4 >>> 0).toUInt8
      |>.set! (n + 17) (v.x4 >>> 8).toUInt8
      |>.set! (n + 18) (v.x4 >>> 16).toUInt8
      |>.set! (n + 19) (v.x4 >>> 24).toUInt8
      |>.set! (n + 20) (v.x5 >>> 0).toUInt8
      |>.set! (n + 21) (v.x5 >>> 8).toUInt8
      |>.set! (n + 22) (v.x5 >>> 16).toUInt8
      |>.set! (n + 23) (v.x5 >>> 24).toUInt8
      |>.set! (n + 24) (v.x6 >>> 0).toUInt8
      |>.set! (n + 25) (v.x6 >>> 8).toUInt8
      |>.set! (n + 26) (v.x6 >>> 16).toUInt8
      |>.set! (n + 27) (v.x6 >>> 24).toUInt8
      |>.set! (n + 28) (v.x7 >>> 0).toUInt8
      |>.set! (n + 29) (v.x7 >>> 8).toUInt8
      |>.set! (n + 30) (v.x7 >>> 16).toUInt8
      |>.set! (n + 31) (v.x7 >>> 24).toUInt8
  else a
end U32x8

end LeanerSimd

@[inline] def FloatArray.sumFast (a : FloatArray) : Float := Id.run do
  let n := a.size / 4
  let mut acc := LeanerSimd.F64x4.zero
  for k in [0:n] do
    acc := acc.add (LeanerSimd.F64x4.load a (4 * k).toUSize)
  let mut s := acc.hsum
  for k in [4 * n:a.size] do
    s := s + a.get! k
  return s
