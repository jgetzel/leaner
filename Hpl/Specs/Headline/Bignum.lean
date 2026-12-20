module

public import HplRt.NatMachine
public import HplRt.Int
public import Hpl.Specs.Defs.Bignum

@[expose] public section
namespace Hpl.Spec.Bignum
open HplRt.Nat (Small)
open HplRt.Int (SmallI)

def NatSuccSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Nat) (ha : Small a), HplRt.Nat.succ a = a + 1

def NatAddSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.add a b = a + b

def NatSubSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.sub a b = a - b

def NatMulSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.mul a b = a * b

def NatOverflowMulSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : USize), HplRt.Nat.overflowMul a b = a.toNat * b.toNat

def NatBeqSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.beq a b = decide (a = b)

def NatBleSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.ble a b = decide (a ≤ b)

def NatBltSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.blt a b = decide (a < b)

def NatOfUSizeSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (n : USize), HplRt.Nat.ofUSize n = n.toNat

def NatOfUInt64Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (n : UInt64), HplRt.Nat.ofUInt64 n = n.toNat

def NatToUSizeSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Nat), HplRt.Nat.toUSize a = a.toUSize

def NatToUInt64Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Nat), HplRt.Nat.toUInt64 a = a.toUInt64

def NatToUInt32Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Nat), HplRt.Nat.toUInt32 a = a.toUInt32

def NatToUInt16Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Nat), HplRt.Nat.toUInt16 a = a.toUInt16

def NatToUInt8Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Nat), HplRt.Nat.toUInt8 a = a.toUInt8

def NatDivSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.div a b = a / b

def NatDivExactSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.divExact a b = a / b

def NatModSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.mod a b = a % b

def NatLandSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.land a b = a &&& b

def NatLorSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.lor a b = a ||| b

def NatXorSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Nat) (ha : Small a) (hb : Small b), HplRt.Nat.xor a b = a ^^^ b

def NatShiftLeftSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a s : Nat) (ha : Small a) (hs : a = 0 ∨ s < 2 ^ 32), HplRt.Nat.shiftLeft a s = a <<< s

def NatShiftRightSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a s : Nat) (ha : Small a) (hs : Small s), HplRt.Nat.shiftRight a s = a >>> s

def NatPowSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a e : Nat) (he : e < 2 ^ 32 ∨ a ≤ 1) (hs : Small e), HplRt.Nat.pow a e = a ^ e

def NatGcdSpec : Prop :=
  ∀ (a b : Nat), HplRt.Nat.gcd a b = Nat.gcd a b

def NatPowModSpec : Prop :=
  ∀ (b e m : Nat), HplRt.Nat.powMod b e m = Nat.powMod b e m

def NatLog2Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Nat) (ha : Small a), HplRt.Nat.log2 a = a.log2

def NatOfDecimalSpec : Prop :=
  ∀ (n : Nat), HplRt.Nat.ofDecimal (toString n) = n

def IntNegSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Int) (ha : SmallI a), HplRt.Int.neg a = -a

def IntAddSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.add a b = a + b

def IntSubSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.sub a b = a - b

def IntMulSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.mul a b = a * b

def IntDivSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.div a b = a.tdiv b

def IntModSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.mod a b = a.tmod b

def IntDivExactSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b) (h : b ∣ a), HplRt.Int.divExact a b = a / b

def IntEdivSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.ediv a b = a / b

def IntEmodSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.emod a b = a % b

def IntBeqSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.beq a b = decide (a = b)

def IntBleSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.ble a b = decide (a ≤ b)

def IntBltSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a b : Int) (ha : SmallI a) (hb : SmallI b), HplRt.Int.blt a b = decide (a < b)

def IntNonnegSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Int), HplRt.Int.nonneg a = decide (0 ≤ a)

def IntOfDecimalSpec : Prop :=
  ∀ (i : Int), HplRt.Int.ofDecimal (toString i) = i

def IntOfInt32Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (n : UInt32), HplRt.Int.ofInt32 n = n.toBitVec.toInt

def IntOfUSizeSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (n : USize), HplRt.Int.ofUSize n = (n.toNat : Int)

def IntOfInt64Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (n : UInt64), HplRt.Int.ofInt64 n = n.toBitVec.toInt

def IntToNatSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Int) (ha : SmallI a), HplRt.Int.toNat a = a.toNat

def IntToInt64Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Int), (HplRt.Int.toInt64 a).toBitVec = BitVec.ofInt 64 a

def IntToInt32Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Int), (HplRt.Int.toInt32 a).toBitVec = BitVec.ofInt 32 a

def IntToInt16Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Int), (HplRt.Int.toInt16 a).toBitVec = BitVec.ofInt 16 a

def IntToInt8Spec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Int), (HplRt.Int.toInt8 a).toBitVec = BitVec.ofInt 8 a

def IntToISizeSpec : Prop :=
  ∀ [HplRt.Nat.Machine] (a : Int), (HplRt.Int.toISize a).toBitVec = BitVec.ofInt System.Platform.numBits a
end Hpl.Spec.Bignum
