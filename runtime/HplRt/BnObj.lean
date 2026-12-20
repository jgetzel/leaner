module

public import HplRt.Obj
public import HplRt.Hint

@[expose] public section

namespace HplRt.BnObj
open HplRt.Layout
open HplRt.Mem

class BnMem (m : Type → Type) extends Obj.ObjMem m where
  leanAllocSmall : USize → m USize
  leanFreeSmall : USize → m UInt8
  incRef : USize → m UInt8
  decRef : USize → m UInt8
  panic : String → m USize

instance : BnMem BaseIO where
  toObjMem := inferInstance
  leanAllocSmall := ioSmallAlloc
  leanFreeSmall := ioSmallFree
  incRef := ioIncRef
  decRef := ioDecRef
  panic := ioPanic

@[inline] def maxLimbs : USize := 0x10000000
@[inline] def maxSmallNat : USize := wordMax >>> 1
@[inline] def maxSmallInt : USize := if w == 8 then 0x7FFFFFFF else 0x3FFFFFFF
@[inline] def box (v : USize) : USize := (v <<< 1) ||| 1

variable {m : Type → Type} [Monad m] [BnMem m]

@[inline] def isScalar (x : USize) : Bool := x &&& 1 == 1

@[inline] def size (o : USize) : m USize := do return (← Obj.ObjMem.load32 .st o Mpz.size).toUSize

@[inline] def setSize (o s : USize) : m UInt8 := Obj.ObjMem.store32 o Mpz.size s.toUInt32

@[inline] def header (o : USize) : m UInt8 := do
  let _ ← Obj.ObjMem.store32 o 0 1
  let _ ← Obj.ObjMem.store8 o 6 0
  Obj.ObjMem.store8 o 7 Tag.mpz

@[inline] def exclusive (o : USize) : m Bool := do return (← Obj.ObjMem.load32 .st o 0) == 1

@[inline] def alloc (k : USize) : m USize := do
  if unlikely (k > maxLimbs) then
    let _ ← Obj.ObjMem.outOfMemory (m := m)
  let o ← BnMem.leanAllocSmall (Mpz.limbs + 8 * k)
  let _ ← header o
  let _ ← Obj.ObjMem.store32 o Mpz.alloc 0
  let _ ← setSize o k
  let _ ← Obj.ObjMem.storeW o Mpz.d (o + Mpz.limbs)
  let _ ← Obj.ObjMem.zero o Mpz.limbs (8 * k)
  return o

@[noinline, specialize] def unshare (r : USize) : m USize := do
  let k ← size r
  let c ← alloc k
  let _ ← Obj.ObjMem.copy (c + Mpz.limbs) (r + Mpz.limbs) (8 * k)
  let _ ← BnMem.decRef r
  return c

@[inline] def own (r : USize) : m USize := do
  if ← exclusive r then return r else unshare r

@[inline] def top (r n : USize) : m UInt64 := Obj.ObjMem.load64 r (Mpz.limbs - 8 + 8 * n)

@[specialize] def trimLoop (r n : USize) : m USize := do
  if hn : n = 0 then return 0 else
  if (← top r n) != 0 then return n
  trimLoop r (n - 1)
termination_by n.toNat
decreasing_by
  have : n.toNat ≠ 0 := fun e => hn (USize.toNat_inj.mp e)
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le]; simp; omega)]; simp; omega

@[specialize] def trim (r n : USize) : m USize := do
  if n = 0 then return 0
  if (← top r n) != 0 then return n
  trimLoop r (n - 1)

@[inline] def gmpSize (r n : USize) : m USize := do
  let t ← top r n
  return if w == 8 then n else 2 * n - (if t >>> 32 == 0 then 1 else 0)

@[inline] def finish (r : USize) : m USize := do
  let r ← own r
  let n ← trim r (← size r)
  if n == 0 then
    let _ ← BnMem.leanFreeSmall r
    return box 0
  if n == 1 then
    let d ← Obj.ObjMem.load64 r Mpz.limbs
    if d ≤ maxSmallNat.toUInt64 then
      let _ ← BnMem.leanFreeSmall r
      return box d.toUSize
  let _ ← setSize r (← gmpSize r n)
  return r

@[inline] def finishInt (r : USize) (neg : Bool) : m USize := do
  let r ← own r
  let n ← trim r (← size r)
  if n == 0 then
    let _ ← BnMem.leanFreeSmall r
    return box 0
  if n == 1 then
    let d ← Obj.ObjMem.load64 r Mpz.limbs
    if neg && d ≤ maxSmallInt.toUInt64 + 1 then
      let _ ← BnMem.leanFreeSmall r
      return box ((0 - d.toUSize) &&& 0xFFFFFFFF)
    if !neg && d ≤ maxSmallInt.toUInt64 then
      let _ ← BnMem.leanFreeSmall r
      return box d.toUSize
  let g ← gmpSize r n
  let _ ← setSize r (if neg then 0 - g else g)
  return r

@[inline] def get (r i : USize) : m UInt64 := do
  if i < (← size r) then Obj.ObjMem.load64 r (Mpz.limbs + 8 * i) else return 0

@[inline] def setOwn (r i : USize) (v : UInt64) : m USize := do
  if unlikely !(i < (← size r)) then
    let _ ← BnMem.panic (m := m) "hpl: big number: a limb written past its capacity (HplRt.Nat.Raw.set)"
  let _ ← Obj.ObjMem.store64 r (Mpz.limbs + 8 * i) v
  return r

@[inline] def set (r i : USize) (v : UInt64) : m USize := do setOwn (← own r) i v

@[inline] def len (o : USize) : m USize := do
  let s ← Obj.ObjMem.load32 .st o Mpz.size
  return (if s >>> 31 == 1 then 0 - s else s).toUSize

@[inline] def limb (n i : USize) : m UInt64 := do
  if isScalar n then return if i == 0 then (n >>> 1).toUInt64 else 0
  let l ← len n
  if w == 8 then
    if i < l then Obj.ObjMem.load64 (← Obj.ObjMem.loadW n Mpz.d) (8 * i) else return 0
  else
    if !(i < (l + 1) / 2) then return 0
    let d ← Obj.ObjMem.loadW n Mpz.d
    let lo ← Obj.ObjMem.load32 .st d (8 * i)
    let hi ← if 2 * i + 1 < l then Obj.ObjMem.load32 .st d (8 * i + 4) else pure 0
    return lo.toUInt64 ||| (hi.toUInt64 <<< 32)

@[inline] def viewSize (n : USize) : m USize := do
  if isScalar n then return if n == box 0 then 0 else 1
  let l ← len n
  let s := if w == 8 then l else (l + 1) / 2
  if unlikely (s > maxLimbs) then
    let _ ← Obj.ObjMem.outOfMemory (m := m)
  return s

@[inline] def scalarNeg (x : USize) : Bool := if w == 8 then (x >>> 32) &&& 1 == 1 else x >>> 31 == 1

@[inline] def ofInt (x : USize) : m USize := do
  if isScalar x then
    let v := if w == 8 then (x >>> 1) &&& 0xFFFFFFFF else (x >>> 1) ||| (if scalarNeg x then 0x80000000 else 0)
    let mag := if !scalarNeg x then v else if w == 8 then 0x100000000 - v else 0 - v
    return box mag
  let _ ← BnMem.incRef x
  return x

@[inline] def isNeg (x : USize) : m Bool := do
  if isScalar x then return scalarNeg x
  return (← Obj.ObjMem.load32 .st x Mpz.size) >>> 31 == 1

def allocIO (k : USize) : BaseIO USize := alloc k
def finishIO (r : USize) : BaseIO USize := finish r
def finishIntIO (r : USize) (neg : Bool) : BaseIO USize := finishInt r neg
def getIO (r i : USize) : BaseIO UInt64 := get r i
def setIO (r i : USize) (v : UInt64) : BaseIO USize := set r i v
def setOwnIO (r i : USize) (v : UInt64) : BaseIO USize := setOwn r i v
def limbIO (n i : USize) : BaseIO UInt64 := limb n i
def sizeIO (n : USize) : BaseIO USize := viewSize n
def ofIntIO (x : USize) : BaseIO USize := ofInt x
def isNegIO (x : USize) : BaseIO Bool := isNeg x
def tooBigIO (msg : @& String) : BaseIO USize := BnMem.panic msg

end HplRt.BnObj
