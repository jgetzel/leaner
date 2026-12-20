module


@[expose] public section

namespace HplRt.Nat

structure View where
  val : Nat
  deriving Inhabited

structure Raw where
  val : Nat
  deriving Inhabited

@[extern "hpl_rt_bn_iview"] opaque View.ofInt (x : @& Int) : View

def limbCount (n : Nat) : Nat := if n = 0 then 0 else n.log2 / 64 + 1

@[extern "hpl_rt_bn_limb"] opaque View.limb (v : @& View) (i : USize) : UInt64

@[extern "hpl_rt_bn_size"] opaque View.size (v : @& View) : USize

@[extern "hpl_rt_bn_alloc"] opaque Raw.alloc (k : USize) : Raw

@[extern "hpl_rt_bn_get"] opaque Raw.get (r : @& Raw) (i : USize) : UInt64

@[extern "hpl_rt_bn_set"] opaque Raw.set (r : Raw) (i : USize) (v : UInt64) : Raw

@[extern "hpl_rt_bn_finish"] opaque Raw.finish (r : Raw) : Nat

@[extern "hpl_rt_bn_too_big"] opaque tooBig (msg : @& String) : Nat

@[extern "hpl_rt_bn_isneg"] opaque _root_.HplRt.Int.isNeg (x : @& Int) : Bool

@[extern "hpl_rt_bn_finish_int"] opaque _root_.HplRt.Int.finishInt (r : Raw) (neg : Bool) : Int

structure Prims where
  ofInt : Int → View
  limb : View → USize → UInt64
  size : View → USize
  alloc : USize → Raw
  get : Raw → USize → UInt64
  set : Raw → USize → UInt64 → Raw
  finish : Raw → Nat
  tooBig : String → Nat
  isNeg : Int → Bool
  finishInt : Raw → Bool → Int

noncomputable def machine : Prims :=
  ⟨View.ofInt, View.limb, View.size, Raw.alloc, Raw.get, Raw.set, Raw.finish, tooBig, HplRt.Int.isNeg,
   HplRt.Int.finishInt⟩

def model : Prims where
  ofInt x := ⟨x.natAbs⟩
  limb v i := (v.val >>> (64 * i.toNat)).toUInt64
  size v := (limbCount v.val).toUSize
  alloc _ := ⟨0⟩
  get r i := (r.val >>> (64 * i.toNat)).toUInt64
  set r i v :=
    ⟨r.val % 2 ^ (64 * i.toNat) + v.toNat * 2 ^ (64 * i.toNat) + r.val / 2 ^ (64 * (i.toNat + 1)) * 2 ^ (64 * (i.toNat + 1))⟩
  finish r := r.val
  tooBig _ := 0
  isNeg x := decide (x < 0)
  finishInt r neg := if neg then -(r.val : Int) else r.val

class Machine : Prop where
  eq : machine = model

end HplRt.Nat
