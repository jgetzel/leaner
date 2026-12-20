module

public import HplRt.Nat

@[expose] public section

namespace HplRt.Int
open HplRt.Nat

@[inline] def addSigned (va vb : @& View) (sa sb : Bool) : Int :=
  if sa == sb then
    let la := va.size
    let lb := vb.size
    finishInt (if la < lb then addCore vb va lb else addCore va vb la) sa
  else match cmp va vb with
    | .lt => finishInt (subCore vb va vb.size) sb
    | .gt => finishInt (subCore va vb va.size) sa
    | .eq => 0

def neg (a : @& Int) : Int := let va := View.ofInt a; finishInt (addCore va ⟨0⟩ va.size) (!isNeg a)
def add (a b : @& Int) : Int := addSigned (View.ofInt a) (View.ofInt b) (isNeg a) (isNeg b)
def sub (a b : @& Int) : Int := addSigned (View.ofInt a) (View.ofInt b) (isNeg a) (!isNeg b)
def mul (a b : @& Int) : Int := finishInt (mulCore (View.ofInt a) (View.ofInt b)) (isNeg a != isNeg b)

@[inline] def ofNatSigned (n : @& Nat) (neg : Bool) : Int := let v := View.ofNat n; finishInt (addCore v ⟨0⟩ v.size) neg

def div (a b : @& Int) : Int :=
  let va := View.ofInt a
  let vb := View.ofInt b
  let lb := vb.size
  if lb = 0 then 0 else finishInt (divModView va vb va.size lb).1 (isNeg a != isNeg b)

def mod (a b : @& Int) : Int :=
  let va := View.ofInt a
  let vb := View.ofInt b
  let lb := vb.size
  if lb = 0 then a else finishInt (divModView va vb va.size lb).2 (isNeg a)

@[inline] def divExact (a b : @& Int) : Int := div a b

def ediv (a b : @& Int) : Int :=
  let va := View.ofInt a
  let vb := View.ofInt b
  let lb := vb.size
  if lb = 0 then 0 else
  let (q, r) := divModView va vb va.size lb
  if !isNeg a then finishInt q (isNeg b)
  else
    let q := q.finish
    if r.finish = 0 then ofNatSigned q (!isNeg b) else ofNatSigned (q + 1) (!isNeg b)

def emod (a b : @& Int) : Int :=
  let va := View.ofInt a
  let vb := View.ofInt b
  let lb := vb.size
  if lb = 0 then a else
  let r := (divModView va vb va.size lb).2
  if !isNeg a then finishInt r false
  else
    let r := r.finish
    if r = 0 then 0 else finishInt (subCore vb (View.ofNat r) lb) false

def beq (a b : @& Int) : Bool := isNeg a == isNeg b && isEq (cmp (View.ofInt a) (View.ofInt b))
def blt (a b : @& Int) : Bool :=
  let sa := isNeg a
  let sb := isNeg b
  if sa != sb then sa
  else if sa then isLt (cmp (View.ofInt b) (View.ofInt a)) else isLt (cmp (View.ofInt a) (View.ofInt b))
def ble (a b : @& Int) : Bool := !blt b a
def nonneg (a : @& Int) : Bool := !isNeg a

def ofInt64 (n : UInt64) : Int :=
  let neg := n >>> 63 == 1
  finishInt ((Raw.alloc 1).set 0 (if neg then 0 - n else n)) neg
def ofUSize (n : USize) : Int := finishInt ((Raw.alloc 1).set 0 n.toUInt64) false
def ofInt32 (n : UInt32) : Int :=
  let neg := n >>> 31 == 1
  let v := n.toUInt64 ||| (if neg then 0xFFFFFFFF00000000 else 0)
  finishInt ((Raw.alloc 1).set 0 (if neg then 0 - v else v)) neg

def toNat (a : @& Int) : Nat := if isNeg a then 0 else let va := View.ofInt a; (addCore va ⟨0⟩ va.size).finish

@[inline] def low (a : @& Int) : UInt64 := let x := (View.ofInt a).limb 0; if isNeg a then 0 - x else x
def toInt64 (a : @& Int) : UInt64 := low a
def toInt32 (a : @& Int) : UInt32 := (low a).toUInt32
def toInt16 (a : @& Int) : UInt16 := (low a).toUInt16
def toInt8 (a : @& Int) : UInt8 := (low a).toUInt8
def toISize (a : @& Int) : USize := (low a).toUSize

def ofDecimal (s : @& String) : Int :=
  let n : Int := HplRt.Nat.ofDecimal s
  if String.Pos.Raw.get s 0 = '-' then -n else n

end HplRt.Int
