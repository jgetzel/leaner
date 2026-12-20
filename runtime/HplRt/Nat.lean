module

public import HplRt.NatMachine
public import HplRt.Loop

@[expose] public section

namespace HplRt.Nat

@[inline] def View.ofNat (n : @& Nat) : View := ⟨n⟩

def mulHi (x y : UInt64) : UInt64 := (x.toNat * y.toNat / 2 ^ 64).toUInt64

def div128 (hi lo d : UInt64) : UInt64 := ((hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat).toUInt64

def cmpLoop (a b : @& View) (i : USize) : Ordering :=
  Id.run <| Loop.down i () (fun i _ =>
    let x := a.limb (i - 1)
    let y := b.limb (i - 1)
    pure (if x < y then .done .lt else if y < x then .done .gt else .next ())) fun _ => pure .eq

def cmp (a b : @& View) : Ordering :=
  let la := a.size
  let lb := b.size
  if la < lb then .lt else if lb < la then .gt else cmpLoop a b la

def isLt (o : Ordering) : Bool := match o with | .lt => true | _ => false
def isEq (o : Ordering) : Bool := match o with | .eq => true | _ => false

def addLoop (a b : @& View) (n : USize) (r : Raw) (i : USize) (c : UInt64) : Raw :=
  Id.run <| Loop.up i n (r, c) (fun i (r, c) =>
    let x := a.limb i
    let s1 := x + b.limb i
    let s := s1 + c
    pure (.next (r.set i s, (if s1 < x then 1 else 0) + (if s < s1 then 1 else 0)))) fun (r, c) => pure (r.set n c)

@[inline] def addCore (a b : @& View) (n : USize) : Raw := addLoop a b n (Raw.alloc (n + 1)) 0 0

def subLoop (a b : @& View) (n : USize) (r : Raw) (i : USize) (c : UInt64) : Raw :=
  Id.run <| Loop.up i n (r, c) (fun i (r, c) =>
    let x := a.limb i
    let y := b.limb i
    let d1 := x - y
    pure (.next (r.set i (d1 - c), (if x < y then 1 else 0) + (if d1 < c then 1 else 0)))) fun (r, _) => pure r

@[inline] def subCore (a b : @& View) (n : USize) : Raw := subLoop a b n (Raw.alloc n) 0 0

def mulRow (b : @& View) (lb : USize) (x : UInt64) (r : Raw) (i j : USize) (c : UInt64) : Raw :=
  Id.run <| Loop.up j lb (r, c) (fun j (r, c) =>
    let y := b.limb j
    let lo := x * y
    let k := i + j
    let s1 := lo + r.get k
    let s := s1 + c
    pure (.next (r.set k s, mulHi x y + (if s1 < lo then 1 else 0) + (if s < s1 then 1 else 0)))) fun (r, c) => pure (r.set (i + lb) c)

def mulLoop (a b : @& View) (la lb : USize) (r : Raw) (i : USize) : Raw :=
  Id.run <| Loop.up i la r (fun i r =>
    let x := a.limb i
    pure (.next (if x = 0 then r else mulRow b lb x r i 0 0))) pure

@[inline] def mulCore (a b : @& View) : Raw :=
  let la := a.size
  let lb := b.size
  mulLoop a b la lb (Raw.alloc (la + lb)) 0

def add (a b : @& Nat) : Nat :=
  let va := View.ofNat a
  let vb := View.ofNat b
  let la := va.size
  let lb := vb.size
  (if la < lb then addCore vb va lb else addCore va vb la).finish

def succ (a : @& Nat) : Nat := let va := View.ofNat a; (addLoop va ⟨0⟩ va.size (Raw.alloc (va.size + 1)) 0 1).finish

def sub (a b : @& Nat) : Nat :=
  let va := View.ofNat a
  let vb := View.ofNat b
  match cmp va vb with
  | .gt => (subCore va vb va.size).finish
  | _ => 0

def mul (a b : @& Nat) : Nat := (mulCore (View.ofNat a) (View.ofNat b)).finish

def overflowMul (a b : USize) : Nat :=
  let x := a.toUInt64
  let y := b.toUInt64
  (((Raw.alloc 2).set 0 (x * y)).set 1 (mulHi x y)).finish

def beq (a b : @& Nat) : Bool := isEq (cmp (View.ofNat a) (View.ofNat b))
def ble (a b : @& Nat) : Bool := match cmp (View.ofNat a) (View.ofNat b) with | .gt => false | _ => true
def blt (a b : @& Nat) : Bool := isLt (cmp (View.ofNat a) (View.ofNat b))

def ofUSize (n : USize) : Nat := ((Raw.alloc 1).set 0 n.toUInt64).finish
def ofUInt64 (n : UInt64) : Nat := ((Raw.alloc 1).set 0 n).finish

def toUSize (a : @& Nat) : USize := ((View.ofNat a).limb 0).toUSize
def toUInt64 (a : @& Nat) : UInt64 := (View.ofNat a).limb 0
def toUInt32 (a : @& Nat) : UInt32 := ((View.ofNat a).limb 0).toUInt32
def toUInt16 (a : @& Nat) : UInt16 := ((View.ofNat a).limb 0).toUInt16
def toUInt8 (a : @& Nat) : UInt8 := ((View.ofNat a).limb 0).toUInt8

def hash (a : @& Nat) : UInt64 :=
  let va := View.ofNat a
  let n := va.size
  if n = 0 then 0 else Id.run <| Loop.up 1 n (va.limb 0) (fun i h => pure (.next (mixHash h (va.limb i)))) pure

def divSmallLoop (a : @& View) (d : UInt64) (q : Raw) (i : USize) (r : UInt64) : Raw :=
  Id.run <| Loop.down i (q, r) (fun i (q, r) =>
    let j := i - 1
    let x := a.limb j
    let qj := div128 r x d
    pure (.next (q.set j qj, x - qj * d))) fun (q, _) => pure q

def modSmallLoop (a : @& View) (d : UInt64) (i : USize) (r : UInt64) : UInt64 :=
  Id.run <| Loop.down i r (fun i r =>
    let x := a.limb (i - 1)
    pure (.next (x - div128 r x d * d))) pure

def shlLoop (a : @& View) (n : USize) (s : UInt64) (o : USize) (r : Raw) (i : USize) (c : UInt64) : Raw :=
  Id.run <| Loop.up i n (r, c) (fun i (r, c) =>
    let x := a.limb i
    pure (.next (r.set (o + i) ((x <<< s) ||| c), if s = 0 then 0 else x >>> (64 - s)))) fun (r, c) => pure (r.set (o + n) c)

def shrRawLoop (u : Raw) (n : USize) (s : UInt64) (i : USize) : Raw :=
  Id.run <| Loop.up i n u (fun i u =>
    let x := u.get i
    let y := u.get (i + 1)
    pure (.next (u.set i ((x >>> s) ||| (if s = 0 then 0 else y <<< (64 - s)))))) pure

def mulSubLoop (u : Raw) (v : @& Raw) (n : USize) (qh : UInt64) (j i : USize) (mc bc : UInt64) : Raw × UInt64 :=
  Id.run <| Loop.up i n (u, mc, bc) (fun i (u, mc, bc) =>
    let y := v.get i
    let lo := qh * y
    let p := lo + mc
    let k := j + i
    let x := u.get k
    let d1 := x - p
    pure (.next (u.set k (d1 - bc), mulHi qh y + (if p < lo then 1 else 0), (if x < p then 1 else 0) + (if d1 < bc then 1 else 0))))
    fun (u, mc, bc) =>
      let k := j + n
      let x := u.get k
      let d1 := x - mc
      pure (u.set k (d1 - bc), (if x < mc then 1 else 0) + (if d1 < bc then 1 else 0))

def addBackLoop (u : Raw) (v : @& Raw) (n : USize) (j i : USize) (c : UInt64) : Raw × UInt64 :=
  Id.run <| Loop.up i n (u, c) (fun i (u, c) =>
    let k := j + i
    let x := u.get k
    let s1 := x + v.get i
    let s := s1 + c
    pure (.next (u.set k s, (if s1 < x then 1 else 0) + (if s < s1 then 1 else 0))))
    fun (u, c) =>
      let k := j + n
      let x := u.get k
      let s := x + c
      pure (u.set k s, if s < x then 1 else 0)

def fixLoop (u : Raw) (v : @& Raw) (n j : USize) (qh : UInt64) (neg : Bool) : Raw × UInt64 :=
  if h : neg ∧ qh ≠ 0 then
    let (u, c) := addBackLoop u v n j 0 0
    fixLoop u v n j (qh - 1) (c == 0)
  else (u, qh)
termination_by qh.toNat
decreasing_by
  have : qh.toNat ≠ 0 := fun e => h.2 (UInt64.toNat_inj.mp (by simpa using e))
  rw [UInt64.toNat_sub_of_le _ _ (by simp [UInt64.le_iff_toNat_le]; omega)]; simp; omega

def qhatFix (qh u2 u1 u0 v1 v0 : UInt64) : Nat → UInt64
  | 0 => qh
  | k + 1 =>
    let p0 := qh * v0
    let t := mulHi qh v0
    let m := qh * v1
    let p1 := m + t
    let p2 := mulHi qh v1 + (if p1 < m then 1 else 0)
    if p2 > u2 || (p2 == u2 && (p1 > u1 || (p1 == u1 && p0 > u0))) then qhatFix (qh - 1) u2 u1 u0 v1 v0 k else qh

def divLoop (u : Raw) (v : @& Raw) (n : USize) (q : Raw) (j : USize) : Raw × Raw :=
  Id.run <| Loop.down j (u, q) (fun j (u, q) =>
    let k := j - 1
    let u2 := u.get (k + n)
    let u1 := u.get (k + n - 1)
    let v1 := v.get (n - 1)
    let qh := if u2 ≥ v1 then 0xFFFFFFFFFFFFFFFF else div128 u2 u1 v1
    let qh := qhatFix qh u2 u1 (u.get (k + n - 2)) v1 (v.get (n - 2)) 2
    let (u, b) := mulSubLoop u v n qh k 0 0 0
    let (u, qh) := fixLoop u v n k qh (b != 0)
    pure (.next (u, q.set k qh))) fun (u, q) => pure (q, u)

def divModBig (a b : @& View) (la n : USize) : Raw × Raw :=
  let s := 63 - (b.limb (n - 1)).log2
  let u := shlLoop a la s 0 (Raw.alloc (la + 1)) 0 0
  let v := shlLoop b n s 0 (Raw.alloc (n + 1)) 0 0
  let (q, r) := divLoop u v n (Raw.alloc (la - n + 1)) (la - n + 1)
  (q, shrRawLoop r n s 0)

def div (a b : @& Nat) : Nat :=
  let va := View.ofNat a
  let vb := View.ofNat b
  let lb := vb.size
  if lb = 0 then 0 else
  if isLt (cmp va vb) then 0 else
  let la := va.size
  if lb = 1 then (divSmallLoop va (vb.limb 0) (Raw.alloc la) la 0).finish
  else (divModBig va vb la lb).1.finish

def mod (a b : @& Nat) : Nat :=
  let va := View.ofNat a
  let vb := View.ofNat b
  let lb := vb.size
  if lb = 0 then a else
  if isLt (cmp va vb) then a else
  let la := va.size
  if lb = 1 then ofUInt64 (modSmallLoop va (vb.limb 0) la 0)
  else (divModBig va vb la lb).2.finish

def divModView (a b : @& View) (la lb : USize) : Raw × Raw :=
  if isLt (cmp a b) then (Raw.alloc 0, addCore a ⟨0⟩ la) else
  if lb = 1 then
    let d := b.limb 0
    (divSmallLoop a d (Raw.alloc la) la 0, (Raw.alloc 1).set 0 (modSmallLoop a d la 0))
  else divModBig a b la lb

@[inline] def divExact (a b : @& Nat) : Nat := div a b

@[specialize] def bitLoop (op : UInt64 → UInt64 → UInt64) (a b : @& View) (n : USize) (r : Raw) (i : USize) : Raw :=
  Id.run <| Loop.up i n r (fun i r => pure (.next (r.set i (op (a.limb i) (b.limb i))))) pure

def land (a b : @& Nat) : Nat :=
  let va := View.ofNat a
  let vb := View.ofNat b
  let n := min va.size vb.size
  (bitLoop (· &&& ·) va vb n (Raw.alloc n) 0).finish
def lor (a b : @& Nat) : Nat :=
  let va := View.ofNat a
  let vb := View.ofNat b
  let n := max va.size vb.size
  (bitLoop (· ||| ·) va vb n (Raw.alloc n) 0).finish
def xor (a b : @& Nat) : Nat :=
  let va := View.ofNat a
  let vb := View.ofNat b
  let n := max va.size vb.size
  (bitLoop (· ^^^ ·) va vb n (Raw.alloc n) 0).finish

def shiftLeft (a s : @& Nat) : Nat :=
  let va := View.ofNat a
  let vs := View.ofNat s
  let la := va.size
  if la = 0 then 0 else
  if vs.size > 1 || vs.limb 0 > 0xFFFFFFFF then tooBig "Nat.shiftl exponent is too big" else
  let sh := vs.limb 0
  if la = 1 && sh < 63 && va.limb 0 < (1 : UInt64) <<< (63 - sh) then (va.limb 0 <<< sh).toNat else
  let o := (sh >>> 6).toUSize
  (shlLoop va la (sh &&& 63) o (Raw.alloc (la + o + 1)) 0 0).finish

def shrLoop (a : @& View) (n : USize) (s : UInt64) (o : USize) (r : Raw) (i : USize) : Raw :=
  Id.run <| Loop.up i n r (fun i r =>
    let x := a.limb (o + i)
    let y := a.limb (o + i + 1)
    pure (.next (r.set i ((x >>> s) ||| (if s = 0 then 0 else y <<< (64 - s)))))) pure

def shiftRight (a s : @& Nat) : Nat :=
  let va := View.ofNat a
  let vs := View.ofNat s
  let la := va.size
  if vs.size > 1 then 0 else
  let sh := vs.limb 0
  let o := sh >>> 6
  if o ≥ la.toUInt64 then 0 else
  let o := o.toUSize
  (shrLoop va (la - o) (sh &&& 63) o (Raw.alloc (la - o)) 0).finish

def powLoop (b : Nat) (e : UInt64) (acc : Nat) : Nat :=
  if h : e = 0 then acc else
  if e = 1 then acc * b else
  powLoop (b * b) (e >>> 1) (if e &&& 1 = 1 then acc * b else acc)
termination_by e.toNat
decreasing_by
  have : e.toNat ≠ 0 := fun x => h (UInt64.toNat_inj.mp (by simpa using x))
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]; omega

def pow (a e : @& Nat) : Nat :=
  let ve := View.ofNat e
  if ve.size > 1 || ve.limb 0 > 0xFFFFFFFF then
    if a = 0 then 0 else if a = 1 then 1 else tooBig "Nat.pow exponent is too big"
  else powLoop a (ve.limb 0) 1

def gcd (a b : @& Nat) : Nat :=
  if a = 0 then b else gcd (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))

def log2 (a : @& Nat) : Nat :=
  let va := View.ofNat a
  let n := va.size
  if n = 0 then 0 else (64 * (n - 1).toUInt64 + (va.limb (n - 1)).log2).toNat

def powMod (b e m : @& Nat) : Nat :=
  if e = 0 then 1 % m
  else
    let r := powMod (b * b % m) (e / 2) m
    if e % 2 = 1 then r * b % m else r
termination_by e
decreasing_by omega

def ofDecimal (s : @& String) : Nat := s.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

end HplRt.Nat
