module

public import Hpl.Sem.Interp
public import Hpl.Sem.WP
import Hpl.Sem.Interp.Heap
import Hpl.Specs.Defs.Refines
import Hpl.Check.OracleTables

@[expose] public section

open Hpl.Interp Hpl.Interp.Heap

namespace Hpl.Interp.Prims

def natFn : ArithOp → Nat → Nat → Nat
  | .add => Nat.add | .mul => Nat.mul | .sub | .subx => Nat.sub
  | .div => Nat.div | .mod => Nat.mod | .shr => Nat.shiftRight
  | .lt => fun a b => if @decide (a < b) (Nat.decLt a b) then 1 else 0
  | .le => fun a b => if @decide (a ≤ b) (Nat.decLe a b) then 1 else 0
  | .eq => fun a b => if @decide (a = b) (Nat.decEq a b) then 1 else 0

def NoWrap (op : ArithOp) (a b : Nat) : Prop :=
  (op = .add → a + b < 2 ^ 64) ∧ (op = .mul → a * b < 2 ^ 64) ∧ (op = .subx → b ≤ a)

def natSmallFn : Ty → Option (Nat → UInt64)
  | .u8 => some fun k => (Nat.toUInt8 k).toUInt64
  | .u16 => some fun k => (Nat.toUInt16 k).toUInt64
  | .u32 => some fun k => (Nat.toUInt32 k).toUInt64
  | .u64 => some Nat.toUInt64
  | .usize => some fun k => (Nat.toUSize k).toUInt64
  | _ => catchall% none

end Hpl.Interp.Prims

namespace Hpl.Interp

def arithW (op : ArithOp) (x y : UInt64) : Val := match op with
  | .add => .int (x + y) | .mul => .int (x * y) | .sub => .int (if x ≥ y then x - y else 0)
  | .subx => .int (x - y)
  | .lt => .int (if x < y then 1 else 0) | .le => .int (if x ≤ y then 1 else 0) | .eq => .int (if x == y then 1 else 0)
  | .div => .int (if y == 0 then 0 else x / y) | .mod => .int (if y == 0 then x else x % y)
  | .shr => .int (if y < 64 then x >>> y else 0)

end Hpl.Interp

namespace Hpl.Interp.Prims

abbrev Gives {α} (m : M α) (st : St) (P : α → St → Prop) : Prop := WP (fun e => e = .fuel) m st P

def Live (h : Array Cell) (a : Nat) (o : Obj) : Prop := ∃ c, h[a]? = some c ∧ c.freed = false ∧ c.obj = o

def NatH (h : Array Cell) : Val → Nat → Prop
  | .box n, x => n = x ∧ x < 2 ^ 63
  | .ref a, x => 2 ^ 63 ≤ x ∧ Live h a (.nat x)
  | _, _ => False

def IntL (h : Array Cell) : Val → Int → Prop
  | .box n, i => i31 i = true ∧ n = (i % 2 ^ 32).toNat
  | .ref a, i => i31 i = false ∧ Live h a (.bigint i)
  | _, _ => False

def IntW (h : Array Cell) : Val → Int → Prop
  | .iw w, i => w = i ∧ i62 i = true
  | .ref a, i => i31 i = false ∧ Live h a (.bigint i)
  | _, _ => False

def IntV (word : Bool) (h : Array Cell) (v : Val) (i : Int) : Prop := if word then IntW h v i else IntL h v i

def BoolV (v : Val) (b : Bool) : Prop := v = .int (if b then 1 else 0)

inductive ISpec where
  | bin (f : Int → Int → Int)
  | exact (f : (x y : Int) → y ∣ x → Int)
  | un (f : Int → Int)
  | cmp (f : Int → Int → Bool)
  | test (f : Int → Bool)
  | ofNat (f : Nat → Int)
  | toNat (f : Int → Nat)
  | wrap (f : Int → UInt64)
  | unwrap (w : Nat) (f : UInt64 → Int)

def intSpec : String → Option ISpec
  | "lean_int_add" => some (.bin Int.add)
  | "lean_int_sub" => some (.bin Int.sub)
  | "lean_int_mul" => some (.bin Int.mul)
  | "lean_int_neg" => some (.un Int.neg)
  | "lean_int_div" => some (.bin Int.tdiv)
  | "lean_int_mod" => some (.bin Int.tmod)
  | "lean_int_ediv" => some (.bin Int.ediv)
  | "lean_int_emod" => some (.bin Int.emod)
  | "lean_int_div_exact" => some (.exact Int.divExact)
  | "lean_int_dec_eq" => some (.cmp fun a b => @decide (a = b) (Int.decEq a b))
  | "lean_int_dec_lt" => some (.cmp fun a b => @decide (a < b) (Int.decLt a b))
  | "lean_int_dec_le" => some (.cmp fun a b => @decide (a ≤ b) (Int.decLe a b))
  | "lean_int_dec_nonneg" => some (.test fun a => @decide (Int.NonNeg a) (Int.decNonneg a))
  | "lean_nat_to_int" => some (.ofNat Int.ofNat)
  | "lean_int_neg_succ_of_nat" => some (.ofNat Int.negSucc)
  | "lean_nat_abs" => some (.toNat Int.natAbs)
  | "lean_int8_of_int" => some (.wrap fun i => (Int8.ofInt i).toUInt8.toUInt64)
  | "lean_int16_of_int" => some (.wrap fun i => (Int16.ofInt i).toUInt16.toUInt64)
  | "lean_int32_of_int" => some (.wrap fun i => (Int32.ofInt i).toUInt32.toUInt64)
  | "lean_int64_of_int" => some (.wrap fun i => (Int64.ofInt i).toUInt64)
  | "lean_isize_of_int" => some (.wrap fun i => (ISize.ofInt i).toUSize.toUInt64)
  | "lean_int8_to_int" => some (.unwrap 8 fun n => Int8.toInt ⟨n.toUInt8⟩)
  | "lean_int16_to_int" => some (.unwrap 16 fun n => Int16.toInt ⟨n.toUInt16⟩)
  | "lean_int32_to_int" => some (.unwrap 32 fun n => Int32.toInt ⟨n.toUInt32⟩)
  | "lean_int64_to_int_sint" => some (.unwrap 64 fun n => Int64.toInt ⟨n⟩)
  | "lean_isize_to_int" => some (.unwrap 64 fun n => ISize.toInt ⟨n.toUSize⟩)
  | _ => none

def ISpec.Sat (word : Bool) (p : Prim) : ISpec → Prop
  | .bin f => ∀ ap a b x y st, IntV word st.heap a x → IntV word st.heap b y →
      Gives (p ap [a, b]) st fun v st' => IntV word st'.heap v (f x y)
  | .exact f => ∀ ap a b x y (h : y ∣ x) st, IntV word st.heap a x → IntV word st.heap b y →
      Gives (p ap [a, b]) st fun v st' => IntV word st'.heap v (f x y h)
  | .un f => ∀ ap a x st, IntV word st.heap a x → Gives (p ap [a]) st fun v st' => IntV word st'.heap v (f x)
  | .cmp f => ∀ ap a b x y st, IntV word st.heap a x → IntV word st.heap b y →
      Gives (p ap [a, b]) st fun v _ => BoolV v (f x y)
  | .test f => ∀ ap a x st, IntV word st.heap a x → Gives (p ap [a]) st fun v _ => BoolV v (f x)
  | .ofNat f => ∀ ap a x st, NatH st.heap a x → Gives (p ap [a]) st fun v st' => IntV word st'.heap v (f x)
  | .toNat f => ∀ ap a x st, IntV word st.heap a x → Gives (p ap [a]) st fun v st' => NatH st'.heap v (f x)
  | .wrap f => ∀ ap a x st, IntV word st.heap a x → Gives (p ap [a]) st fun v _ => v = .int (f x)
  | .unwrap w f => ∀ ap (n : UInt64) st, n.toNat < 2 ^ w → Gives (p ap [.int n]) st fun v st' => IntV word st'.heap v (f n)

end Hpl.Interp.Prims

namespace Hpl.Interp.Prims

def ArrH (h : Array Cell) (v : Val) (xs : Array Val) : Prop := ∃ r, v = .ref r ∧ Live h r (.arr xs) ∧ xs.size < 2 ^ 63

def u8 (x : UInt8) : Val := .int x.toUInt64

def BytesH (h : Array Cell) (v : Val) (b : ByteArray) : Prop :=
  ∃ r, v = .ref r ∧ Live h r (.sarr .u8 (b.data.map u8)) ∧ b.size < 2 ^ 63

def FloatsH (h : Array Cell) (v : Val) (f : FloatArray) : Prop :=
  ∃ r, v = .ref r ∧ Live h r (.sarr .f64 (f.data.map .f64)) ∧ f.size < 2 ^ 63

def USizeV (v : Val) (i : USize) : Prop := v = .int i.toUInt64

def oob (st : St) (k n : Nat) : Array String := if k < n then st.panics else st.panics.push "index out of bounds"

end Hpl.Interp.Prims
