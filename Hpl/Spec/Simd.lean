module

public import Hpl.Front.IR.Ty

public section

namespace Hpl.Simd

inductive Kind where
  | bin (op : String)
  | shift (op : String)
  | splat | hsum | load | store
  deriving BEq, Repr

structure Info where
  vt : String
  lanes : Nat
  float : Bool
  elem : String
  kind : Kind

def Kind.vecArgs : Kind → List Nat
  | .bin _ => [0, 1] | .shift _ => [0] | .splat => [] | .hsum => [0] | .load => [] | .store => [2]

def Kind.vecRes : Kind → Bool
  | .bin _ | .shift _ | .splat | .load => true
  | _ => false

private def types : List (String × String × Nat × Bool) :=
  [("F64x2", "hpl_f64x2", 2, true), ("F64x4", "hpl_f64x4", 4, true), ("U32x4", "hpl_u32x4", 4, false), ("U32x8", "hpl_u32x8", 8, false)]

def info? (f : Lean.Name) : Option Info :=
  match f with
  | .str (.str (.str .anonymous "LeanerSimd") ty) op => do
    let (_, vt, n, fl) ← types.find? (·.1 == ty)
    let kind ← match op with
      | "add" => some (Kind.bin "+") | "sub" => some (.bin "-") | "mul" => some (.bin "*")
      | "div" => if fl then some (.bin "/") else none
      | "and" => if fl then none else some (.bin "&") | "or" => if fl then none else some (.bin "|")
      | "xor" => if fl then none else some (.bin "^")
      | "shl" => if fl then none else some (.shift "<<") | "shr" => if fl then none else some (.shift ">>")
      | "splat" => some .splat | "hsum" => some .hsum | "load" => some .load | "store" => some .store
      | _ => none
    some { vt, lanes := n, float := fl, elem := if fl then "double" else "uint32_t", kind }
  | _ => none

def vecTy? : Lean.Name → Option Ty.Key
  | .str (.str (.str .anonymous "LeanerSimd") ty) _ => some (.lean (.app (.str (.str .anonymous "LeanerSimd") ty) [] []))
  | _ => none

end Hpl.Simd
