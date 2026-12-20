module

public import Hpl.Front.IR.Expr

public section

namespace Hpl.Fuse

open Std (HashMap HashSet)

structure Fam where
  push : Lean.Name × Nat × Nat
  uget : Lean.Name × Nat × Nat
  uset : Lean.Name × Nat × Nat × Nat
  size : Lean.Name × Nat
  usize : Lean.Name × Nat
  empty : List Lean.Name

def fam (c : Cont) : Fam :=
  let n (o : AOp) : Lean.Name := (Prim.nameOf? (.arr c o)).getD .anonymous
  let a (o : AOp) (k : Prim.Role) : Nat := (Prim.arg? (n o) k).getD 0
  { push := (n .push, a .push .arr, a .push .val), uget := (n .uget, a .uget .arr, a .uget .idx),
    uset := (n .uset, a .uset .arr, a .uset .idx, a .uset .val), size := (n .size, a .size .arr),
    usize := (n .usize, a .usize .arr), empty := Prim.names fun o => o == .arr c .mkEmpty || o == .empty c }

def fams : List Fam := [fam .arr, fam .floats, fam .bytes]

def totalPrims (exts : List ExtFn) (total : Lean.Name → Bool) : HashSet Lean.Name :=
  exts.foldl (init := {}) fun s e => if e.total || total e.name then s.insert e.name else s

def totalExpr (tp : HashSet Lean.Name) : Expr → Bool
  | .prim f _ => (Prim.op? f).any PrimOp.total || f == `Array.toList || f == `List.reverse._redArg || tp.contains f
  | .lit _ | .var _ | .ctor .. | .proj .. | .pap .. | .mk _ | .field .. | .vmk .. | .vfield ..
  | .arith .. | .natCmp .. | .wide .. => true
  | .conv c _ => (c.mode matches .copy)
  | .call .. | .ap .. | .op .. | .reset .. | .reuse .. => false

end Hpl.Fuse
