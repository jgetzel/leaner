module

public import Hpl.Front.IR.Decl
import Hpl.Front.PrimSym

public section

section
namespace Hpl.RC

def _root_.Hpl.ExtFn.mask (e : ExtFn) : List Bool := e.params.map (·.borrow)

def _root_.Hpl.HplOp.mask (o : HplOp) : List Bool := (o.sig?.map fun s => s.params.map (·.borrow)).getD []

def masksOf (p : Program) : Std.HashMap Lean.Name (List Bool) :=
  p.decls.foldl (init := (p.exts.foldl (init := {}) fun m e => m.insert e.name e.mask)) fun m d =>
    m.insert d.name (d.formals.map (·.borrowed))

def borrowedGets : List (Lean.Name × Lean.Name × Nat) :=
  Prim.table (· matches .arr _ .ugetBor | .arr _ .getBor | .arr _ .getBor!) fun r => match r.op with
    | .arr c o => do pure (← Prim.nameOf? (.arr c o.owned), r.name, ← r.arg? .arr)
    | _ => none

end Hpl.RC
end

section
namespace Hpl.RC

def aopOwned (elem : Ty) (op : AOp) (i : Nat) : Bool :=
  op.writeArg == some i || (elem.holds && op.storedArg == some i)

end Hpl.RC
end

namespace Hpl.Drop

abbrev Drops := Std.HashMap Ty.Lean DropTy

def dropsOf (p : Program) : Drops :=
  p.drops.foldl (fun m t => m.insert t.key t) {}

def typesOf (d : Decl) : Std.HashMap Var Ty.Lean :=
  d.foldBinders (fun m x t => match t.facts.object.bind (·.dropKey) with | some k => m.insert x k | none => m) {}

def scalar (drops : Drops) (of : Std.HashMap Var Ty.Lean) (x : Var) (tag : Nat) : Bool :=
  (of[x]?.bind (drops[·]?)).any fun t => !t.ctors.any (·.cidx == tag)

end Hpl.Drop
