module

public import Hpl.Front.IR.Expr
import Hpl.Pass.RCTab
import Hpl.Front.IR.Array

public section

namespace Hpl.Operands

inductive Callee where
  | call (f : Lean.Name)
  | prim (f : Lean.Name)
  | op (o : HplOp)
  deriving Inhabited

inductive MoveSlot where
  | field (i : Nat)
  | elem (op : AOp) (i : Var)
  deriving BEq

inductive Role where
  | alias
  | arg (c : Callee) (i : Nat)
  | field (s : Slot)
  | elem (i : Nat)
  | captured
  | token
  | moved (slot : MoveSlot)
  | part (s : Slot)
  | sub (c : Option Nat) (i : Nat)
  | conv (k : Conv.Kind)
  | read
  deriving Inhabited

structure Conversion where
  kind : Conv.Kind
  src : Operand
  cell : Option Operand := none
  deriving Inhabited

@[specialize] def Conversion.foldr {β : Type} (c : Conversion) (init : β) (f : Operand → Role → β → β) : β :=
  f c.src (if c.kind == .retag then .alias else .conv c.kind) (match c.cell with
    | some w => f w .token init
    | none => init)

def Conversion.operands (c : Conversion) : List (Operand × Role) :=
  c.foldr [] fun x r acc => (x, r) :: acc

@[specialize] def foldIdx {β : Type} (f : Operand → Role → β → β) (role : Nat → Role) (init : β) : Nat → List Operand → β
  | _, [] => init
  | i, x :: xs => f x (role i) (foldIdx f role init (i + 1) xs)

def Role.owned? (masks : Std.HashMap Lean.Name (List Bool)) : Role → Option Bool
  | .alias | .field _ | .elem _ | .captured | .token => some true
  | .arg (.call f) i | .arg (.prim f) i => some !((masks.getD f []).getD i false)
  | .arg (.op (.arr op el)) i =>
    if RC.aopOwned el op i then some true
    else if i < (op.argTys el).length then some false else none
  | .arg (.op o) i => some !(o.mask.getD i false)
  | .part _ | .sub .. | .conv _ | .read => some false
  | .moved _ => none

def Role.consumes (masks : Std.HashMap Lean.Name (List Bool)) : Role → Bool
  | .alias => false
  | r => r.owned? masks == some true

end Hpl.Operands

namespace Hpl

open Operands

def Expr.conversion? : Expr → Option Operands.Conversion
  | .conv c x => some { kind := c.kind .anyTy, src := x, cell := c.reuse? }
  | .lit _ | .var _ | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none

def Expr.borrowedSlot? : Expr → Option (Var × Var × AOp)
  | .prim g [_, a, i, _] => match Prim.op? g with
    | some (.arr .arr .ugetBor) => some (a.var, i.var, .uset)
    | some (.arr .arr .getBor) => some (a.var, i.var, .set)
    | _ => none
  | _ => catchall% none

def DropWin.moves? (w : DropWin) (xs : List Operand) : Option (List (Nat × Operand)) :=
  if w.slots.length == w.moved && xs.length == w.moved then some (w.slots.zip xs) else none

@[specialize] def Expr.foldrOperands {β : Type} (e : Expr) (init : β) (f : Operand → Operands.Role → β → β) : β :=
  match e with
  | .lit _ => init
  | .var x => f x .alias init
  | .call g xs => foldIdx f (.arg (.call g)) init 0 xs
  | .prim g xs => foldIdx f (.arg (.prim g)) init 0 xs
  | .op o@(.drop (.moveout w)) (x :: xs) =>
    let role := Role.arg (.op o)
    f x (role 0) (match w.moves? xs with
      | some mv => mv.foldr (fun (i, z) acc => f z (.moved (.field i)) acc) init
      | none => foldIdx f role init 1 xs)
  | .op o@(.excl (.take ao _)) (z :: xs@([_, _, i, _, _])) =>
    f z (.moved (.elem ao i.var)) (foldIdx f (.arg (.op o)) init 1 xs)
  | .op o xs => foldIdx f (.arg (.op o)) init 0 xs
  | .ctor _ _ _ _ fs => fs.foldr (fun (s, x) acc => f x (.field s) acc) init
  | .reuse w _ _ _ _ _ fs => f w .token (fs.foldr (fun (s, x) acc => f x (.field s) acc) init)
  | .mk xs | .vmk _ xs => foldIdx f .elem init 0 xs
  | .pap _ _ _ xs => xs.foldr (fun x acc => f x .captured acc) init
  | .ap g xs => f g .captured (xs.foldr (fun x acc => f x .captured acc) init)
  | .reset _ x mv => f x .token (mv.foldr (fun (i, z) acc => f z (.moved (.field i)) acc) init)
  | .proj s x => f x (.part s) init
  | .field i x => f x (.sub none i) init
  | .vfield c i x => f x (.sub (some c) i) init
  | .arith _ x y | .natCmp _ x y _ => f x .read (f y .read init)
  | .wide _ xs => xs.foldr (fun x acc => f x .read acc) init
  | .conv .. => match e.conversion? with
    | some c => c.foldr init f
    | none => init

def Expr.operands (e : Expr) : List (Operand × Operands.Role) :=
  e.foldrOperands [] fun x r acc => (x, r) :: acc

@[inline] def Expr.anyOperand (e : Expr) (p : Operand → Operands.Role → Bool) : Bool :=
  e.foldrOperands false fun x r acc => p x r || acc

end Hpl
