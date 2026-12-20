module

public import Hpl.Front.IR.Decl

public section

namespace Hpl.ConstEval
open Lean (Name)

inductive Reason where
  | text (message : String)
  | collision (name : Name)
  | noLiteral (type : Ty)
  | panics
  | prints
  | moduleBytes (limit : Nat)
  | moduleSteps (share : Nat)

inductive Status where
  | fuel
  | kept (why : Reason)
  | baked (bytes objects : Nat)

structure Attempt where
  steps : Nat := 0
  counted : Bool := false
  status : Status

structure Event where
  name : Name
  attempt : Attempt

structure Verdict where
  drop : Bool := false
  baked : Option Baked := none
  attempt : Option Attempt := none
  literal : Option Lit := none

end Hpl.ConstEval
