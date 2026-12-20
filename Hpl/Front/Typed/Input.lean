module

public import Hpl.Front.Typed.Base
public import Hpl.Front.Typed.Storage
public import Hpl.Front.NameAttrs
import Hpl.Front.Typed.Primitive

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

structure AbiEntry where
  symbol : String
  boxedSymbol : String
  publicBoxed? : Option (Compiler.LCNF.Signature .impure)
  attrs : Hpl.Import.NameAttrs
  taggedReturn : Bool
  publicSig? : Option (Compiler.LCNF.Signature .impure)
  impureSig? : Option (Compiler.LCNF.Signature .impure)
  noinline : Bool := false
  generated : Bool := false
  opaqueSlots : Array OpaqueSlot := #[]

def AbiEntry.exportsBody (a : AbiEntry) : Bool :=
  a.attrs.isLocal && !a.generated && (a.impureSig? <|> a.publicSig?).isSome

structure CaseParameter where
  major : FVarId
  param : FVarId
  induct : Name
  types : Array (Name × Expr)

abbrev SlotPath := FVarId × List (Name × Nat)

inductive SlotSource where
  | param (x : FVarId)
  | field (x : FVarId) (owner : Name) (index : Nat)
  | payload (x : FVarId) (ctor : Name) (index : Nat) (dest : Name) (field : Nat)
  | element (key : SlotPath) (arrays : Option (Array SlotPath)) (callback : Option FVarId)
  deriving BEq

structure SlotCast where
  source : SlotSource
  target : Expr
  deriving BEq

structure Input where
  base : BaseProgram
  pkgPrefix : String
  types : TypeFacts
  abi : Std.HashMap Name AbiEntry
  slotCasts : Std.HashMap Name (Array SlotCast) := {}
  caseParams : Std.HashMap Name (Array CaseParameter) := {}

def primitiveRefs (node : Compiler.LCNF.Code .pure) : Except String (Array Name) := do
  match node with
  | .let l _ => return ((← Primitive.value? l.value).map (·.refs)).getD #[]
  | .cases cs => return ((← Primitive.cases? cs).map (·.refs)).getD #[]
  | _ => return #[]

end Hpl.Typed
