module

public import Lean.CoreM
import Hpl.Base.RuntimeNames
import Hpl.Front.Boundary
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.LCNF.MonoTypes
public import Lean.Compiler.LCNF.ToImpureType
import Lean.Runtime
public import Hpl.Front.IR.Ty
public import Hpl.Front.Layout.Memo

public section

open Lean Compiler.LCNF

namespace Hpl.Import

def ofImpure? (t : Lean.Expr) : Option Ty :=
  if t == ImpureType.uint8 then some .u8
  else if t == ImpureType.uint16 then some .u16
  else if t == ImpureType.uint32 then some .u32
  else if t == ImpureType.uint64 then some .u64
  else if t == ImpureType.usize then some .usize
  else if t == ImpureType.float then some .f64
  else if t == ImpureType.float32 then some .f32
  else if t == ImpureType.object || t == ImpureType.tobject || t == ImpureType.tagged
      || t == ImpureType.erased then some .obj
  else none

def ofImpureResult? (t : Lean.Expr) : Option Ty :=
  if t == ImpureType.void then some .obj else ofImpure? t

def ctorSlot (info : CtorInfo) : CtorFieldInfo → Option (Slot.Of (Option Ty))
  | .erased | .void | .spilled .. => none
  | .object i _ => some (.obj i)
  | .usize i => some (.usize i)
  | .scalar _ off ity => some (.scalar (info.size + info.usize) off (ofImpure? ity))

def _root_.Hpl.Slot.Of.fill (d : Ty) : Slot.Of (Option Ty) → Slot
  | .obj i => .obj i
  | .usize i => .usize i
  | .scalar w off t => .scalar w off (t.getD d)

def isScalarImpure (t : Lean.Expr) : Bool := (ofImpure? t).any (· != .obj)

def opaqueTypes : List Name :=
  [``Nat, ``Int, ``Array, ``ByteArray, ``FloatArray, ``String,
   ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Float, ``Float32] ++ Boundary.leanOnly

def implCells (env : Environment) (iv : InductiveVal) : Bool :=
  let implemented (iv : InductiveVal) := iv.ctors.any fun c => (Compiler.getImplementedBy? env c).isSome
  implemented iv || match iv.name, iv.name.getPrefix with
    | .str _ "_impl", source => match env.find? source with
      | some (.inductInfo s) => implemented s
      | _ => false
    | _, _ => false

def subsetNote :=
  "hpl compiles a subset of Lean"

def toolchainDecl (env : Environment) (c : Name) : Bool :=
  ((env.getModuleIdxFor? c).bind (env.header.moduleNames[·]?)).any Startup.toolchain

namespace Layout

structure Ind where
  iv : InductiveVal
  impl : Bool
  toolchain : Bool

structure Facts where
  tys : Std.HashMap Lean.Expr (Option Ty) := {}
  trivial : Std.HashMap Name (Except Exception (Option TrivialStructureInfo)) := {}
  inds : Std.HashMap Name (Option Ind) := {}
  ctors : Std.HashMap Name (Except Exception CtorLayout) := {}
  fields : Std.HashMap (Lean.Expr × Name) (Except Exception (Option (Array Lean.Expr))) := {}
  binders : Std.HashMap Name (Option (Name × List (String × Bool))) := {}
  recHolders : Std.HashMap Name (Option Name) := {}
  params : Std.HashMap Name (Option (List Bool)) := {}

inductive Query where
  | ty (t : Lean.Expr)
  | trivial (c : Name)
  | ind (c : Name)
  | ctor (c : Name)
  | fields (t : Lean.Expr) (c : Name)
  | binders (c : Name)
  | recHolder (c : Name)
  | params (c : Name)

structure State where
  lay : Hpl.Layout.OfState := {}
  memo : Option (PersistentHashMap Lean.Expr (Option Ty × Option (List String))) := none
  cut : Bool := false
  hits : List String := []
  exprs : PersistentHashMap Ty.Key Lean.Expr := {}
  unboxedMiss : Array (Name × Nat × String) := #[]

def State.adts (s : State) : Std.HashMap Ty.Key AdtInfo := s.lay.allAdts

instance : Inhabited State := ⟨{}⟩

instance : Inhabited Facts := ⟨{}⟩

end Layout

end Hpl.Import
