import Leaner.Annot.Expect
import Hpl.Front.Import.Lty
import Hpl.Front.Import.Code
import Lean.Compiler.LCNF.PhaseExt
import Hpl.Pass.Fields

open Hpl

@[expect elab] def recordKey : Ty.Lean := .app `Envelope [] [.const ``Int8]

def recordData := Ty.Data.index [⟨`Envelope, 1, [[(.obj 0, .var 0), (.scalar 1 0 .u8, .boolTy)]]⟩]

def specialized : Ty := .struct (.tuple (.lean recordKey)) (Layout.structRec 0 [(.obj 0, .obj), (.scalar 1 0 .bool, .bool)])

#guard match Fields.wantsOf recordData ([] : Fields.Reads) .anyTy specialized (fun _ => .any) with
  | .ok [x, y] => x.read.key == .const ``Int8 && y.read.key == .boolTy
  | _ => false


#eval show Lean.CoreM Unit from do
  let some d ← Import.dataOf? ``Lean.Name | throwError "missing runtime name type"
  let D := Ty.Data.index [d]
  for i in [1, 2] do
    unless D.slot? (.const ``Lean.Name) (some i) (.scalar 2 0 .u64) == some .u64Ty do
      throwError "missing computed field"

def applied (ks : List Ty.Lean) : Ty.Lean := .app ``lcAny [] ks
def visible (a b : Ty.Lean) : Ty.Lean := .app ``Prod [0, 0] [a, b]
def inferredPair : Ty := .struct (.tuple (.lean (visible .u32Ty .anyTy))) (Layout.structRec 0 [(.obj 0, .u32), (.obj 1, .obj)])

#guard inferredPair.fieldOwner .anyTy == visible .u32Ty .anyTy
#guard inferredPair.fieldOwner (applied [.anyTy, .anyTy]) == visible .u32Ty .anyTy
#guard inferredPair.fieldOwner (applied [.u32Ty, .natTy]) == visible .u32Ty .natTy
#guard inferredPair.fieldOwner (applied [.u8Ty, .anyTy]) == applied [.u8Ty, .anyTy]
#guard inferredPair.fieldOwner (applied [.anyTy]) == applied [.anyTy]
#guard inferredPair.fieldOwner (applied [.var 0, .natTy]) == applied [.var 0, .natTy]
#guard inferredPair.fieldOwner .erasedTy == .erasedTy
#guard inferredPair.fieldOwner recordKey == recordKey

inductive Unrelated where
  | first | second

inductive Unrelated._impl where
  | first | second

#eval show Lean.CoreM Unit from do
  let name := Lean.mkConst ``Lean.Name
  let impl := Lean.mkConst (``Lean.Name ++ `_impl)
  let wrapped := fun t => Lean.Expr.forallE .anonymous t (Lean.mkApp (Lean.mkConst ``Array) t) .default
  unless (← Import.runtimeKey (wrapped impl)) == (← Import.runtimeKey (wrapped name)) do
    throwError "computed field implementation differs under function or array"
  let ps := [Ty.Lean.var 0, .app ``Array [] [.var 0]]
  let args := [some (← Import.runtimeKey impl), some (.app ``Array [] [.const ``Lean.Name])]
  unless Ty.Lean.substitution? ps .erasedTy args none true == some [.const ``Lean.Name] do
    throwError "computed field argument differs from its source type"
  let other ← Import.runtimeKey (Lean.mkConst ``Unrelated._impl)
  unless other == .const ``Unrelated._impl &&
      (Ty.Lean.substitution? ps .erasedTy [some other, some (.app ``Array [] [.const ``Unrelated])] none true).isNone do
    throwError "unrelated implementation was identified by name"

namespace RuntimeAliases

def Word := UInt64
@[irreducible] def Chained := Word
opaque Hidden : Type := UInt64
def Indirect := Hidden
opaque HiddenFamily (α : Type) : Type := IO α
def HiddenThrough (α : Type) := HiddenFamily α
def Predicate (n : Nat) := n = n
def WordAction := IO UInt64
def Action (α : Type) := IO α
def Numbers := List Nat
def Vacant := Empty
def Swapped.{u, v} (α : Type u) (β : Type v) := Prod β α

inductive Stamped where
  | left (n : Nat)
  | right (s : String)
with
  @[computed_field] stamp : Stamped → Word
    | .left n => n.toUInt64
    | .right s => s.length.toUInt64

@[noinline] def visit : Stamped → Nat
  | .left n => n
  | .right s => s.length

#eval show Lean.CoreM Unit from do
  let some m ← Import.monoDecl? ``visit | throwError "missing arms"
  let ((d, _, _), _) ← Import.importDecl { cx := Import.ImportCx.ofEnv {} (← Lean.getEnv) } {} m
  let some data ← Import.dataOf? ``Stamped | throwError "missing type"
  let D := Ty.Data.index [data]
  let ks := d.body.letList.filterMap fun (_, t, _, e) => match e with
    | .proj (.scalar _ _ .u64) _ => some t.key
    | _ => catchall% none
  unless ks == [.u64Ty, .u64Ty] &&
      [0, 1].all (fun tag => D.slot? (.const ``Stamped) (some tag) (.scalar 1 0 .u64) == some .u64Ty) do
    throwError "computed fields and signatures disagree"
  for n in [``Lean.Expr.Data, ``Chained] do
    unless (← Import.runtimeKey (Lean.mkConst n)) == .u64Ty do throwError "unexpanded alias {n}"
  for n in [``Hidden, ``Indirect, ``Unrelated, ``Unrelated._impl, ``lcAny, ``lcErased] do
    unless (← Import.runtimeKey (Lean.mkConst n)) == .const n do throwError "unexpected expansion of {n}"
  let applyWord := fun f => Lean.mkApp (Lean.mkConst f) (Lean.mkConst ``UInt64)
  for f in [``HiddenFamily, ``HiddenThrough] do
    unless (← Import.runtimeKey (applyWord f)) == .app f [] [.u64Ty] do
      throwError "opaque family crossed {f}"
  let pred := Lean.mkApp (Lean.mkConst ``Predicate) (Lean.mkNatLit 1)
  unless (← Import.runtimeKey pred) == Ty.Lean.ofExpr pred do throwError "erased proposition expanded"
  for t in [Lean.mkConst ``Vacant, Lean.mkConst ``WordAction, Lean.mkConst ``Numbers,
      applyWord ``IO, applyWord ``BaseIO, applyWord ``Action] do
    let base ← Lean.Meta.MetaM.run' <| Lean.Compiler.LCNF.toLCNFType t
    unless (← Import.runtimeKey t) == (← Import.runtimeKey base) do
      throwError "alias differs from signature {t}"
  let swapped := Lean.mkConst ``Swapped [.zero, .succ .zero]
  let app := fun f => Lean.mkApp2 f (Lean.mkConst ``Word) (Shape.placeholder 0)
  unless (← Import.runtimeKey (app swapped)) == .app ``Prod [1, 0] [.var 0, .u64Ty] do
    throwError "universe or placeholder changed"
  unless (← Import.runtimeKey swapped) == .app ``Swapped [0, 1] [] &&
      (← Import.runtimeKey (Lean.mkApp swapped (Lean.mkConst ``Word))) == .app ``Swapped [0, 1] [.u64Ty] &&
      (← Import.runtimeKey (app (Lean.mkConst ``Swapped))) == .app ``Swapped [] [.u64Ty, .var 0] do
    throwError "partial or level-erased alias expanded"
  for us in [[.zero], [.param `u, .param `v]] do
    let t := Lean.mkApp2 (Lean.mkConst ``Swapped us) (Lean.mkConst ``Nat) (Shape.placeholder 0)
    unless (← Import.runtimeKey t) == Ty.Lean.ofExpr t do
      throwError "incomplete or symbolic universes substituted"

end RuntimeAliases
