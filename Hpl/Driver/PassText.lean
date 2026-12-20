module

public import Hpl.Front.IR.Text
public import Hpl.Pass.PassM
public import Hpl.Pass.Linkage
public import Hpl.Pass.Narrow
public import Hpl.Pass.Cse
public import Hpl.Pass.Hoist
public import Hpl.Pass.Nonblocking
public import Hpl.Pass.Drop
public import Hpl.Pass.Elems
public import Hpl.Pass.Fold
public import Hpl.Pass.ArgProj
import Gear.Text.Derive

public section

namespace Hpl.PassText
open Gear.Text Hpl Hpl.IRText
open Lean (Name NameSet)

instance {α β : Type} [Text α] [Text β] [BEq α] [Hashable α] : Text (Std.HashMap α β) :=
  ⟨fun m => Text.put m.toList, fun n => do return Std.HashMap.ofList (← (Text.get n : Dec (List (α × β))))⟩

instance {α : Type} [Text α] [BEq α] [Hashable α] : Text (Std.HashSet α) :=
  ⟨fun s => Text.put s.toList, fun n => do return (← (Text.get n : Dec (List α))).foldl (·.insert ·) {}⟩

instance : Text NameSet := ⟨fun s => Text.put s.toList, fun n => do return (← (Text.get n : Dec (List Name))).foldl (·.insert ·) {}⟩

instance : Text Decl.Writes :=
  ⟨fun w => Text.put w.rows, fun n => do
    let some w := Decl.Writes.ofRows? (← Text.get n) | Dec.fail "one write per operation"
    return w⟩

instance : Text Decl.Releases :=
  ⟨fun r => Text.put r.rows, fun n => do
    let some r := Decl.Releases.ofRows? (← Text.get n) | Dec.fail "one release per binder"
    return r⟩

derive_text Decl.Param Decl ProgramData

instance : Text Program :=
  ⟨fun p => Text.put p.toProgramData, fun n => do
    match Program.ofData (← Text.get n) with
    | .ok p => pure p
    | .error why => Dec.fail why⟩

instance : Text Target.Target where
  put t := Text.put t.name
  get n := do
    let some t := Gear.Spell.find? (← Text.get n) | Dec.fail "a supported target name"
    return t

derive_text Phase Knob Exp OptLevel Flags PassCache.NameFact PassCache.Facts Driver.Pre

derive_text Options.UniqueMutant Options.PermMutant Options.TestOpts Options.ToolchainLayout Options.LayoutPolicy

derive_text Fields.Want DiagId Diag.Fix Severity Diag Narrow.Entry Unique.Inferred Unique.OriginId Unique.Fact Unique.Result Unbox.Dir Unbox.Origin Unbox.Note.Kind Unbox.Note

derive_text Pipeline.Outside Fresh.Hide

derive_text Narrow.Seeds Pipeline.Linked Pipeline.Entered

end Hpl.PassText
