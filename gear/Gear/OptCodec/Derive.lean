module

public meta import Lean.Elab.Command
import Lean.Exception

public meta section

namespace Gear.OptCodec.Derive
open Lean Elab Command

private def gen (n pre : Name) : CommandElabM (Array String) := do
  let env ← getEnv
  unless isStructure env n do throwError "derive_options: {n} is not a structure"
  let fs := getStructureFieldsFlattened env n (includeSubobjectFields := false)
  let tn := n.toString (escape := true)
  let fld (f : Name) := f.toString (escape := true)
  let key (f : Name) := "`" ++ (pre ++ f).toString (escape := true)
  let put := fs.foldl (fun e f => s!"Gear.OptVal.put {key f} c.{fld f} ({e})") "o"
  let fields := ", ".intercalate (fs.toList.map fun f => s!"{fld f} := Gear.OptVal.get o {key f} d.{fld f}")
  return #[s!"def _root_.{tn}.toOptions (c : {tn}) (o : Lean.Options := \{}) : Lean.Options :=\n  {put}",
    s!"def _root_.{tn}.ofOptions (o : Lean.Options) : {tn} :=\n  let d : {tn} := \{}\n  \{ {fields} }"]

private def withInfo (i : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node i k (args.map (withInfo i))
  | .atom _ v => .atom i v
  | .ident _ raw v pre => .ident i raw v pre
  | .missing => .missing

elab "derive_options " id:ident pre:name : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  for s in ← gen n pre.getName do
    match Parser.runParserCategory (← getEnv) `command s with
    | .ok stx => elabCommand (withInfo (SourceInfo.fromRef id) stx)
    | .error e => throwError "derive_options: {n}: {e}\n{s}"

end Gear.OptCodec.Derive
