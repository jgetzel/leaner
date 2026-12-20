module

public meta import Lean.Elab.Command
import Lean.Exception

public meta section

namespace Gear.Spell.Derive
open Lean Elab Command

def kebab (s : String) : String :=
  String.join (s.toList.map fun c => if c.isUpper then "-" ++ c.toLower.toString else c.toString)

private def gen (n : Name) : CommandElabM (Array String) := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | throwError "derive_spell: {n} is not an inductive type"
  unless iv.numParams == 0 && iv.numIndices == 0 do throwError "derive_spell: {n} has parameters or indices"
  let tn := n.toString (escape := true)
  let mut alts := ""
  let mut all := #[]
  for c in iv.ctors do
    let some (.ctorInfo ci) := env.find? c | throwError "derive_spell: {c} is not a constructor"
    unless ci.numFields == 0 do throwError "derive_spell: {c} has fields: only an enumeration spells as words"
    let .str _ s := c | throwError "derive_spell: {c} has no string name"
    let cn := c.toString (escape := true)
    alts := alts ++ s!"\n  | @{cn} => {repr (kebab s)}"
    all := all.push s!"@{cn}"
  return #[s!"def _root_.{tn}.name : {tn} → String{alts}",
    s!"def _root_.{tn}.all : List {tn} := [{", ".intercalate all.toList}]",
    s!"instance : Gear.Spell {tn} := ⟨{tn}.all, {tn}.name⟩"]

private def withInfo (i : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node i k (args.map (withInfo i))
  | .atom _ v => .atom i v
  | .ident _ raw v pre => .ident i raw v pre
  | .missing => .missing

elab "derive_spell " ids:ident+ : command => do
  for id in ids do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    for s in ← gen n do
      match Parser.runParserCategory (← getEnv) `command s with
      | .ok stx => elabCommand (withInfo (SourceInfo.fromRef id) stx)
      | .error e => throwError "derive_spell: {n}: {e}\n{s}"

end Gear.Spell.Derive
