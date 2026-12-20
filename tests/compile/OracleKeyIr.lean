import Gear.CText
import Hpl.Check.OracleKey
open Gear
open Lean

#eval show CoreM Unit from do
  let r := Hpl.OracleKey.reach (← getEnv)
  let names := r.decls.map (·.1)
  for n in [`Hpl.Oracle.verdict, `Hpl.Oracle.keyParts, `Hpl.Oracle.genF, `Hpl.Interp.run, `Hpl.RcCheck.check,
      `Hpl.Check.program, `Hpl.LbCheck.program, `Hpl.OwnFrag.program] do
    unless names.contains n do throwError "OracleKeyIr: {n} is not in the oracle's code key"
  for n in [`Hpl.Oracle.snapshots, `Hpl.Driver.stages, `Hpl.Oracle.reference, `Hpl.Oracle.caseInputs] do
    if names.contains n then throwError "OracleKeyIr: {n} (its output is in the key as data) is in the code key"
  for n in [`Hpl.Oracle.leanSide, `Hpl.Import.Ask.run, `Hpl.Oracle.monoParams] do
    if names.contains n then throwError "OracleKeyIr: the checking code reaches {n}: it reads the Lean environment the gathered reference and case inputs stand for"
  unless r.refs.isEmpty do throwError "OracleKeyIr: the checking code reads {r.refs.toList}"
  unless r.externs.isEmpty do throwError "OracleKeyIr: externs reached: {r.externs.toList}"
  let (h, n, _) := Hpl.OracleKey.code
  unless n == r.decls.size do throwError "OracleKeyIr: Hpl.OracleKey.code has {n} definitions, reach finds {r.decls.size}"
  IO.println s!"oracle-code-ir\tdecls={n}\trefs={r.refs.size}\thash={Gear.CText.hex16 h}"
