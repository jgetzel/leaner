module

public import Hpl.Driver.Cli
public import Hpl.Check.Oracle
public import Hpl.Check.OracleKey
public import Hpl.Check.OracleReach
public import Hpl.Check.SemCheck
import Gear.CText
open Gear

public section

namespace Hpl.CheckCli
open Hpl.Options Hpl.Cli

def run (io : Hpl.Io.Ctx) (lib : LibTable) (o : Opts) : CheckCmd → IO Hpl.Driver.Outcome
    | .oracleCode => do
      let (h, n, mods) := Hpl.OracleKey.code
      IO.println s!"oracle-code\thash={Gear.CText.hex16 h}\tdecls={n}\tmodules={",".intercalate mods}\trefs="
      return .exit 0
    | .semCheck f => .exit <$> Hpl.SemCheck.run io f o.plant.isSome (o.cases.getD 8) (o.seed.getD 1).toUInt64
    | .oracle f => do
      if let some e ← check io o then return .exit (← fail e)
      let c := o.config []
      let d : Hpl.Oracle.Opts := {}
      let oo : Hpl.Oracle.Opts := {
        cases := o.cases.getD d.cases, seed := (o.seed.getD 1).toUInt64, steps := o.steps.getD d.steps,
        json := o.json, plant := o.plant, typed := o.typed,
        mainArgs := o.oracleMain, only := o.only.toList, noRoots := o.noRoots, dump := o.dump.toList, dumpForm := o.dumpForm, dumpInput := o.dumpInput, types := o.types, castCheck := o.castCheck,
        threads := o.oracleThreads.getD d.threads, keyOnly := o.oracleKey, code := some Hpl.OracleKey.code.1, cfg := c,
        trace := o.oracleTrace, noBake := o.oracleNoBake, checkLog := o.checkLog, cacheDir := o.oracleCache, commit := o.checkCommit }
      let (rc, writes) ← Hpl.Oracle.run io lib f oo (o.setup.map System.FilePath.mk)
      return .exit rc writes

end Hpl.CheckCli
