module

public import Hpl.Driver.Driver.Run
public import Hpl.Driver.TrustSurface
public import Hpl.Driver.ProfileTool
public import Hpl.Base.Platform
public import Hpl.Driver.PassRun
open Gear

public section

namespace Hpl.Cli
open Hpl.Options

def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"leaner: {msg}"
  return 2

def check (io : Hpl.Io.Ctx) (o : Opts) : IO (Option String) := do
  if let some p := o.platform then
    if let .error e ← Hpl.Platform.find? io p then return some s!"--platform: {e}"
  return none

def run (io : Hpl.Io.Ctx) (toolRead : Hpl.Io.ToolRead) (lib : LibTable) (o : Opts) : HplCmd → IO Hpl.Driver.Outcome
    | .compile => do
      if let some e ← check io o then return .exit (← fail e)
      Hpl.Driver.run io toolRead lib o
    | .trustSurface f => .exit <$> Hpl.TrustSurface.run io f o.json
    | .cHeader f => Hpl.Driver.cHeader io o f (o.cHeader.getD "")
    | .checkHeader f => .exit <$> Hpl.Driver.checkHeader io toolRead o f o.checkHeaders.toList o.cflags.toList o.json
    | .top f => .exit <$> Hpl.ProfileTool.top io f (o.top.getD 0) o.json
    | .cliffs a b => .exit <$> Hpl.ProfileTool.cliffs io a b o.top o.json
    | .traceExport f => .exit <$> Hpl.ProfileTool.traceExport io f
    | .profileDiff a b => .exit <$> Hpl.ProfileTool.diff io a b o.json
    | .pass ps f => do
      let (rc, writes) ← Hpl.PassRun.main io.readFile lib ps f o.out o.disabled.toList o.exp.toList
      return .exit rc writes

end Hpl.Cli
