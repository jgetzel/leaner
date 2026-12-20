module

public import Hpl.Base.Io
public import Hpl.Front.Import.Ask

public section

namespace Hpl.Driver

open Lean

def loadPrivate (io : Hpl.Io.Ctx) (env : Environment) (arts : NameMap ImportArtifacts := {}) : IO Environment := do
  unless env.header.isModule do return env
  let full := arts.toList.foldl (fun s (m, a) => s.insert m (Hpl.Io.privateArtifacts a)) ({} : NameMap ImportArtifacts)
  let e ← io.importModules env.header.imports (arts := full)
  return Import.privateEnvExt.setState env (some e)

end Hpl.Driver
