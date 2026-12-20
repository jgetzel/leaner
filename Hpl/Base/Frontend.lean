module

public import Hpl.Base.Io
public import Lean.Elab.Frontend

public section

namespace Hpl.Io
open Lean

def pickModName (setup? : Option ModuleSetup) : Option Name := setup?.map (·.name)

private unsafe def enableInitializersImpl : IO Unit := enableInitializersExecution
@[implemented_by enableInitializersImpl] opaque enableInitializers : IO Unit

def Ctx.prepareFrontend (io : Ctx) (file : System.FilePath) (setup? : Option ModuleSetup) (fallbackName : Option Name := none) :
    IO (String × Name) := do
  let input ← io.readFile file
  enableInitializers
  let modName ← match pickModName setup?, fallbackName with
    | some n, _ => pure n
    | none, some n => try io.moduleNameOfFileName file catch _ => pure n
    | none, none => io.moduleNameOfFileName file
  return (input, modName)

def Ctx.withFrontend? {α : Type} (io : Ctx) (file : System.FilePath) (k : Name → Environment → CoreM α)
    (setup? : Option ModuleSetup := none) (options : Options := {}) (fallbackName : Option Name := none) :
    IO (Option α) := do
  let (input, modName) ← io.prepareFrontend file setup? fallbackName
  let some env ← io.withSearchPath (Elab.runFrontend input {} file.toString modName (setup? := setup?)) | return none
  io.checkImported env ((setup?.map (·.importArts)).getD {})
  try
    some <$> (k modName env).toIO' { fileName := file.toString, fileMap := default, maxHeartbeats := 0, options } { env }
  catch e =>
    IO.eprintln e
    return none

def Ctx.withFrontend (io : Ctx) (file : System.FilePath) (k : Name → Environment → CoreM UInt32)
    (setup? : Option ModuleSetup := none) (options : Options := {}) (fallbackName : Option Name := none) : IO UInt32 :=
  (·.getD 1) <$> io.withFrontend? file k setup? options fallbackName

end Hpl.Io
