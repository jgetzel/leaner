import SourceCheck.Env

open Lean System

namespace SourceCheck.Libs

def banned (pkgs : List Name) (m : Name) : Bool := !pkgs.contains m.getRoot
def importsIn (src : String) : List Name :=
  (src.splitOn "\n").filterMap fun l =>
    let l := ((l.dropPrefix? "public ").map (·.toString)).getD l
    let l := ((l.dropPrefix? "meta ").map (·.toString)).getD l
    (l.dropPrefix? "import ").map fun r =>
      let r := r.toString.trimAscii.toString
      ((r.dropPrefix? "all ").map (·.toString.trimAscii.toString)).getD r |>.toName

def report (_ : World) (o : Opts) : IO Report := do
  let pkgs := if (o.all "--pkg").isEmpty then layout.compilerPkgs else (o.all "--pkg").toList.map String.toName
  let files ← if o.scoped then
      pure ((o.only.filter fun m => pkgs.contains m.getRoot).map fileOf)
    else if (o.all "--file").isEmpty then
      pure (((← treeModules).filter fun m => pkgs.contains m.getRoot).map fileOf)
    else pure (o.all "--file")
  let mut errors : Array String := #[]
  for f in files do
    for i in importsIn (← IO.FS.readFile f) do
      if banned pkgs i then
        errors := errors.push s!"{f}: imports {i}, outside the compiler's packages ({", ".intercalate (pkgs.map toString)})"
  return { errors, ok := s!"{files.size} compiler files import only {", ".intercalate (pkgs.map toString)}" }

end SourceCheck.Libs
