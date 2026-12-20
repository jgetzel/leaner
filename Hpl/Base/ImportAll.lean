module

public meta import Lean.Elab.Command
import Lean.Exception

public meta section

namespace Hpl.ImportAll
open Lean Elab Command

syntax (name := checkImportAll) "hpl_check_import_all" (ppSpace ident)+ : command

@[command_elab checkImportAll] def elabCheckImportAll : CommandElab := fun stx => do
  let roots := stx[1].getArgs.map (·.getId)
  let env ← getEnv
  let missing := env.header.modules.filter fun m => roots.any (·.isPrefixOf m.module) && !m.importAll
  unless missing.isEmpty do
    throwError "leaner: this module reads the private and IR view of every module of its closure under {roots.toList}; these are not imported at the `import all` level (directly or through a chain of `import all`); add to its header, or to the module it imports with `import all`:\n{"\n".intercalate (missing.toList.map (s!"import all {·.module}"))}"

end Hpl.ImportAll
