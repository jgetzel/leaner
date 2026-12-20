import Leaner.Annot.Expect
import tests.compile.LayoutOfLib

open Hpl

namespace LayoutOfUse

@[expect elab, libflags "--runtime" "lean"]
def keys := LayoutOfLib.keys

#eval show Lean.CoreM Unit from do
  let n ← LayoutOfLib.render
  unless n == LayoutOfLib.declared do
    throwError "layoutOf in the importing module differs from the declaring module's:\n{n}\n{LayoutOfLib.declared}"

end LayoutOfUse
