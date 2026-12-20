import Leaner.Annot.Expect
import Lean.Expr
open Lean in
@[expect run, flags "--runtime" "lean",
  exec,
  c "^lean_initialize\\(\\);$"]
def main : IO Unit := do
  let e := (mkApp (mkConst `f) (mkBVar 0)).instantiate1 (mkNatLit 3)
  IO.println s!"{e.isApp} {e.appArg!.isLit} {e.hasLooseBVars}"
