import Leaner.Annot.Expect
import Lean.Data.Options
@[expect run, flags "--runtime" "lean",
  exec,
  c "^lean_initialize\\(\\);$",
  mutant "lean_initialize\\((void)?\\);$" with "lean_initialize_runtime_module();"]
def main : IO Unit := do
  let ds ← Lean.getOptionDecls
  IO.println s!"options {ds.size} {ds.contains `maxRecDepth}"
