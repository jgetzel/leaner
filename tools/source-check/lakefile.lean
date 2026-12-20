import Lake
open Lake DSL

package sourceCheck where
  packagesDir := "../../../.hpl-proof-packages-v4.37.0-rc2"
  buildDir := "../../.lake/source-check"

require batteries from git "https://github.com/leanprover-community/batteries" @ "87486d547af639cb39c01f0d2f8025aa47d7dde1"

lean_lib SourceCheck where
  srcDir := ".."

@[default_target]
lean_exe «source-check» where
  root := `SourceCheck
  srcDir := ".."
  supportInterpreter := true
