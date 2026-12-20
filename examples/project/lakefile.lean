import Lake
open Lake DSL System

package hello where
  moreLinkArgs := #["-Wl,--gc-sections"]
  enableArtifactCache := true
  restoreAllArtifacts := true

def leanerConfig : Lean.NameMap String :=
  [(`build, get_config? build), (`opt, get_config? opt), (`selfopt, get_config? selfopt), (`symbols, get_config? symbols),
   (`args, get_config? args), (`split, get_config? split), (`passcache, get_config? passcache), (`cc, get_config? cc), (`lto, get_config? lto),
   (`leanrt, get_config? leanrt), (`ld, get_config? ld), (`relr, get_config? relr), (`pie, get_config? pie), (`cflags, get_config? cflags)].foldl
    (fun m (k, v) => match v with | some v => m.insert k v | none => m) {}

require leaner from ".lake/leaner" with leanerConfig
module_data leanerO : FilePath

module_facet leanerArgs (mod : Module) : Option (Array String) := return .pure (match mod.name.getRoot with
  | `Main | `Hello => some #[]
  | _ => none)

lean_lib Hello where
  globs := #[.andSubmodules `Hello]
  nativeFacets := fun _ => #[(⟨Module.facetKind ++ `leanerO, FamilyOut.fam_eq⟩ : ModuleFacet FilePath)]

@[default_target]
lean_exe hello where
  root := `Main
  moreLinkArgs := #["@.lake/build/leaner-link.args", "-lraylib", "-lpq"]
  nativeFacets := fun _ => #[(⟨Module.facetKind ++ `leanerO, FamilyOut.fam_eq⟩ : ModuleFacet FilePath)]
