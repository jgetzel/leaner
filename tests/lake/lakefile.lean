import Lake
open Lake DSL System

package hplExample where
  moreLinkArgs := #["-Wl,--gc-sections"]
  enableArtifactCache := true
  restoreAllArtifacts := true

def leanerConfig : Lean.NameMap String :=
  [(`build, get_config? build), (`opt, get_config? opt), (`selfopt, get_config? selfopt), (`symbols, get_config? symbols),
   (`args, get_config? args), (`split, get_config? split), (`passcache, get_config? passcache), (`cc, get_config? cc), (`lto, get_config? lto),
   (`leanrt, get_config? leanrt), (`ld, get_config? ld), (`relr, get_config? relr), (`pie, get_config? pie), (`cflags, get_config? cflags),
   (`units, get_config? units)].foldl
    (fun m (k, v) => match v with | some v => m.insert k v | none => m) {}

require hpl from "../.." with leanerConfig
module_data leanerO : FilePath

def hplArgsOf : Lean.Name → Option (Array String)
  | `Scalar | `Helper => some #[]
  | `GlueLib | `GlueMain => some #[]
  | _ => none

module_facet leanerArgs (mod : Module) : Option (Array String) := return .pure (hplArgsOf mod.name)

lean_lib Helper where
  nativeFacets := fun _ => #[(⟨Module.facetKind ++ `leanerO, FamilyOut.fam_eq⟩ : ModuleFacet FilePath)]

@[default_target]
lean_exe scalar where
  root := `Scalar
  moreLinkArgs := #["@.lake/build/leaner-link.args"]
  nativeFacets := fun _ => #[(⟨Module.facetKind ++ `leanerO, FamilyOut.fam_eq⟩ : ModuleFacet FilePath)]

lean_exe ffilink where
  root := `FfiLink
  moreLinkArgs := #["@.lake/build/leaner-link.args"]

lean_lib GlueLib where
  nativeFacets := fun _ => #[(⟨Module.facetKind ++ `leanerO, FamilyOut.fam_eq⟩ : ModuleFacet FilePath)]

lean_exe gluemain where
  root := `GlueMain
  moreLinkArgs := #["@.lake/build/leaner-link.args"]
  nativeFacets := fun _ => #[(⟨Module.facetKind ++ `leanerO, FamilyOut.fam_eq⟩ : ModuleFacet FilePath)]
