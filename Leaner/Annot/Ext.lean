module

public import Lean.Attributes
public import Leaner.Annot.ExpectClause

public section

namespace Leaner

open Lean

structure TagExt where
  ext : PersistentEnvExtension Name Name NameSet
  deriving Inhabited

def registerTagExt (ref : Name) (asyncMode : EnvExtension.AsyncMode := .mainOnly) : IO TagExt := do
  let ext : PersistentEnvExtension Name Name NameSet ← registerPersistentEnvExtension {
    name            := ref
    mkInitial       := pure {}
    addImportedFn   := fun _ _ => pure {}
    addEntryFn      := fun (s : NameSet) n => s.insert n
    exportEntriesFnEx := fun env es =>
      let all : Array Name := es.foldl (fun a e => a.push e) #[] |>.qsort Name.quickLt
      let exported := all.filter ((env.setExporting true).contains (skipRealize := false))
      { exported, server := exported, «private» := all }
    statsFn         := fun s => "tag attribute" ++ Format.line ++ "number of local entries: " ++ format s.size
    asyncMode       := asyncMode
    replay?         := some fun _ newState newConsts s =>
      newConsts.foldl (init := s) fun s c => if newState.contains c then s.insert c else s
  }
  return { ext }

namespace TagExt

def hasTag (t : TagExt) (env : Environment) (decl : Name) : Bool :=
  match env.getModuleIdxFor? decl with
  | some modIdx => (t.ext.getModuleEntries env modIdx).binSearchContains decl Name.quickLt
  | none        => (t.ext.getState (asyncDecl := decl) env).contains decl

def registerAttr (t : TagExt) (name : Name) (descr : String)
    (validate : Name → AttrM Unit := fun _ => pure ()) (ref : Name := by exact decl_name%)
    (applicationTime := AttributeApplicationTime.afterTypeChecking) : IO Unit :=
  registerBuiltinAttribute {
    ref, name, descr, applicationTime
    add := fun decl stx kind => do
      Attribute.Builtin.ensureNoArgs stx
      unless kind == AttributeKind.global do throwAttrMustBeGlobal name kind
      let env ← getEnv
      unless (env.getModuleIdxFor? decl).isNone do
        throwAttrDeclInImportedModule name decl
      unless t.ext.toEnvExtension.asyncMayModify env decl do
        throwAttrNotInAsyncCtx name decl env.asyncPrefix?
      validate decl
      modifyEnv fun env => t.ext.addEntry (asyncDecl := decl) env decl }

end TagExt

structure ParamExt (α : Type) where
  ext : PersistentEnvExtension (Name × α) (Name × α) (List Name × NameMap α)
  preserveOrder : Bool := false
  deriving Inhabited

def registerParamExt (ref : Name) (preserveOrder : Bool := false) : IO (ParamExt α) :=
  return { ext := ← registerParametricAttributeExt ref preserveOrder, preserveOrder }

namespace ParamExt

def getParam? [Inhabited α] (p : ParamExt α) (env : Environment) (decl : Name) : Option α :=
  ParametricAttribute.getParamFromExt? p.ext p.preserveOrder env decl

def registerAttr (p : ParamExt α) (impl : ParametricAttributeImpl α) : IO Unit :=
  discard <| registerParametricAttributeForExt { impl with preserveOrder := p.preserveOrder } p.ext

end ParamExt

initialize cLayoutAttr : TagExt ← registerTagExt `Leaner.cLayoutAttr
initialize unboxedAttr : TagExt ← registerTagExt `Leaner.unboxedAttr
initialize cCallbackAttr : ParamExt (Name × String × Nat) ← registerParamExt `Leaner.cCallbackAttr
initialize cFfiAttr : ParamExt Name ← registerParamExt `Leaner.cFfiAttr

end Leaner

initialize noAllocAttr : Leaner.TagExt ← Leaner.registerTagExt `noAllocAttr
initialize nonblockingAttr : Leaner.TagExt ← Leaner.registerTagExt `nonblockingAttr
initialize coldAttr : Leaner.TagExt ← Leaner.registerTagExt `coldAttr
initialize fusedAttr : Leaner.TagExt ← Leaner.registerTagExt `fusedAttr
initialize unlikelyAttr : Leaner.TagExt ← Leaner.registerTagExt `unlikelyAttr
initialize expectParam : Leaner.ParamExt (List ExpectClause) ← Leaner.registerParamExt `expectParam

end
