module

public import Lean.Compiler.ExternAttr
import Leaner.Annot.Ext
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.ClosedTermCache
import Lean.Compiler.LCNF.SimpleGroundExpr
import Lean.Structure

open Leaner

public section

namespace Hpl.Import

open Lean Compiler.LCNF

structure NameAttrs where
  extern : Option ExternAttrData := none
  isExtern : Bool := false
  cffi : Option Name := none
  exportName : Option Name := none
  init : Bool := false
  implementedBy : Option Name := none
  unlikely : Bool := false
  noAlloc : Bool := false
  nonblocking : Bool := false
  cold : Bool := false
  fused : Bool := false
  unboxed : Bool := false
  cLayout : Bool := false
  isLocal : Bool := false
  closedTerm : Bool := false
  simpleGround : Bool := false
  isStructure : Bool := false
  runtime : Bool := false
  deriving Inhabited

def runtimeModule (m : Name) : Bool := [`Init, `Std, `Lean, `Lake, `Hpl, `HplRt, `LeanerPar, `LeanerSimd].contains m.getRoot

def NameAttrs.of (env : Environment) (n : Name) (isLocal : Bool) : NameAttrs :=
  { extern := getExternAttrData? env n, isExtern := Lean.isExtern env n, cffi := cFfiAttr.getParam? env n,
    exportName := getExportNameFor? env n, init := hasInitAttr env n, implementedBy := Compiler.getImplementedBy? env n,
    unlikely := unlikelyAttr.hasTag env n, noAlloc := noAllocAttr.hasTag env n, nonblocking := nonblockingAttr.hasTag env n,
    cold := coldAttr.hasTag env n, fused := fusedAttr.hasTag env n, unboxed := unboxedAttr.hasTag env n,
    cLayout := cLayoutAttr.hasTag env n, isLocal, closedTerm := isClosedTermName env n,
    simpleGround := isSimpleGroundDecl env n, isStructure := Lean.isStructure env n,
    runtime := ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?)).any runtimeModule }

end Hpl.Import
