module

import Leaner.Annot.Ext
public import Hpl.Base.Frontend
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Elab.Frontend
import Gear.Dedup

open Leaner
open Gear (dedup)

public section

open Lean

namespace Hpl.TrustSurface

private structure Rec where
  kind : String
  decl : String
  file : String
  line : Nat
  detail : String

private def libRoots : List String := ["Init", "Std", "Lean", "Hpl", "Lake"]

private def mentions (p : Name → Bool) (e : Expr) : List String :=
  (dedup (e.foldConsts ([] : List String) fun c acc => if p c then c.toString :: acc else acc)).mergeSort (· < ·)

private def ptrTypes : List Name := [`Leaner.CPtr, `Leaner.UnsafePtr, `Leaner.CRef, `Leaner.COut, `Leaner.CFn]

private def isPtrConst (c : Name) : Bool := ptrTypes.any (· == c) || (`Leaner.CPtr).isPrefixOf c

private def shortDetail (s : List String) : String := ",".intercalate (s.map fun x => (x.dropPrefix "Hpl.").toString)

private def valueOf? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

private def underType (env : Environment) : Name → Bool
  | .anonymous => false
  | n@(.str p _) | n@(.num p _) => (match env.find? n with | some (.inductInfo _) => true | _ => false) || underType env p

private def isUnsafeRec (n : Name) : Bool := match n with | .str _ "_unsafe_rec" => true | _ => false

private def sigDetail (ty : Expr) : String :=
  let ts := mentions (fun c => c == `Leaner.CRef || c == `Leaner.COut || c == `Leaner.UnsafePtr || c == `Leaner.CPtr || c == `Leaner.CFn) ty
  if ts.isEmpty then "" else s!" ptr={shortDetail ts}"

private def collect (file : System.FilePath) (env : Environment) : CoreM (Array Rec × Array (String × Nat × Nat × Nat)) := do
  let mut recs : Array Rec := #[]
  let mut libs : Array (String × Nat × Nat × Nat) := #[]
  let bump (libs : Array (String × Nat × Nat × Nat)) (r : String) (u i x : Nat) : Array (String × Nat × Nat × Nat) :=
    match libs.findIdx? (·.1 == r) with
    | some k => libs.modify k fun (a, b, c, d) => (a, b + u, c + i, d + x)
    | none => libs.push (r, u, i, x)
  let all := env.constants.fold (fun a n ci => a.push (n, ci)) #[]
  for (n, ci) in all.qsort (fun a b => a.1.toString < b.1.toString) do
    let modName? := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let root := match modName? with | some m => m.getRoot.toString | none => ""
    let isLib := libRoots.contains root
    let un := (privateToUserName? n).getD n
    let internal := un.isInternalDetail || isUnsafeRec n
    let unsafeD := ci.isUnsafe && !internal
    let impl := (Compiler.getImplementedBy? env n).filter fun t => !isUnsafeRec t
    let ext := isExtern env n
    if isLib then
      if !internal then
        let u := if unsafeD then 1 else 0
        let i := if impl.isSome then 1 else 0
        let x := if ext then 1 else 0
        if u + i + x > 0 then libs := bump libs root u i x
      continue
    if internal && !(cLayoutAttr.hasTag env n) then continue
    if underType env n.getPrefix then continue
    let fileOf := match modName? with
      | some m => (m.toString.replace "." "/") ++ ".lean"
      | none => file.toString
    let line := ((← findDeclarationRanges? n).map (·.range.pos.line)).getD 0
    let mut adds : Array (String × String) := #[]
    let c_ffi := cFfiAttr.getParam? env n
    if let some sym := c_ffi then adds := adds.push ("c_ffi", s!"sym={sym} header=unchecked{sigDetail ci.type}")
    if cLayoutAttr.hasTag env n then
      let nf := match ci with | .inductInfo v => (match env.find? v.ctors.head! with | some (.ctorInfo c) => c.numFields | _ => 0) | _ => 0
      let cp := match ci with
        | .inductInfo v => (match env.find? v.ctors.head! with | some c => mentions isPtrConst c.type | _ => [])
        | _ => []
      adds := adds.push ("c_layout", s!"fields={nf} layout=asserted-in-c{if cp.isEmpty then "" else s!" ptr={shortDetail cp}"}")
    if let some (sym, sig, k) := cCallbackAttr.getParam? env n then
      let ports := mentions (fun c => c == `Leaner.shared || c == `Leaner.Ring) ci.type
      adds := adds.push ("c_callback", s!"sym={sym}{if sig.isEmpty then "" else s!" sig=\"{sig}\" frames_per={k}"} nonblocking={nonblockingAttr.hasTag env n}{if ports.isEmpty then "" else s!" ports={shortDetail ports}"}")
    if nonblockingAttr.hasTag env n then adds := adds.push ("nonblocking", s!"checked-on-final-ir callback={(cCallbackAttr.getParam? env n).isSome}")
    if coldAttr.hasTag env n then adds := adds.push ("cold", "calls-from-no_alloc-regions-excluded-from-promise")
    if unlikelyAttr.hasTag env n then adds := adds.push ("unlikely", "identity-checked calls-emitted-as-argument cases-hinted")
    if let some v := valueOf? ci then
      let k := (v.foldConsts 0 fun c a => if c == `Leaner.assume_no_alloc then a + 1 else a)
      if k > 0 then adds := adds.push ("assume_no_alloc", s!"uses={k}")
      if c_ffi.isNone then
        let ms := (dedup (mentions isPtrConst ci.type ++ mentions isPtrConst v)).mergeSort (· < ·)
        if !ms.isEmpty then adds := adds.push ("ptr", s!"mentions={shortDetail ms}")
    else if c_ffi.isNone && (match ci with | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ | .thmInfo _ => false | _ => true) then
      let ms := mentions isPtrConst ci.type
      if !ms.isEmpty then adds := adds.push ("ptr", s!"mentions={shortDetail ms}")
    if unsafeD then adds := adds.push ("unsafe", "lean-unsafe-declaration")
    if let some t := impl then adds := adds.push ("implemented_by", s!"target={t}")
    if ext && c_ffi.isNone then
      let g := match getExternAttrData? env n with
        | some d => (d.entries.filterMap fun (e : ExternEntry) => match e with | .standard _ s => some s | .inline _ s => some s | _ => none).headD ""
        | none => ""
      adds := adds.push ("extern", s!"symbol={g}")
    for (kind, detail) in adds do
      recs := recs.push { kind, decl := un.toString, file := fileOf, line, detail }
  return (recs.qsort fun a b => a.kind < b.kind || (a.kind == b.kind && (a.file < b.file || (a.file == b.file && (a.line < b.line || (a.line == b.line && a.decl < b.decl))))), libs)

private def report (file : System.FilePath) (json : Bool) (env : Environment) : CoreM UInt32 := do
  let (recs, libs) ← collect file env
  for r in recs do
    if json then
      IO.println (Json.mkObj [("kind", r.kind), ("declaration", r.decl), ("file", r.file), ("line", (r.line : Nat)), ("detail", r.detail)]).compress
    else IO.println s!"{r.kind}\t{r.decl}\t{r.file}:{r.line}\t{r.detail}"
  for (r, u, i, x) in libs.qsort (·.1 < ·.1) do
    IO.eprintln s!"library\t{r}\t-\tunsafe={u} implemented_by={i} extern={x} (counted, not listed)"
  return 0

def run (io : Hpl.Io.Ctx) (file : System.FilePath) (json : Bool) : IO UInt32 :=
  io.withFrontend file (fallbackName := `TrustSurface) fun _ env => report file json env

end Hpl.TrustSurface
