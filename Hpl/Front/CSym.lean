module

public import Lean.Environment
import Lean.Compiler.ExportAttr
import Lean.Compiler.ModPkgExt
import Lean.Compiler.NameMangling

public section

namespace Hpl.CSym
open Lean

def stem (env priv : Environment) (n : Name) : String :=
  let owner := match n with
    | .str p "_boxed" => p
    | _ => n
  let pkg? := match env.getModuleIdxFor? owner with
    | some idx => env.getModulePackageByIdx? idx
    | none => match priv.getModuleIdxFor? owner with
      | some idx => priv.getModulePackageByIdx? idx
      | none => env.getModulePackage?
  n.mangle (mkPackageSymbolPrefix pkg?)

def symbolIn (env priv : Environment) (n : Name) : Except String String :=
  if n == `main then .ok "_lean_main" else
  match getExportNameFor? env n with
  | some (.str .anonymous s) => .ok s
  | some _ => .error s!"leaner: invalid export name for `{n}`"
  | none => .ok (stem env priv n)

def symbol (env : Environment) (n : Name) : Except String String := symbolIn env env n

def exports (env : Environment) : Std.HashMap String Name :=
  let ex := env.header.moduleNames.foldl (init := ({} : Std.HashMap String Name)) fun ex m => match env.getModuleIdx? m with
    | some i => (exportAttr.ext.getModuleEntries env i).foldl (fun ex (d, e) => ex.insert e.toString d) ex
    | none => ex
  (exportAttr.ext.getState env).2.foldl (fun ex d e => ex.insert e.toString d) ex

end Hpl.CSym