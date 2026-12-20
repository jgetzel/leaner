module

public import Hpl.Sem.Lib
public import Hpl.Front.Import.Ty
public import Hpl.Front.Import.Monad
import Hpl.Front.Import.Code
import Lean.Compiler.InitAttr
import Hpl.Pass.Unique.Walk

public section

open Lean Compiler.LCNF Meta

namespace Hpl.Oracle
open Interp

def leanSide (lib : LibTable) (aux : Std.HashMap Name Decl) (exts : Std.HashMap Name ExtFn) (todo : List Name) (prims : Std.HashMap Name Prim)
    (raw : Std.HashMap Name RawPrim) (inp : Import.ImportIn) (t : Import.ImportTables) (closures : Bool := false) :
    CoreM (Std.HashMap Name Decl × Std.HashMap Name ExtFn × Std.HashMap Name Prim × Std.HashMap Name String × Import.ImportTables) := do
  let mut t := t
  let mut aux := aux
  let mut exts := exts
  let mut prims := prims
  let mut todo := todo
  let mut seen : NameSet := {}
  let mut fails : Std.HashMap Name String := {}
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || aux.contains n || prims.contains n || raw.contains n then continue
    seen := seen.insert n
    if hasInitAttr (← getEnv) n then
      fails := fails.insert n "filled by an [init] declaration"
      continue
    let mut sized : Option Prim := none
    if let some e := exts[n]? then
      if let some (p, big) := lib.prim n e.params.length then
        if big then sized := some p
        else
          prims := prims.insert n p
          continue
    let some md ← Import.monoDecl? n
      | if let some p := sized then prims := prims.insert n p
        continue
    let (r, t') ← Import.importDeclE inp t md
    t := t'
    match r with
    | .ok (d, callees, es) =>
      aux := aux.insert n d
      todo := callees.toList ++ todo
      if closures then
        todo := (Unique.nodes 1 d.body).foldl (fun t (_, c) => match c with | .let _ _ _ (.pap g _ _ _) _ => g :: t | _ => t) todo
      for e in es do
        unless exts.contains e.name do
          exts := exts.insert e.name e
          todo := e.name :: todo
    | .error ex =>
      if let some p := sized then prims := prims.insert n p
      else
        let why := ((← ex.toMessageData.toString).take 200).toString
        fails := fails.insert n why
  return (aux, exts, prims, fails, t)

structure Reference where
  aux : Std.HashMap Name Decl := {}
  exts : Std.HashMap Name ExtFn := {}
  prims : Std.HashMap Name Prim := {}
  hid : Array Name := #[]
  hidAux : Std.HashMap Name Decl := {}
  hidPrims : Std.HashMap Name Prim := {}

end Hpl.Oracle
