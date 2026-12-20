module

import Leaner.Annot.Expect
meta import Hpl.Back.EmitC.Program
meta import Hpl.Pass.DeclFacts
meta import Lean.Data.Json

meta section

open Hpl

@[expect elab]
def boxed (name : Lean.Name) : Decl :=
  { name, formals := [{ x := 0, tl := .u64 }], ret := .internal
    body := .let 1 (.internal) false (.box .u64 0) (.ret 1) }

def tables (trace : Option (List String)) : Except String (List (String × List C.Expr)) := do
  let p := DeclFacts.program .lp64 { decls := [boxed `leftFn, boxed `rightFn] }
  let (u, _) ← EmitC.emitUnit (fun n => pure n.toString) (fun _ => false) p { prof := some [], trace }
  return u.types.filterMap fun
    | .item (.global _ _ n (some (.braces xs))) _ => some (n, xs)
    | _ => none

def event : C.Expr → Option String
  | .lit (.dec 0) => some "-"
  | .str s => do
    let j ← (Lean.Json.parse ("{" ++ s ++ "}")).toOption
    let site ← (j.getObjValAs? String "site").toOption
    let ev ← (j.getObjValAs? String "event").toOption
    return s!"{site} {ev}"
  | _ => none

#eval show IO Unit from do
  let plain ← IO.ofExcept (tables none)
  unless (plain.lookup "hpl_tr").isNone && (plain.lookup "hpl_tfl").isNone do
    throw (IO.userError "profile emitted trace tables")
  for (fns, extra) in [([], []), (["rightFn", "leftFn", "rightFn"],
      ["leftFn enter", "leftFn exit", "rightFn enter", "rightFn exit"])] do
    let traced ← IO.ofExcept (tables (some fns))
    for n in ["hpl_pt", "hpl_pnm"] do
      let some xs := plain.lookup n | throw (IO.userError s!"missing {n}")
      unless xs.length == 3 && traced.lookup n == some xs do throw (IO.userError s!"tracing changed {n}")
    let events := ["leftFn#0 alloc", "-", "-", "rightFn#0 alloc", "-", "-"] ++ extra ++ ["outside-hpl alloc", "-"]
    let flags := [2, 0, 0, 2, 0, 0] ++ List.replicate extra.length 1 ++ [2, 0]
    unless (traced.lookup "hpl_tr").bind (·.mapM event) == some events do throw (IO.userError "trace event order")
    unless traced.lookup "hpl_tfl" == some (flags.map fun k => .lit (.dec k)) do throw (IO.userError "trace flag order")
