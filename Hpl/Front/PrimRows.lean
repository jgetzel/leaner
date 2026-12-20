import Lean
import Hpl.Front.PrimSym

open Lean Hpl

run_meta do
  let env ← getEnv
  let mut bad : Array String := #[]
  for r in Prim.externRows do
    let s := getExternNameFor env `c r.name
    if s != r.op.sym? then bad := bad.push s!"{r.name}: Lean's extern symbol {s}, the row's {r.op.sym?}"
  for r in Prim.definitionRows do
    if let some s := getExternNameFor env `c r.name then bad := bad.push s!"{r.name}: a definition row, but Lean's extern symbol is {s}"
  let intSyms := Prim.intRows.filterMap (·.op.sym?)
  let linOps := [Lin.arr, .sarr, .str].flatMap fun k => [PrimOp.markLinear k, .propagateMark k]
  let linSyms := linOps.filterMap fun op => op.sym?.map (·, op)
  for (n, _) in env.constants.toList do
    if let some s := getExternNameFor env `c n then
      if intSyms.contains s && !Prim.intRows.any (·.name == n) then bad := bad.push s!"{n}: extern {s} is an Int row's symbol, but {n} is no Int row"
      if let some op := linSyms.lookup s then
        if Prim.op? n != some op || Prim.opBySym? s != some op then bad := bad.push s!"{n}: linearity extern {s} does not match its primitive row"
  unless bad.isEmpty do throwError "prim rows disagree with Lean's externs:\n{"\n".intercalate bad.toList}"
