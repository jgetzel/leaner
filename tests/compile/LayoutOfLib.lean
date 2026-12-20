import Hpl.Front.Layout.Table

open Hpl Lean Elab Command

namespace LayoutOfLib

def orderText : Order → String
  | .lean => "lean"
  | .hpl => "hpl"
  | .c none => "c"
  | .c (some _) => "c_layout"

partial def tyText : Ty → String
  | .struct k r => s!"struct({k.render};{orderText r.order}{if r.planar then ";planar" else ""};{",".intercalate (r.fields.map fun f => tyText f.2)})"
  | .arr e => s!"arr({tyText e})"
  | .adt k => s!"cell({k.render})"
  | .sum k => s!"sum({k.render})"
  | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f64) | t@(.f32) | t@(.obj) | t@(.int) | t@(.u128) => t.show

def layText : Except String (Option Ty) → String
  | .ok none => "lean"
  | .ok (some t) => tyText t
  | .error e => s!"error({e.replace "\t" " " |>.replace "\n" " "})"

structure Q where
  s : String
  n : UInt64

structure W where
  q : Q
  m : UInt32

inductive Tree where
  | leaf (v : UInt64)
  | node (l r : Tree)

def keys : List Ty.Lean :=
  [.const ``Q, .const ``W, .const ``Tree, .app ``Array [] [.const ``Q], .app ``Option [] [.const ``Q], .app ``List [] [.const ``W]]

def render : CoreM String := do
  let (rs, tab) ← Layout.Table.ofKeys Target.host.layout ({ flags := Hpl.Options.LayoutPolicy.ofOptions {} } : Layout.Policy) keys
  let records := tab.adts.toList.map (fun (n, a) => s!"{n.render}: {a.byValue} {a.ctors.map fun c => c.fields.map fun f => tyText f.2}")
  return "; ".intercalate (rs.map layText ++ records.mergeSort)

run_cmd do
  let n ← liftCoreM render
  elabCommand (← `(def $(mkIdent `declared) : String := $(quote n)))

end LayoutOfLib
