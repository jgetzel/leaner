import Leaner.Annot.Expect
import Hpl.Driver.RepReport
import Hpl.Front.Import.Layout
import Hpl.Front.Import.Monad

open Hpl Hpl.Import

namespace RepOwner

mutual
inductive Branch where
  | mk (next : Twig) (ids : Array UInt64) (nested : Option (Branch × UInt32))
inductive Twig where
  | leaf (bytes : Array UInt8)
  | node (branches : Array Branch)
end

inductive Link where
  | nil
  | cons (items : Array UInt64) (next : Link) (more : Array Link)

@[expect elab]
def branch := Ty.Lean.const ``Branch
def twig := Ty.Lean.const ``Twig
def link := Ty.Lean.const ``Link
def nested := Ty.Lean.app ``Option [] [.app ``Prod [] [branch, .const ``UInt32]]
def keys := [Ty.Lean.app ``Array [] [branch], twig, branch, nested, link]

def replay (i : Layout.Inputs) (f : Layout.Facts) (ks : List Ty.Lean) (memo : Bool) :
    Lean.CoreM (Std.HashMap Ty.Lean RepReport.Decision × RepReport.Adts) := do
  let mut s : Layout.State := { memo := if memo then some {} else none }
  let mut rows := {}
  for k in ks do
    let (.ok t, next) := Layout.rep i f s k | throwError "missing decision for {k.render}"
    s := next
    rows := Std.HashMap.insert rows k (some t, s.adts)
  return (rows, s.adts)

#eval show Lean.CoreM Unit from do
  let i := (ImportCx.ofEnv {} (← Lean.getEnv)).layout
  let (_, f) ← Layout.repAll i {} keys
  let (expected, records) ← replay i f keys true
  let some a := records[Ty.Key.lean branch]? | throwError "missing Branch"
  let some b := records[Ty.Key.lean twig]? | throwError "missing Twig"
  let some c := records[Ty.Key.lean link]? | throwError "missing Link"
  unless c.fieldTys == [.arr .u64, .adt (.lean link), .arr (.adt (.lean link))] do
    throwError "lost direct recursion {repr c}"
  unless (RepReport.ownerRows [a, b, c] records).isEmpty do throwError "unexpected owner mismatch"
  let changed := { a with deep := !a.deep }
  unless (RepReport.ownerRows [changed, b, c] records).map (·.ty) == [branch.render] do
    throwError "missing owner mismatch"
  for memo in [false, true] do
    for k in keys do
      for ks in [[k], k :: keys.reverse, keys ++ [k]] do
        let (rows, adts) ← replay i f ks memo
        let issues := (RepReport.orderRows ks expected rows).drop 1
        unless issues.isEmpty do throwError "order changed {issues.map RepReport.Row.line}"
        for (n, r) in adts do
          unless records[n]?.any (AdtInfo.identical r) do throwError "inconsistent owner {n.render}"

end RepOwner
