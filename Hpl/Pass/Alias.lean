module

import Hpl.Front.CodeKit
public import Hpl.Front.IR.Decl
import Hpl.Pass.RCDefs

public section

namespace Hpl

open Std (HashMap)

def Decl.collapseAliases (d : Decl) (accept : Var → Place.TL → Var → Place.TL → Bool) : Decl := Id.run do
  let types := Thunk.mk fun _ => d.tlMap
  let ren := d.body.fold (fun (ren : HashMap Var Var) node => Id.run do
    let .let x t false (.var y) _ := node | return ren
    if y.cast.isSome then return ren
    let root := ren.getD y.var y.var
    let some src := types.get[root]? | return ren
    if !accept x t root src then return ren
    return ren.insert x root) {}
  if ren.isEmpty then return d
  let root := fun x => ren.getD x x
  let remap := fun (t : Place.TL) => { t with facts := t.facts.mapVars root }
  let body := d.body.map {
    vars := .uses root
    bind := fun x t ct e k => if ren.contains x then k else .let x (remap t) ct (Version.renameExpr ren e) k
    jp := fun j ps jc b k => .jp j (ps.map fun (x, t) => (x, remap t)) jc b k }
  return { d with body, shapes := d.shapes.map fun (x, sh) => (root x, sh) }

end Hpl
