module

public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
import Hpl.Pass.Layout
import Hpl.Pass.Facts
public import Hpl.Front.CodeKit

public section

namespace Hpl.Unbox

open Std

private abbrev Conversions := HashMap Var (Ty.Lean × Conv × Operand)

private def cancelled (sameBox : Ty → Bool) (convs : Conversions) (dst : Ty.Lean) (outer : Conv) (y : Operand) : Option Operand := do
  let (mid, inner, z) ← convs[y.var]?
  let src ← Layout.inverseSource? sameBox outer dst inner mid z
  return y.subst fun _ => src

private def wordSizes (d : Decl) : HashSet Var := Id.run do
  let sizes := d.body.fold (fun (sizes : HashSet Var) n => Id.run do
    let sizes := if sizes.isEmpty then sizes else
      n.binderStep (fun s _ t => t.facts.inPlace.foldl (fun s p => s.erase p.2) s) sizes
    match n with
    | .let x t false (.op (.arr .size el) [a]) _ =>
      let sizes := sizes.erase a.var
      if t.key.isNat && t.lay == .obj && el.elemPlace.supports .usize then return sizes.insert x
      return sizes
    | .let _ t _ (.conv cv a) _ =>
      if sizes.contains a.var && a.cast.isNone && cv.kind t.key == .natSmall && cv.dst == .usize && t.lay == .usize then return sizes
    | _ => catchall% pure ()
    return if sizes.isEmpty then sizes else n.useStep HashSet.erase sizes) {}
  if sizes.isEmpty then return sizes
  return (Check.tabs d).foldl (fun s p => s.erase p.2) sizes

private def cancelGo (sameBox : Ty → Bool) (d : Decl) : Code × Array (Var × Ty) :=
  let sizes := wordSizes d
  Code.walk (fun (convs : Conversions) _ fc =>
    match fc with
    | .let x t ct e k =>
      match e with
      | .op (.arr .size el) args =>
        let r := k convs
        if sizes.contains x then
          let t := { Place.TL.natWord .usize with facts := { src := t.facts.src, name := t.facts.name } }
          (.let x t ct (.op (.arr .usize el) args) r.1, r.2)
        else (.let x t ct e r.1, r.2)
      | .conv outer y =>
        let source := if sizes.contains y.var then some y else cancelled sameBox convs t.key outer y
        match source with
        | some z =>
          let r := k convs
          (.let x t ct (.var z) r.1, #[(x, outer.src)] ++ r.2)
        | none =>
          let r := k (convs.insert x (t.key, outer, y))
          (.let x t ct e r.1, r.2)
      | _ => catchall% let r := k convs; (.let x t ct e r.1, r.2)
    | .jp j ps jc b k =>
      let rb := b convs
      let rk := k convs
      (.jp j ps jc rb.1 rk.1, rb.2 ++ rk.2)
    | .cases x alts d =>
      let ra := alts.map fun (i, a) => (i, a convs)
      let rd := d.map (· convs)
      (.cases x (ra.map fun (i, r) => (i, r.1)) (rd.map (·.1)), ra.foldl (fun l (_, r) => l ++ r.2) #[] ++ (rd.map (·.2)).getD #[])
    | .inc x m k => let r := k convs; (.inc x m r.1, r.2)
    | .dec x k => let r := k convs; (.dec x r.1, r.2)
    | .jmp j xs => (.jmp j xs, #[])
    | .ret x => (.ret x, #[])
    | .unreachable => (.unreachable, #[])) {} d.body

def cancelDecl (sameBox : Ty → Bool) (d : Decl) : Decl × Array String :=
  let (body, hits) := cancelGo sameBox d
  (if hits.isEmpty then d else { d with body }, hits.map fun (x, t) => s!"rebox\t{d.name}\tx_{x}\t{t.show}")

def reboxes (p : Program) : Program × Array String :=
  let adts := p.adtMap
  let shaped : Thunk (HashSet Ty.Key) := Ty.leanShaped adts
  let rs := p.decls.map (cancelDecl (fun t => Ty.sameBox adts shaped.get [] t))
  (p.withDecls (rs.map (·.1)), rs.foldl (fun log r => log ++ r.2) #[])

end Hpl.Unbox

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def rebox : Pass Unit Unit phU phU where
  name := "rebox"
  enabled c := !c.flags.off .rebox
  run _ _ p := do return (.out (← logged (Unbox.reboxes p)), ())

end Hpl.Pipeline.Passes
