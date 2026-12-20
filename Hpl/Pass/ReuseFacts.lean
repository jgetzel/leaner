module

import Hpl.Front.IRUtil
import Hpl.Pass.Reuse
import Hpl.Pass.RCTab
import Hpl.Pass.LayoutEnv
public import Hpl.Front.IR.Decl

public section

namespace Hpl.ReuseFacts

open Std (HashMap HashSet)

private def reuseSites (c : Code) : List (Var × Nat × Nat × Nat × Nat) := c.collect fun
  | .let _ _ _ (.reuse w c sz us ss _ _) _ => [(w, c, sz, us, ss)]
  | _ => []

private def heldOf (c : Code) : List (Var × Slot × Var) := c.collect fun
  | .let x _ _ e _ => (Reuse.cellFields x e).map fun (cell, s, z) => (z, s, cell)
  | _ => []

private def reuseFields (c : Code) : List (Var × Nat × Bool × List (Slot × Var)) := c.collect fun
  | .let _ _ _ (.reuse w c _ _ _ t fs) _ => [(w, c, t, fs.map fun (s, a) => (s, a.var))]
  | _ => []

private structure Cells where
  sites : List (Var × Nat × Nat × Nat × Nat)
  reads : List Var
  resets : List (Var × Var)
  held : List (Var × Slot × Var)
  fields : List (Var × Nat × Bool × List (Slot × Var))

private def Cells.of (c : Code) : Cells :=
  { sites := reuseSites c, reads := Layout.readsC c, resets := Reuse.resets c, held := heldOf c, fields := reuseFields c }

private def Cells.eager (k : Cells) (w : Var) : Option (Nat × Nat × Nat × Nat) := match k.sites.filter (·.1 == w) with
  | s :: rest => if rest.all (· == s) && k.reads.count w == rest.length + 1 then some s.2 else none
  | [] => none

private def Cells.inPlace (k : Cells) (w : Var) : List (Slot × Var) := match k.resets.lookup w with
  | some x => k.held.filterMap fun (y, s, x') => if x' == x then some (s, y) else none
  | none => []

private def Cells.keep (k : Cells) (w : Var) (ip : List (Slot × Var)) : Option (Nat × Nat × Nat × Nat) :=
  if ip.isEmpty then none else
  let rs := k.fields.filter (·.1 == w)
  if !rs.any (·.2.2.2.any ip.contains) then none else
  let tag := ((rs.find? (!·.2.2.1)).getD (rs.headD (w, 0, true, []))).2.1
  k.sites.find? (·.1 == w) |>.map fun (_, _, sz, us, ss) => (tag, sz, us, ss)

def mark (d : Decl) : Decl :=
  let k := Cells.of d.body
  let drops := Drop.typesOf d
  let pool : HashSet Var := HashSet.ofList (k.resets.filterMap fun (w, x) => if drops.contains x then some w else none)
  let cells : HashMap Var (Option (Nat × Nat × Nat × Nat) × List (Slot × Var) × Option (Nat × Nat × Nat × Nat)) :=
    k.resets.foldl (fun m (w, _) => if m.contains w then m else
      let ip := k.inPlace w
      m.insert w (k.eager w, ip, k.keep w ip)) {}
  d.mapFacts fun x f =>
    let (eager, ip, keep) := cells.getD x (none, [], none)
    { f with eager, pool := pool.contains x, inPlace := ip, keep }

end Hpl.ReuseFacts
