module

public import Hpl.Pass.Narrow.Range
public import Gear.Fix
open Gear

public section

namespace Hpl.Narrow

def NarrowRangeSpec : Prop :=
  ∀ (bits : Nat) (p : Program) (cols : Bool), (summaries bits p cols).1.isEmpty = true ∨ ∀ d ∈ p.decls, ((summaries bits p cols).1[d.name]?).isSome = true

def roundSummaries (bits : Nat) (p : Program) : Option (Std.HashMap Lean.Name Sum) :=
  let natPos := natPosOf p
  let round (sums : Std.HashMap Lean.Name Sum) : Fix.Step (Std.HashMap Lean.Name Sum) :=
    let (sums', changed) := p.decls.foldl (init := (sums, false)) fun (sums, changed) d =>
      let new := declSum bits natPos sums d
      if new != sums[d.name]?.getD .top then (sums.insert d.name new, true) else (sums, changed)
    Fix.Step.ofChanged sums' changed
  match Fix.iterate round (4 * p.decls.length + 4) (p.decls.foldl (init := {}) fun m d => m.insert d.name Sum.top) with
  | .converged sums => some sums
  | .fuelOut _ => none

def NarrowSummariesSpec : Prop :=
  ∀ (bits : Nat) (p : Program) (cols : Bool) (sums : Std.HashMap Lean.Name Sum), roundSummaries bits p = some sums →
    ∀ f : Lean.Name, (summaries bits p cols).1[f]? = sums[f]?

def Ctx.ClInv (c : Ctx) : Prop :=
  (∀ w y, ((c.rel[w]?.getD []).any (·.1 == y)) = true → (c.into.getD y []).contains w = true) ∧
  (∀ x u, c.cl[x]? = some u → u.get = ubsIn c.rel [(x, 0)])

def NarrowClosureSpec : Prop :=
  (∀ (bits : Nat) (rel : Std.HashMap Var (List (Var × Int))), Ctx.ClInv { bits, rel, into := intoOf rel, cl := clOf rel }) ∧
  (∀ (c : Ctx) x y d, c.ClInv → (c.addRel x y d).ClInv) ∧
  (∀ (c : Ctx) x l, c.ClInv → (c.putRel x l).ClInv) ∧
  (∀ a b : Ctx, a.ClInv → (a.meet b).ClInv) ∧
  (∀ (c : Ctx) seed, c.ClInv → c.ubs seed = ubsIn c.rel seed)

end Hpl.Narrow
