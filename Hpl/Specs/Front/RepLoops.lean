module

public import Hpl.Front.RepLoops

@[expose] public section

namespace Hpl.Rep

inductive Located (p : Program) : Block → Code → Prop
  | entry {d} : d ∈ p.decls → Located p (d.name, none) d.body
  | next {b x t ct e k} : Located p b (.let x t ct e k) → Located p b k
  | join {b : Block} {j ps ct body k} : Located p b (.jp j ps ct body k) → Located p (b.1, some j) body
  | cont {b j ps ct body k} : Located p b (.jp j ps ct body k) → Located p b k
  | alt {b x as df i c} : Located p b (.cases x as df) → (i, c) ∈ as → Located p b c
  | dflt {b x as c} : Located p b (.cases x as (some c)) → Located p b c
  | inc {b x n k} : Located p b (.inc x n k) → Located p b k
  | dec {b x k} : Located p b (.dec x k) → Located p b k

inductive Transfer (p : Program) : Block → Block → Prop
  | call {b x t ct g xs k} : Located p b (.let x t ct (.call g xs) k) → Transfer p b (g, none)
  | jump {b : Block} {j xs} : Located p b (.jmp j xs) → Transfer p b (b.1, some j)

inductive Flow (p : Program) : Block → Block → Prop
  | refl {b} : Flow p b b
  | step {b c d} : Transfer p b c → Flow p c d → Flow p b d

def RepLoopsSpec : Prop :=
  ∀ p : Program, (∀ d ∈ p.decls, (d.body.binders.map (·.1)).Nodup) → (p.decls.map (·.name)).Nodup →
    ∀ f x, ((loopReach p).getD (f, x) []).Nodup ∧
      ∀ b, b ∈ (loopReach p).getD (f, x) [] ↔
        (∃ d ∈ p.decls, Flow p (d.name, none) b) ∧ (∃ y, Transfer p b y ∧ Flow p y b) ∧
        ∃ j t ct e k, Flow p b (f, j) ∧ Located p (f, j) (.let x t ct e k)

def LoopSetsSpec : Prop :=
  ∀ p : Program, (∀ d ∈ p.decls, (d.body.binders.map (·.1)).Nodup) → (p.decls.map (·.name)).Nodup →
    ∀ f x, (((loopSets p).setOf[(f, x)]?).map (loopSets p).members).getD [] = (loopReach p).getD (f, x) []

end Hpl.Rep
