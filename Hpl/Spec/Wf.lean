module

public import Hpl.Front.IR.Decl

public section

set_option autoImplicit false

namespace Hpl.Pass

inductive Scoped : List Var → List (JoinId × Nat) → Code → Prop
  | let {ct vs js x t e k} : (∀ y ∈ Expr.vars e, y ∈ vs) → Scoped (x :: vs) js k → Scoped vs js (.let x t ct e k)
  | jp {vs js j ps jc b k} : Scoped (ps.map (·.1) ++ vs) ((j, ps.length) :: js) b → Scoped vs ((j, ps.length) :: js) k →
      Scoped vs js (.jp j ps jc b k)
  | jmp {vs js j xs} : (∀ y ∈ xs, y.var ∈ vs) → js.lookup j = some xs.length → Scoped vs js (.jmp j xs)
  | cases {vs js x alts dflt} : x.var ∈ vs → (∀ a ∈ alts, Scoped vs js a.2) → (∀ a ∈ dflt, Scoped vs js a) →
      Scoped vs js (.cases x alts dflt)
  | ret {vs js x} : x.var ∈ vs → Scoped vs js (.ret x)
  | unreachable {vs js} : Scoped vs js .unreachable
  | inc {vs js x n k} : x ∈ vs → Scoped vs js k → Scoped vs js (.inc x n k)
  | dec {vs js x k} : x ∈ vs → Scoped vs js k → Scoped vs js (.dec x k)

inductive Unshadowed : List JoinId → Code → Prop
  | «let» {J x t ct e k} : Unshadowed J k → Unshadowed J (.let x t ct e k)
  | jp {J j ps jc b k} : j ∉ J → Unshadowed (j :: J) b → Unshadowed (j :: J) k → Unshadowed J (.jp j ps jc b k)
  | cases {J y alts d} : (∀ a ∈ alts, Unshadowed J a.2) → (∀ a ∈ d, Unshadowed J a) → Unshadowed J (.cases y alts d)
  | jmp {J j ys} : Unshadowed J (.jmp j ys)
  | ret {J y} : Unshadowed J (.ret y)
  | unreachable {J} : Unshadowed J .unreachable
  | inc {J y n k} : Unshadowed J k → Unshadowed J (.inc y n k)
  | dec {J y k} : Unshadowed J k → Unshadowed J (.dec y k)

end Hpl.Pass

namespace Hpl.Wf

inductive Within : Code → Code → Prop
  | refl {c} : Within c c
  | «let» {x t ct e k c} : Within k c → Within (.let x t ct e k) c
  | jpb {j ps jc b k c} : Within b c → Within (.jp j ps jc b k) c
  | jpk {j ps jc b k c} : Within k c → Within (.jp j ps jc b k) c
  | alt {x alts d a c} : a ∈ alts → Within a.2 c → Within (.cases x alts d) c
  | dflt {x alts d c} : Within d c → Within (.cases x alts (some d)) c
  | inc {x n k c} : Within k c → Within (.inc x n k) c
  | dec {x k c} : Within k c → Within (.dec x k) c

structure DeclWellFormed (P : Program) (d : Decl) : Prop where
  scope : Pass.Scoped (d.params.map (·.1)) [] d.body
  distinct : ((Decl.binders d).map (·.1)).Nodup
  joins : Pass.Unshadowed [] d.body
  calls : ∀ x t ct g xs k, Within d.body (.let x t ct (.call g xs) k) →
    ∃ d', d' ∈ P.decls ∧ d'.name = g ∧ d'.params.length = xs.length

structure WellFormed (P : Program) : Prop where
  names : (P.decls.map (·.name)).Nodup
  decls : ∀ d, d ∈ P.decls → DeclWellFormed P d

structure Distinct (P : Program) : Prop where
  names : (P.decls.map (·.name)).Nodup
  params : ∀ d, d ∈ P.decls → (d.params.map (·.1)).Nodup

def Unnarrowed (P : Program) : Prop := ∀ d, d ∈ P.decls → d.bounds = []

end Hpl.Wf
