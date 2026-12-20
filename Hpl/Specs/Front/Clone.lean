module

public import Hpl.Front.Import.Clone

@[expose] public section

namespace Hpl.Import

def CloneSpec : Prop :=
  (∀ (clos : Clos) (nulsOf : Nuls) (d : Hpl.Decl) (ws : Std.HashMap Var Ty) (x : Var) (t : Ty) (e : Lean.Expr) (strict inferred : Bool),
    argFits clos nulsOf d ws {} (some (t, e)) x strict inferred = true →
      (t = .obj → ((clos.getD d.name {})[x]? == some e) = true ∧ (e.isForall = false → ws.contains x = false)) ∧ (t ≠ .obj → (ws[x]? == some t) = true)) ∧
  (∀ (s : CloneSt) (clos : Clos) (nulsOf : Nuls) (d : Hpl.Decl) (ws : Std.HashMap Var Ty) (g : Lean.Name) (xs : List Var) (a : Inst) (n : Lean.Name),
    copyFor s clos nulsOf d ws {} g xs = some (some a, n) →
      ∀ (i : Nat) (x : Var) (t : Ty) (e : Lean.Expr), a[i]? = some (some (t, e)) → xs[i]? = some x →
        (t = .obj → ((clos.getD d.name {})[x]? == some e) = true ∧ (e.isForall = false → ws.contains x = false)) ∧ (t ≠ .obj → (ws[x]? == some t) = true))

def TagResultSpec : Prop :=
  ∀ targets imports d p, TagResult.plan targets imports d = some p →
    ∀ (xs : Std.HashSet Var) (tags : Std.HashMap Lean.Name Lean.Name),
    (∀ x ∈ xs, x ∉ p.uses.full) → (∀ g ∈ p.dependencies xs, g ∈ tags) →
    let q := p.rewrite tags xs
    q.params = d.params ∧
    q.body.binders = p.decl.body.binders.map (fun (x, t) => (x, if xs.contains x then .u64 else t)) ∧
    (∀ x t ct e k, Code.let x t ct e k ∈ p.decl.body.nodes → x ∈ xs →
      ct = false ∧ t.lay = .obj ∧
      ∃ k', match e with
        | .ctor i .. => Code.let x .u64 false (.lit (.int .u64 i)) k' ∈ q.body.nodes
        | .var a => a.cast = none ∧ Code.let x .u64 false (.var a) k' ∈ q.body.nodes
        | .call _ args | .prim _ args =>
          ∃ g h, p.uses.calls[x]? = some g ∧ tags[g]? = some h ∧ Code.let x .u64 false (.call h args) k' ∈ q.body.nodes
        | _ => catchall% False) ∧
    (∀ x t ct e k, Code.let x t ct e k ∈ p.decl.body.nodes →
      (∀ a, e ≠ .var a) → ∀ v ∈ e.vars, v ∉ xs)

end Hpl.Import
