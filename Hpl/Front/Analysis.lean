module

public import Hpl.Front.IR
public import Gear.Fix
public import Hpl.Front.WalkP
open Gear

public section

namespace Hpl

open Std (HashMap)

def Code.recursiveJps (c : Code) : Std.HashSet JoinId :=
  let visit : Code.Visit (StateM (Std.HashSet JoinId)) (Lean.PersistentHashMap JoinId Unit) := {
    scope := { jpBody := fun active j _ _ => active.insert j () }
    pre := fun active c => do
      if let .jmp j _ := c then
        if active.contains j then modify (·.insert j)
      return true }
  (c.visitM visit {}).run {} |>.2

structure Analysis.Jp where
  j : JoinId
  ps : List (Var × Place.TL)
  ct : JpContract
  body : Code
  k : Code

abbrev Analysis.T (m : Type → Type) (J : Type) := StateT (HashMap JoinId J) m

abbrev Analysis.Run (m : Type → Type) (D J β : Type) := D → Option J → m (β × Option J)

structure Analysis (m : Type → Type) (D J β : Type) where
  node : D → Code → Code.F (Code × (D → m β)) → m β
  jump : D → JoinId → List Operand → Option J → m (Option J × β)
  jp : D → Analysis.Jp → Analysis.Run m D J β → Analysis.Run m D J β → m β

namespace Analysis

variable {m : Type → Type} [Monad m] {D J β X : Type} [MonadStateOf (HashMap JoinId J) m]

@[inline] def put (j : JoinId) (e : Option J) : m Unit :=
  modifyThe (HashMap JoinId J) fun t => match e with
    | some v => t.insert j v
    | none => t.erase j

@[inline] def entry (j : JoinId) : m (Option J) := return (← getThe (HashMap JoinId J))[j]?

@[specialize] def run (A : Analysis m D J β) (d : D) (c : Code) : m β :=
  Code.walkP (γ := m β) (fun d c fc => match fc with
    | .jp j ps ct (b0, b) (k0, k) => do
      let saved ← entry (J := J) j
      let within (g : D → m β) (d : D) (e : Option J) : m (β × Option J) := do
        put j e
        let r ← g d
        return (r, ← entry (J := J) j)
      let r ← A.jp d ⟨j, ps, ct, b0, k0⟩ (within k) (within b)
      put j saved
      return r
    | .jmp j xs => do
      let (e, r) ← A.jump d j xs (← entry (J := J) j)
      put j e
      return r
    | fc@(.let ..) | fc@(.cases ..) | fc@(.ret _) | fc@.unreachable | fc@(.inc ..) | fc@(.dec ..) =>
      A.node d c fc) d c

@[inline] def once (enter : D → Jp → β → Option J → m (Option D)) (node : D → Jp → β → Option β → m β) :
    D → Jp → Run m D J β → Run m D J β → m β := fun d p k b => do
  let (rk, e) ← k d none
  match ← enter d p rk e with
  | some db => node d p rk (some (← b db none).1)
  | none => node d p rk none

@[inline] def back (entry : Jp → β → J) : D → Jp → Run m D J β → Run m D J β → m β := fun d p k b => do
  let (rb, _) ← b d none
  return (← k d (some (entry p rb))).1

@[specialize] def fix (fuel : Nat) (fresh : Bool) (x0 : X) (start : X → Option J) (enter : X → m D)
    (next : X → Option J → m X) (same : X → X → Bool) (stuck : X → Option X) (b : Run m D J β) : m (Option (β × X)) := do
  let t0 ← getThe (HashMap JoinId J)
  let round (x : X) : m (β × Option J) := do
    if fresh then MonadStateOf.set t0
    b (← enter x) (start x)
  let rec loop : Nat → X → m (Option (β × X))
    | 0, x => match stuck x with
      | some x' => return some ((← round x').1, x')
      | none => pure none
    | n + 1, x => do
      let (r, e) ← round x
      let x' ← next x e
      if same x' x then return some (r, x) else loop n x'
  loop fuel x0

structure Demand where
  direct : List Var := []
  flows : List (Var × Var) := []

inductive Demand.Node where
  | param (f : Lean.Name) (i : Nat)
  | value (f : Lean.Name) (x : Var)
  deriving BEq, Hashable, ReflBEq, LawfulBEq

def demand (p : Program) (uses : Decl → Demand) (baseOf : Lean.Name → Lean.Name := id)
    (eligible : Place.TL → Bool := fun _ => true) (seed : Place.TL → Bool := fun _ => false) : Std.HashSet Demand.Node := Id.run do
  let edge (g : Graph Demand.Node) (x y : Demand.Node) := g.insert x (y :: g.getD x [])
  let mut g : Graph Demand.Node := {}
  let mut roots := []
  for d in p.decls do
    let f := baseOf d.name
    let localVar := Demand.Node.value d.name
    let u := uses d
    for x in u.direct do roots := localVar x :: roots
    for (x, y) in u.flows do g := edge g (localVar x) (localVar y)
    for ((x, t), i) in d.params.zipIdx do
      if eligible t then g := edge g (localVar x) (.param f i)
      if seed t then roots := .param f i :: roots
    for (callee, args) in d.body.calls do
      let callee := baseOf callee
      for (arg, i) in args.zipIdx do g := edge g (.param callee i) (localVar arg.var)
  return Graph.reach g roots

def Demand.positions (s : Std.HashSet Node) : Std.HashSet (Lean.Name × Nat) :=
  s.fold (init := {}) fun ps n => match n with
    | .param f i => ps.insert (f, i)
    | .value .. => ps

def called {R V : Type} (rs : List (Decl × R)) (calls : R → Array (Lean.Name × Nat × V)) : Std.HashSet Lean.Name :=
  rs.foldl (fun s (_, r) => (calls r).foldl (·.insert ·.1) s) {}

def atParam {R V : Type} (rs : List (Decl × R)) (calls : R → Array (Lean.Name × Nat × V)) (live : Decl → Bool) :
    HashMap (Lean.Name × Nat) (Array V) :=
  rs.foldl (fun m (d, r) => if live d then (calls r).foldl (fun m (g, j, v) => m.alter (g, j) fun
    | some a => some (a.push v)
    | none => some #[v]) m else m) {}

@[specialize] def interproc {σ V R : Type} (decls : List Decl) (walk : σ → Decl → R) (calls : R → Array (Lean.Name × Nat × V))
    (live : Std.HashSet Lean.Name → Decl → Bool) (step : σ → List (Decl × R) → HashMap (Lean.Name × Nat) (Array V) → σ)
    (measure : σ → Nat) : σ → σ :=
  Fix.shrink measure fun s =>
    let rs := decls.map fun d => (d, walk s d)
    step s rs (atParam rs calls (live (called rs calls)))

end Analysis

@[inline] def Analysis.eval {m : Type → Type} [Monad m] {D J β : Type} (A : Analysis (Analysis.T m J) D J β) (d : D) (c : Code) : m β :=
  (A.run d c).run' {}

end Hpl
