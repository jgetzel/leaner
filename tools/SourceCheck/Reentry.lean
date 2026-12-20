import SourceCheck.Env

open Lean Meta System

namespace SourceCheck.Reentry

partial def cheap (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData with
  | .bvar _ | .fvar _ | .lit _ | .const .. | .sort _ | .lam .. | .forallE .. => true
  | .proj _ _ s => cheap env s
  | .mvar _ | .letE .. | .mdata .. => false
  | e@(.app ..) =>
    e.getAppArgs.all (cheap env) &&
      match e.getAppFn with
      | .const c _ => (env.find? c).any fun ci => (ci matches .ctorInfo _) || (ci matches .inductInfo _)
      | _ => false

partial def lets (env : Environment) (e : Expr) (acc : Nat) : Option Nat :=
  match e.consumeMData with
  | .letE _ _ v b _ => lets env b (if cheap env v then acc else acc + 1)
  | .lam .. => if acc == 0 then none else some acc
  | _ => none

partial def binders (e : Expr) : Expr :=
  match e.consumeMData with
  | .lam _ _ b _ => binders b
  | e => e

def want (m : Name) : Bool :=
  inDirs m

def scan (env : Environment) (m : Name) : CoreM (Array (Name × String × Nat × Nat)) := do
  let mut out : Array (Name × String × Nat × Nat) := #[]
  for n in constsOf env m do
    if internal n then continue
    let some ci := env.find? n | continue
    unless ci matches .defnInfo _ do continue
    let some v := bodyOf env ci | continue
    let some k := lets env (binders v) 0 | continue
    let o ← owner n
    out := out.push (privateToUserName o, fileOf m, ← lineOf o, k)
  return out

def report (w : World) (o : Opts) : IO Report := do
  let envs ← w.roots o layout.treeRoots
  let (mods, missing) ← selected o envs want
  let mut occ : Array (Name × String × Nat × Nat) := #[]
  for (m, env) in mods do
    occ := occ ++ (← core env (scan env m))
  let mut bad := missing
  let mut seen : Std.HashSet String := {}
  for (name, f, line, k) in occ do
    let s := name.toString
    if seen.contains s then continue
    seen := seen.insert s
    bad := bad.push s!"{f}:{line}: {s} computes {k} let value(s) and then returns a function: Lean adds the function's parameter to {s}, so they run on every call; compute them at the caller, or return a structure"
  return { errors := bad, ok := s!"{mods.size} modules, no definition computes before returning a function" }

end SourceCheck.Reentry
