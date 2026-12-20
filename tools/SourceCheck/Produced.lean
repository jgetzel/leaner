import SourceCheck.Env

open Lean Meta System

namespace SourceCheck.Produced

def field (s : Name) (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .proj `Hpl.Place.TL i x => if (i == 1 && s == `lay) || (i == 3 && s == `want) then some x.consumeMData else none
  | e => if e.isAppOfArity (`Hpl.Place.TL ++ s) 1 || (s == `want && (e.isAppOfArity `Hpl.Place.TL.hint 1 || e.isAppOfArity `Hpl.Place.TL.annotation 1)) then some e.appArg!.consumeMData else none

def relaid (fields : Nat) (e : Expr) : Bool :=
  e.isAppOfArity `Hpl.Place.TL.mk fields &&
    match field `want (e.getArg! 3) with
    | some s => field `lay (e.getArg! 1) != some s
    | none => false

def helpers : List Name := [`Hpl.Place.TL.relay, `Hpl.Place.TL.produced]

def want (m : Name) : Bool :=
  inDirs m

def scan (env : Environment) (m : Name) : CoreM (Array (Name × String × Nat × String)) := do
  unless env.contains `Hpl.Place.TL do return #[]
  let mut out := #[]
  let fields := (getStructureFields env `Hpl.Place.TL).size
  for n in constsOf env m do
    if helpers.contains n then continue
    let some ci := env.find? n | continue
    unless ci matches .defnInfo _ do continue
    let some v := bodyOf env ci | continue
    unless (v.find? (relaid fields)).isSome do continue
    let o ← owner n
    if helpers.contains o then continue
    out := out.push (privateToUserName o, fileOf m, ← lineOf o, "builds a Place.TL with another layout that keeps its source's want: a binder for a produced value takes TL.produced (no want); the same value re-laid takes TL.relay")
  return out

def report (w : World) (o : Opts) : IO Report := do
  let envs ← w.roots o layout.treeRoots
  let (mods, missing) ← selected o envs want
  let mut occ := #[]
  for (m, env) in mods do
    occ := occ ++ (← core env (scan env m))
  let mut bad := missing
  let mut seen : Std.HashSet String := {}
  for (name, f, line, msg) in occ do
    let s := s!"{f}:{line}: {name} {msg}"
    if seen.contains s then continue
    seen := seen.insert s
    bad := bad.push s
  return { errors := bad, ok := s!"{mods.size} modules, every Place.TL layout change goes through TL.produced or TL.relay" }

end SourceCheck.Produced
