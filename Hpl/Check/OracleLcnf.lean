module

public import Hpl.Sem.Interp

public import Lean.Compiler.LCNF.ToImpureType
import Lean.Compiler.LCNF.MonoTypes

import Lean.Compiler.LCNF.PhaseExt

import Hpl.Front.LeanWf
import Gear.Fix
open Gear

public section

open Lean Compiler.LCNF Meta

namespace Hpl.Oracle
open Interp

def monoParams (n : Name) : CoreM (Option (List (Lean.Expr × Option Lean.Expr))) := do
  let some d ← getMonoDecl? n | return none
  let bs ← match ← getBaseDecl? n with
    | some b => pure (if b.params.size == d.params.size then b.params.toList.map (some ·.type) else d.params.toList.map fun _ => none)
    | none => pure (d.params.toList.map fun _ => none)
  return some ((d.params.toList.zip bs).filter (·.1.type != .const ``lcVoid []) |>.map fun (p, b) => (p.type, b))

def callArgTypes (target : Name) (c : Compiler.LCNF.Code .pure) (env : Std.HashMap FVarId Lean.Expr)
    (acc : Array (Array (Option Lean.Expr))) : Array (Array (Option Lean.Expr)) :=
  let withParams (ps : Array (Compiler.LCNF.Param .pure)) := ps.foldl (fun e p => e.insert p.fvarId p.type) env
  match c with
  | .let decl k =>
    let acc := match decl.value with
      | .const n _ args =>
        if n == target then
          acc.push (args.map fun
            | .fvar x => (env.get? x).filter fun t => !(t.isConstOf ``lcAny || t.isConstOf ``lcErased)
            | _ => none)
        else acc
      | _ => acc
    callArgTypes target k (env.insert decl.fvarId decl.type) acc
  | .fun decl k | .jp decl k =>
    let acc := callArgTypes target decl.value (withParams decl.params) acc
    callArgTypes target k env acc
  | .cases cs => cs.alts.attach.foldl (fun acc ⟨a, ha⟩ => match a, ha with
      | .alt _ ps k, _ => callArgTypes target k (withParams ps) acc
      | .default k, _ => callArgTypes target k env acc) acc
  | _ => acc

def callerTypes (names : List Name) (n : Name) : CoreM (Array (Array Lean.Expr)) := do
  let some d ← getMonoDecl? n | return #[]
  let kept := (List.range d.params.size).filter fun i => d.params[i]!.type != .const ``lcVoid []
  let mut out := Array.replicate kept.length (#[] : Array Lean.Expr)
  for m in names do
    if m == n then continue
    let some md ← getMonoDecl? m | continue
    let env := md.params.foldl (fun e p => e.insert p.fvarId p.type) {}
    let .code body := md.value | continue
    for args in callArgTypes n body env #[] do
      for (i, j) in kept.zipIdx do
        if let some (some t) := args[i]? then
          out := out.modify j (·.push t)
  return out

def onlyPassed (opq : Name → Nat → CoreM Bool) (x : FVarId) (c : Compiler.LCNF.Code .pure) : CoreM Bool := do
  let isX : Compiler.LCNF.Arg .pure → Bool := fun | .fvar y => y == x | _ => false
  match c with
  | .let decl k =>
    let ok ← match decl.value with
      | .const n _ args => do
        let mut ok := true
        for (a, i) in args.zipIdx do
          if isX a then ok := ok && (← opq n i)
        pure ok
      | .fvar f args => pure (f != x && !args.any isX)
      | .proj _ _ y _ => pure (y != x)
      | .lit _ | .erased => pure true
      | _ => pure false
    if !ok then return false
    onlyPassed opq x k
  | .fun decl k | .jp decl k =>
    unless ← onlyPassed opq x decl.value do return false
    onlyPassed opq x k
  | .jmp _ args => pure (!args.any isX)
  | .cases cs =>
    if cs.discr == x then return false
    for a in cs.alts do
      unless ← onlyPassed opq x a.getCode do return false
    return true
  | _ => pure true

def opaqueParams (names : List Name) : CoreM (Std.HashSet (Name × Nat)) := do
  let mut ds := #[]
  let mut s : Std.HashSet (Name × Nat) := {}
  for n in names do
    let some d ← getMonoDecl? n | continue
    ds := ds.push d
    for (p, i) in d.params.zipIdx do
      if p.type.isConstOf ``lcAny then s := s.insert (n, i)
  let env ← getEnv
  let step (s : Std.HashSet (Name × Nat)) : CoreM (Std.HashSet (Name × Nat)) := do
    let opq (n : Name) (i : Nat) : CoreM Bool := pure (env.isConstructor n || s.contains (n, i))
    let mut s' := s
    for d in ds do
      let .code body := d.value | continue
      for (p, i) in d.params.zipIdx do
        if s.contains (d.name, i) && !(← onlyPassed opq p.fvarId body) then s' := s'.erase (d.name, i)
    return s'
  Fix.shrinkM (·.size) step s

end Hpl.Oracle
