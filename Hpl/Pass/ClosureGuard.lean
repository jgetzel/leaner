module

public import Hpl.Front.IR.Decl
import Hpl.Front.Fresh
import Hpl.Front.Rep

public section

namespace Hpl.ClosureGuard

def slots? {α : Type} (voids : List Nat) (arity : Nat) (params : List α) : Option (List (Option α)) := do
  guard (arity == params.length + voids.length)
  if voids.isEmpty then return params.map some
  guard (voids.all (· < arity) && (Fresh.firstDup {} voids).isNone)
  return voidSlots voids arity params

private def matchSlot? (datas : Ty.Datas) (σ : Ty.Lean.Subst) (p : Option Ty.Lean) (t : Ty.Lean) : Option Ty.Lean.Subst := do
  match p with
  | none | some (.app ``lcVoid [] []) =>
    guard (t == .const ``lcVoid || t == .erasedTy)
    return σ
  | some k =>
    if t.anyHead then
      guard (k == t && datas.phantomOnly t)
      return σ
    guard (t != .erasedTy || k == .erasedTy)
    Ty.Lean.matchKey? σ k t

def residual? {α : Type} (datas : Ty.Datas) (key : α → Ty.Lean) (params : List α) (voids : List Nat)
    (result : Ty.Lean) (layouts : List Ty × Ty) (arity captured : Nat) (actual : Ty.Lean)
    (applied : Option (List Ty.Lean × Ty.Lean) := none) (held : Option (List Ty.Lean) := none) :
    Option (List (Option α) × List Ty.Lean) := do
  guard (captured < arity)
  let slots ← slots? voids arity params
  let rest := slots.drop captured
  let mut σ := []
  let mut arrow := actual
  for slot in rest do
    let .arrow a b := arrow | none
    σ ← matchSlot? datas σ (slot.map key) a
    arrow := b
  σ ← matchSlot? datas σ (some result) arrow
  if let some (args, ret) := applied then
    guard (args.length == rest.length)
    for a in args, slot in rest do
      σ ← matchSlot? datas σ (slot.map key) a
    σ ← matchSlot? datas σ (some result) ret
  if let some args := held then
    guard (args.length == captured)
    for a in args, slot in slots do
      σ ← matchSlot? datas σ (slot.map key) a
  for slot in slots.take captured do
    if let some p := slot then
      let t := key p
      guard (!t.anyHead)
      if t.openVar then
        guard ((t.varsTo []).all fun i => (σ.lookup i).any fun k => !k.openVar && !k.anyHead && k.explicit)
  let ts := (List.range (σ.foldl (fun n q => max n (q.1 + 1)) 0)).map fun i => (σ.lookup i).getD (.var i)
  let supported (k : Ty.Lean) (lay : Ty) :=
    lay == .obj || (let k := if k.openVar then k.inst ts else k
                    k.explicit && !k.openVar && k != .const ``lcVoid)
  guard (layouts.1.length == params.length && supported result layouts.2)
  for p in params, t in layouts.1 do guard (supported (key p) t)
  return (slots, ts)

def aligned {α : Type} (key : α → Ty.Lean) (slots : List (Option α)) (ts : List Ty.Lean) : List Ty.Lean :=
  slots.map fun s => ((s.map key).getD (.const ``lcVoid)).inst ts

end Hpl.ClosureGuard
