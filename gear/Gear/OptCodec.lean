module

public import Lean.Data.Options

public section

namespace Gear

class OptVal (α : Type) where
  put : Lean.Name → α → Lean.Options → Lean.Options
  get : Lean.Options → Lean.Name → α → α

instance {α : Type} [Lean.KVMap.Value α] : OptVal α := ⟨fun k v o => o.set k v, fun o k d => o.get k d⟩

instance {α : Type} [Lean.KVMap.Value α] : OptVal (Option α) where
  put k v o := match v with
    | some x => o.set k x
    | none => o.erase k
  get o k _ := o.get? k

end Gear
