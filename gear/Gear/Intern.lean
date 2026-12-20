module

public import Std.Data.HashMap.Basic
public import Gear.Codec

public section

namespace Gear

structure Intern (α : Type) [BEq α] [Hashable α] where
  ids : Std.HashMap α Nat := {}
  vals : Array α := #[]

namespace Intern

variable {α : Type} [BEq α] [Hashable α]

instance : Inhabited (Intern α) := ⟨{}⟩

def find? (t : Intern α) (a : α) : Option Nat := t.ids[a]?

def get? (t : Intern α) (i : Nat) : Option α := t.vals[i]?

def size (t : Intern α) : Nat := t.vals.size

def intern (t : Intern α) (a : α) : Nat × Intern α :=
  match t.ids[a]? with
  | some i => (i, t)
  | none => (t.vals.size, { ids := t.ids.insert a t.vals.size, vals := t.vals.push a })

def ofList (xs : List α) : Intern α := xs.foldl (fun t a => (t.intern a).2) {}

def contentHash (t : Intern α) (i : Nat) : Option UInt64 := (t.get? i).map hash

instance [Codec.Codec α] : Codec.Codec (Intern α) :=
  ⟨fun t => Codec.Codec.put t.vals, fun n => do
    let vs : Array α ← Codec.Codec.get n
    pure (ofList vs.toList)⟩

end Intern

end Gear
