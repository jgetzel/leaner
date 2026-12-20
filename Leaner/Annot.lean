module

public section

namespace Leaner

@[expose, reducible] def unique (α : Sort u) : Sort u := α

@[noinline, never_extract] def copy (x : α) : α := x

@[noinline, never_extract] def assume_no_alloc (x : α) : α := x

@[expose, reducible] def shared (α : Sort u) : Sort u := α

@[expose, reducible] def Ring (_n : Nat) (α : Type u) : Type u := Array α

end Leaner

export Leaner (unique copy assume_no_alloc shared)

end
