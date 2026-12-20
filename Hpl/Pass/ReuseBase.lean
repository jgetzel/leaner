module


public section

namespace Hpl.Reuse

theorem _root_.Hpl.sizeOf_lt_of_eq_some [SizeOf α] {o : Option α} {a : α} (h : o = some a) : sizeOf a < sizeOf o := by
  subst h; simp

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Hpl.sizeOf_lt_of_eq_some ‹_ = some _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))

end Hpl.Reuse
