module


public section

namespace HplRt

theorem usize_sub_lt {i k : USize} (hk : k ≠ 0) (hle : k ≤ i) : (i - k).toNat < i.toNat := by
  have h1 : k.toNat ≠ 0 := fun e => hk (USize.toNat_inj.mp (by simp [e]))
  rw [USize.toNat_sub_of_le _ _ hle]; have := USize.le_iff_toNat_le.mp hle; omega

theorem usize_lit_ne_zero {n : Nat} (h0 : n ≠ 0) (h : n < 2 ^ 32) : (OfNat.ofNat n : USize) ≠ 0 := by
  intro e; have := congrArg USize.toNat e
  rw [USize.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.le_size)] at this; simp at this; omega

theorem usize_sub_one_lt {i : USize} (h : ¬ (i == 0) = true) : (i - 1).toNat < i.toNat :=
  usize_sub_lt (usize_lit_ne_zero (by decide) (by decide)) (USize.le_iff_toNat_le.mpr (by
    have : i.toNat ≠ 0 := fun e => h (by simp [← USize.toNat_inj, e])
    simp; omega))

theorem usize_sub_ite_lt {n m : USize} (hn : ¬ (n == 0) = true) (hm : m ≠ 0) : (n - (if n < m then n else m)).toNat < n.toNat := by
  apply usize_sub_lt
  · split
    · simpa using hn
    · exact hm
  · split
    · exact USize.le_refl _
    · exact USize.not_lt.mp ‹_›

theorem or_ne_zero {r : USize} {P : Prop} (h : r = 0 ∨ P) (hr : ¬ (r == 0) = true) : P :=
  h.resolve_left (by simpa using hr)

theorem nat_modsub {x y S : Nat} (hx : x < S) (hy : y < S) : (S - y + x) % S = if y ≤ x then x - y else S - y + x := by
  split
  · rw [show S - y + x = (x - y) + S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem usize_sub_succ_lt {i n : USize} (h : ¬ (i == n) = true) : (n - (i + 1)).toNat < (n - i).toNat := by
  have hne : i.toNat ≠ n.toNat := fun e => h (by simp [USize.toNat_inj.mp e])
  rw [USize.toNat_sub, USize.toNat_sub, USize.toNat_add, USize.toNat_one]
  have hS : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  have hi := i.toNat_lt_two_pow_numBits
  have hn := n.toNat_lt_two_pow_numBits
  generalize 2 ^ System.Platform.numBits = S at *
  have hi1 : (i.toNat + 1) % S < S := Nat.mod_lt _ hS
  rw [nat_modsub hn hi1, nat_modsub hn hi]
  by_cases h1 : i.toNat + 1 < S
  · rw [Nat.mod_eq_of_lt h1]; split <;> split <;> omega
  · have : i.toNat + 1 = S := by omega
    rw [this, Nat.mod_self]; split <;> split <;> omega

theorem usize_sub_succ_lt_of_lt {i n : USize} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat :=
  usize_sub_succ_lt (by simpa using USize.ne_of_lt h)

macro_rules | `(tactic| decreasing_trivial) => `(tactic| ((with_reducible apply HplRt.usize_sub_one_lt) <;> assumption))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| ((with_reducible apply HplRt.usize_sub_succ_lt) <;> assumption))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| ((with_reducible apply HplRt.usize_sub_succ_lt_of_lt) <;> assumption))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega))

end HplRt
