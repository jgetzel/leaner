module

public import Lean.Compiler.IR.Basic
public import Lean.Compiler.LCNF.Basic
import all Init.Prelude
import all Lean.Expr
import all Lean.Compiler.IR.Basic
import all Lean.Compiler.LCNF.Basic
import all Lean.Language.Basic

public section

namespace Hpl

@[wf_preprocess] theorem lcnfAlts_wfParam {pu} {cs : Lean.Compiler.LCNF.Cases pu} : (wfParam cs).alts = wfParam cs.alts := rfl

@[wf_preprocess] theorem syntaxArgs_wfParam {s : Lean.Syntax} : (wfParam s).getArgs = wfParam s.getArgs := rfl

@[wf_preprocess] theorem _root_.Array.toList_wfParam {xs : Array α} : (wfParam xs).toList = wfParam xs.toList := rfl

theorem ne_of_not_beq {a b : Nat} (h : ¬(a == b) = true) : a ≠ b := by simpa using h

theorem ne_of_not_beq_or {a b : Nat} {c : Bool} (h : ¬((a == b) || c) = true) : a ≠ b := by simp_all

theorem sizeOf_consumeMData_le (e : Lean.Expr) : sizeOf e.consumeMData ≤ sizeOf e := by
  induction e <;> simp [Lean.Expr.consumeMData] <;> omega

theorem sizeOf_le_of_consumeMData_eq {e t : Lean.Expr} (h : e.consumeMData = t) : sizeOf t ≤ sizeOf e :=
  h ▸ sizeOf_consumeMData_le e

theorem sizeOf_irBody_lt {b : Lean.IR.FnBody} (h : ¬ b.isTerminal = true) : sizeOf b.body < sizeOf b := by
  cases b <;> simp_all [Lean.IR.FnBody.body, Lean.IR.FnBody.isTerminal] <;> omega

theorem sizeOf_irAlt_lt {alts : Array Lean.IR.Alt} {a : Lean.IR.Alt} (h : a ∈ alts) : sizeOf a.body < sizeOf alts := by
  have := Array.sizeOf_lt_of_mem h
  cases a <;> simp_all [Lean.IR.Alt.body] <;> omega

theorem sizeOf_lcnfAlt_lt {pu} {cs : Lean.Compiler.LCNF.Cases pu} {a : Lean.Compiler.LCNF.Alt pu} (h : a ∈ cs.alts) :
    sizeOf a.getCode < sizeOf cs := by
  have := Array.sizeOf_lt_of_mem h
  have : sizeOf a.getCode < sizeOf a := by cases a <;> simp [Lean.Compiler.LCNF.Alt.getCode] <;> omega
  cases cs; simp_all [Lean.Compiler.LCNF.Cases.alts]; omega

theorem sizeOf_lcnfAlt_lt' {pu} {cs : Lean.Compiler.LCNF.Cases pu} {a : Lean.Compiler.LCNF.Alt pu} (h : a ∈ cs.alts.toList) :
    sizeOf a.getCode < sizeOf cs :=
  sizeOf_lcnfAlt_lt (Array.mem_toList_iff.mp h)

theorem sizeOf_syntaxArg_lt {s a : Lean.Syntax} (h : a ∈ s.getArgs) : sizeOf a < sizeOf s := by
  cases s with
  | node _ _ args =>
    simp only [Lean.Syntax.getArgs] at h
    have := Array.sizeOf_lt_of_mem h; simp only [Lean.Syntax.node.sizeOf_spec]; omega
  | _ => simp only [Lean.Syntax.getArgs] at h; exact absurd h (Array.not_mem_empty _)

theorem sizeOf_snapChild_lt {t : Lean.Language.SnapshotTree} {c : Lean.Language.SnapshotTask Lean.Language.SnapshotTree}
    (h : c ∈ t.children) : sizeOf c.get < sizeOf t := by
  cases t with
  | mk e cs =>
    change c ∈ cs at h
    have := Array.sizeOf_lt_of_mem h
    rcases c with ⟨_, _, _, ⟨v⟩⟩
    simp_all [Lean.Language.SnapshotTask.get]
    omega

theorem mem_foldr_pairs {α β : Type} [SizeOf α] [SizeOf β] (t : Std.DTreeMap.Internal.Impl α (fun _ => β)) (acc : List (α × β)) (p : α × β)
    (h : p ∈ t.foldr (fun k v l => (k, v) :: l) acc) : p ∈ acc ∨ sizeOf p.2 < sizeOf t := by
  induction t generalizing acc with
  | leaf => exact .inl h
  | inner sz k v l r ihl ihr =>
    have e : (Std.DTreeMap.Internal.Impl.inner sz k v l r).foldr (fun k v l => (k, v) :: l) acc
        = l.foldr (fun k v l => (k, v) :: l) ((k, v) :: r.foldr (fun k v l => (k, v) :: l) acc) := rfl
    rw [e] at h
    rcases ihl _ h with h | h
    · rcases List.mem_cons.mp h with h | h
      · subst h; right; simp; omega
      · rcases ihr _ h with h | h
        · exact .inl h
        · right; simp; omega
    · right; simp; omega

theorem sizeOf_lt_of_mem_treeMap {α β : Type} [SizeOf α] [SizeOf β] {cmp : α → α → Ordering} {kvs : Std.TreeMap.Raw α β cmp} {k : α} {v : β}
    (h : (k, v) ∈ kvs.toList) : sizeOf v < sizeOf kvs := by
  rcases kvs with ⟨⟨t⟩⟩
  rcases mem_foldr_pairs t [] (k, v) h with h | h
  · simp at h
  · simp at h ⊢; omega

theorem sizeOf_get?_lt {α β : Type} [SizeOf α] [SizeOf β] [Ord α] (t : Std.DTreeMap.Internal.Impl α (fun _ => β)) (k : α) (v : β)
    (h : Std.DTreeMap.Internal.Impl.Const.get? t k = some v) : sizeOf v < sizeOf t := by
  induction t with
  | leaf => simp [Std.DTreeMap.Internal.Impl.Const.get?] at h
  | inner sz k' v' l r ihl ihr =>
    simp only [Std.DTreeMap.Internal.Impl.Const.get?] at h
    split at h
    · have := ihl h; simp; omega
    · have := ihr h; simp; omega
    · simp only [Option.some.injEq] at h; subst h; simp; omega

theorem sizeOf_treeMap_get?_lt {α β : Type} [SizeOf α] [SizeOf β] {cmp : α → α → Ordering} {kvs : Std.TreeMap.Raw α β cmp} {k : α} {v : β}
    (h : kvs.get? k = some v) : sizeOf v < sizeOf kvs := by
  rcases kvs with ⟨⟨t⟩⟩
  have := @sizeOf_get?_lt α β _ _ ⟨cmp⟩ t k v h
  simp; omega

theorem sizeOf_objArr_lt {kvs : Std.TreeMap.Raw String Lean.Json} {k : String} {ps : Array Lean.Json} {x : Lean.Json}
    (hg : kvs.get? k = some (.arr ps)) (hm : x ∈ ps) : sizeOf x < 1 + sizeOf kvs := by
  have h1 := sizeOf_treeMap_get?_lt hg
  have h2 := Array.sizeOf_lt_of_mem hm
  simp at h1; omega

theorem sizeOf_funDecl_value {pu} (d : Lean.Compiler.LCNF.FunDecl pu) : sizeOf d.value < sizeOf d := by
  cases d; simp [Lean.Compiler.LCNF.FunDecl.value]; omega

theorem lcnfAlt_getCode_default {pu} (k : Lean.Compiler.LCNF.Code pu) : (Lean.Compiler.LCNF.Alt.default k).getCode = k := by
  simp [Lean.Compiler.LCNF.Alt.getCode]

theorem lcnfAlt_getCode_alt {pu} (c ps k h) : (Lean.Compiler.LCNF.Alt.alt (pu := pu) c ps k h).getCode = k := by
  simp [Lean.Compiler.LCNF.Alt.getCode]

theorem lcnfAlt_getCode_ctorAlt {pu} (i k h) : (Lean.Compiler.LCNF.Alt.ctorAlt (pu := pu) i k h).getCode = k := by
  simp [Lean.Compiler.LCNF.Alt.getCode]

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (simp (config := { failIfUnchanged := false }) only [beq_iff_eq, Bool.or_eq_true, not_or] at *; omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Hpl.ne_of_not_beq ‹_›; omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Hpl.ne_of_not_beq_or ‹_›; omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_irBody_lt ‹¬ Lean.IR.FnBody.isTerminal _ = true›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_irAlt_lt ‹_ ∈ (_ : Array Lean.IR.Alt)›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_lcnfAlt_lt ‹_ ∈ Lean.Compiler.LCNF.Cases.alts _›; simp (config := { failIfUnchanged := false }) [lcnfAlt_getCode_default, lcnfAlt_getCode_alt, lcnfAlt_getCode_ctorAlt] at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_lcnfAlt_lt' ‹_ ∈ (Lean.Compiler.LCNF.Cases.alts _).toList›; simp (config := { failIfUnchanged := false }) [lcnfAlt_getCode_default, lcnfAlt_getCode_alt, lcnfAlt_getCode_ctorAlt] at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_syntaxArg_lt ‹_ ∈ Lean.Syntax.getArgs _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_le_of_consumeMData_eq ‹Lean.Expr.consumeMData _ = _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_lt_of_mem_treeMap ‹(_, _) ∈ Std.TreeMap.Raw.toList _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (exact sizeOf_objArr_lt (by assumption) (by assumption)))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_snapChild_lt ‹_ ∈ Lean.Language.SnapshotTree.children _›; omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (with_reducible apply Nat.lt_of_lt_of_le (sizeOf_funDecl_value _); simp (config := { failIfUnchanged := false }) <;> omega))

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := List.sizeOf_lt_of_mem ‹_ ∈ (_ : List _)›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Array.sizeOf_lt_of_mem ‹_ ∈ (_ : Array _)›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))

end Hpl
