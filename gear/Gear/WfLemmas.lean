module

public import Lean.Data.Name
public import Std.Data.HashSet.Basic
public import Std.Data.HashMap.Basic
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.HashMap.Lemmas

public section

namespace Gear

@[wf_preprocess] theorem _root_.List.forM_wfParam [Monad m] {xs : List α} {f : α → m PUnit} :
    (wfParam xs).forM f = xs.attach.unattach.forM f := by
  simp [wfParam]

@[wf_preprocess] theorem _root_.List.forM_unattach [Monad m] {P : α → Prop} {xs : List (Subtype P)} {f : α → m PUnit} :
    xs.unattach.forM f = xs.forM fun ⟨x, h⟩ => binderNameHint x f <| binderNameHint h () <| f (wfParam x) := by
  induction xs <;> simp_all [wfParam]

@[wf_preprocess] theorem _root_.List.forIn_wfParam [Monad m] {xs : List α} {b : β} {f : α → β → m (ForInStep β)} :
    forIn (wfParam xs) b f = forIn xs.attach.unattach b f := by
  simp [wfParam]

@[wf_preprocess] theorem _root_.List.forIn_unattach [Monad m] {P : α → Prop} {xs : List (Subtype P)} {b : β} {f : α → β → m (ForInStep β)} :
    forIn xs.unattach b f = forIn xs b fun ⟨x, h⟩ s => binderNameHint x f <| binderNameHint h () <| f (wfParam x) s := by
  induction xs generalizing b <;> simp_all [wfParam]

theorem sizeOf_snd_lt_of_mem [SizeOf α] [SizeOf β] {p : α × β} {l : List (α × β)} (h : p ∈ l) : sizeOf p.2 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; cases p; simp_all; omega

theorem sizeOf_lt_of_mem_toList [SizeOf α] {x : α} {a : Array α} (h : x ∈ a.toList) : sizeOf x < sizeOf a := by
  have := List.sizeOf_lt_of_mem h; cases a; simp_all; omega

theorem sizeOf_zip_lt_of_mem [SizeOf α] [SizeOf β] {q : (α × β) × γ} {l : List (α × β)} {l' : List γ} (h : q ∈ l.zip l') :
    sizeOf q.1.2 < sizeOf l :=
  sizeOf_snd_lt_of_mem (List.of_mem_zip h).1

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_lt_of_mem_toList ‹_ ∈ _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_zip_lt_of_mem ‹_ ∈ _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))

@[wf_preprocess] theorem _root_.List.findSome?_wfParam {xs : List α} {f : α → Option β} :
    (wfParam xs).findSome? f = xs.attach.unattach.findSome? f := by
  simp [wfParam]

@[wf_preprocess] theorem _root_.List.findSome?_unattach {P : α → Prop} {xs : List (Subtype P)} {f : α → Option β} :
    xs.unattach.findSome? f = xs.findSome? fun ⟨x, h⟩ => binderNameHint x f <| binderNameHint h () <| f (wfParam x) := by
  induction xs <;> simp_all [wfParam, List.findSome?_cons]

theorem _root_.Option.sizeOf_lt_of_mem [SizeOf α] {x : α} {o : Option α} (h : x ∈ o) : sizeOf x < sizeOf o := by
  cases o <;> simp_all <;> omega

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Option.sizeOf_lt_of_mem ‹_ ∈ (_ : Option _)›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))

@[wf_preprocess] theorem _root_.Option.toList_wfParam {o : Option α} : (wfParam o).toList = wfParam o.toList := rfl

@[wf_preprocess high] theorem _root_.List.map_snd_wfParam {xs : List (α × β)} : (wfParam xs).map (·.2) = wfParam (xs.map (·.2)) :=
  rfl

@[wf_preprocess] theorem _root_.List.append_wfParam {xs ys : List α} : wfParam xs ++ wfParam ys = wfParam (xs ++ ys) := rfl

theorem sizeOf_lt_of_mem_toList' [SizeOf α] {x : α} {o : Option α} (h : x ∈ o.toList) : sizeOf x < sizeOf o :=
  Option.sizeOf_lt_of_mem (Option.mem_toList.1 h)

theorem sizeOf_lt_of_mem_map_snd [SizeOf α] [SizeOf β] {c : β} {xs : List (α × β)} (h : c ∈ xs.map (·.2)) : sizeOf c < sizeOf xs := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact sizeOf_snd_lt_of_mem hp

theorem sizeOf_lt_of_mem_arms [SizeOf α] [SizeOf β] {c : β} {xs : List (α × β)} {d : Option β} (h : c ∈ xs.map (·.2) ++ d.toList) :
    sizeOf c < sizeOf xs + sizeOf d := by
  rcases List.mem_append.1 h with h | h
  · have := sizeOf_lt_of_mem_map_snd h; omega
  · have := sizeOf_lt_of_mem_toList' h; omega

theorem sizeOf_lt_of_mem_arms' [SizeOf α] [SizeOf β] {c : β} {xs : List (α × β)} {d : Option β} (h : c ∈ d.toList ++ xs.map (·.2)) :
    sizeOf c < sizeOf xs + sizeOf d :=
  sizeOf_lt_of_mem_arms (List.mem_append.2 (List.mem_append.1 h).symm)

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_lt_of_mem_toList' ‹_ ∈ Option.toList _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_lt_of_mem_map_snd ‹_ ∈ List.map _ _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_lt_of_mem_arms ‹_ ∈ _ ++ _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_lt_of_mem_arms' ‹_ ∈ _ ++ _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))

@[wf_preprocess] theorem _root_.List.zipIdx_wfParam {l : List α} {k : Nat} : (wfParam l).zipIdx k = wfParam (l.zipIdx k) := rfl

@[wf_preprocess] theorem _root_.List.zip_wfParam {l : List α} {l' : List β} : (wfParam l).zip l' = wfParam (l.zip l') := rfl

theorem sizeOf_zipIdx_lt_of_mem [SizeOf α] [SizeOf β] {q : (α × β) × Nat} {l : List (α × β)} {k : Nat} (h : q ∈ l.zipIdx k) :
    sizeOf q.1.2 < sizeOf l := by
  obtain ⟨_, _, hq⟩ := List.mem_zipIdx h
  exact sizeOf_snd_lt_of_mem (hq ▸ List.getElem_mem ..)

theorem _root_.List.sizeOf_lookup_lt [BEq α] [SizeOf α] [SizeOf β] {t : α} {b : β} :
    {l : List (α × β)} → l.lookup t = some b → sizeOf b < sizeOf l
  | [], h => by simp at h
  | (k, c) :: ps, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; simp; omega
    · have := List.sizeOf_lookup_lt h; simp; omega

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_zipIdx_lt_of_mem ‹_ ∈ List.zipIdx _ _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))

@[irreducible] def unseen [BEq α] (ks seen : List α) : Nat := (ks.filter (!seen.contains ·)).length

theorem unseen_le [BEq α] [LawfulBEq α] (ks seen : List α) (x : α) : unseen ks (x :: seen) ≤ unseen ks seen := by
  unfold unseen
  induction ks with
  | nil => simp
  | cons k ks ih => simp only [List.filter_cons]; split <;> split <;> simp_all <;> omega

theorem unseen_lt [BEq α] [LawfulBEq α] {ks seen : List α} {x : α} (hk : x ∈ ks) (hs : ¬ seen.contains x) :
    unseen ks (x :: seen) < unseen ks seen := by
  unfold unseen
  induction ks with
  | nil => simp at hk
  | cons k ks ih =>
    have hle := unseen_le ks seen x
    unfold unseen at hle
    simp only [List.filter_cons]
    rcases List.mem_cons.1 hk with rfl | hk
    · simp_all; omega
    · have := ih hk; split <;> split <;> simp_all <;> omega

theorem unseen_lex [BEq α] [LawfulBEq α] {ks seen : List α} {x : α} {b₁ b₂ : Nat} (h : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (unseen ks (x :: seen), b₁) (unseen ks seen, b₂) := by
  rcases Nat.lt_or_eq_of_le (unseen_le ks seen x) with h' | h'
  · exact .left _ _ h'
  · rw [h']; exact .right _ h

theorem unseen_lt_find [BEq β] [LawfulBEq β] {l : List α} {f : α → β} {seen : List β} {x : β} {a : α}
    (h : l.find? (f · == x) = some a) (hs : ¬ seen.contains x) : unseen (l.map f) (x :: seen) < unseen (l.map f) seen := by
  have hm := List.mem_of_find?_eq_some h
  have he := List.find?_some h
  simp at he
  exact unseen_lt (he ▸ List.mem_map_of_mem hm) hs

theorem unseen_lt_keys [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {m : Std.HashMap α β} {seen : List α} {x : α} {v : β}
    (h : m[x]? = some v) (hs : ¬ seen.contains x) : unseen m.keys (x :: seen) < unseen m.keys seen :=
  unseen_lt (Std.HashMap.mem_keys.2 (Std.HashMap.mem_iff_isSome_getElem?.2 (by simp [h]))) hs

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (with_reducible refine unseen_lt ?_ ‹_›; simp only [List.mem_append, Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?, Option.isSome_some, true_or, or_true, *]))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| ((with_reducible apply unseen_lt_find) <;> assumption))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| ((with_reducible apply unseen_lt_keys) <;> assumption))
macro_rules | `(tactic| decreasing_tactic) => `(tactic| (clean_wf; with_reducible apply unseen_lex; decreasing_trivial))

@[specialize] def chase [BEq α] [Hashable α] (m : Std.HashMap α β) (step : α → β → α ⊕ γ) (stop : α → γ) : Nat → α → γ
  | 0, x => stop x
  | fuel + 1, x => match m[x]? with
    | some v => match step x v with
      | .inl y => chase m step stop fuel y
      | .inr r => r
    | none => stop x

inductive Chase.Walk [BEq α] [Hashable α] (m : Std.HashMap α β) (step : α → β → α ⊕ γ) (stop : α → γ) : α → List α → γ → Prop
  | unbound {x} : m[x]? = none → Chase.Walk m step stop x [] (stop x)
  | done {x v r} : m[x]? = some v → step x v = .inr r → Chase.Walk m step stop x [x] r
  | next {x v y ks r} : m[x]? = some v → step x v = .inl y → Chase.Walk m step stop y ks r → Chase.Walk m step stop x (x :: ks) r

theorem Chase.Walk.mem [BEq α] [Hashable α] [LawfulBEq α] {m : Std.HashMap α β} {step : α → β → α ⊕ γ} {stop : α → γ} {x : α}
    {ks : List α} {r : γ} (w : Chase.Walk m step stop x ks r) : ∀ k ∈ ks, k ∈ m := by
  induction w with
  | unbound => simp
  | done h1 _ =>
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    exact Std.HashMap.mem_iff_isSome_getElem?.2 (by simp [h1])
  | next h1 _ _ ih =>
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact Std.HashMap.mem_iff_isSome_getElem?.2 (by simp [h1])
    · exact ih k hk

theorem Chase.Walk.unique [BEq α] [Hashable α] {m : Std.HashMap α β} {step : α → β → α ⊕ γ} {stop : α → γ} {x : α} {ks : List α}
    {r : γ} (w : Chase.Walk m step stop x ks r) : ∀ {ks' r'}, Chase.Walk m step stop x ks' r' → ks' = ks ∧ r' = r := by
  induction w with
  | unbound h => intro ks' r' w'; cases w' with
    | unbound _ => exact ⟨rfl, rfl⟩
    | done h1 _ => rw [h] at h1; cases h1
    | next h1 _ _ => rw [h] at h1; cases h1
  | done h1 h2 => intro ks' r' w'; cases w' with
    | unbound h => rw [h1] at h; cases h
    | done h1' h2' => rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; exact ⟨rfl, rfl⟩
    | next h1' h2' _ => rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
  | next h1 h2 _ ih => intro ks' r' w'; cases w' with
    | unbound h => rw [h1] at h; cases h
    | done h1' h2' => rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
    | next h1' h2' w'' =>
      rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
      obtain ⟨rfl, rfl⟩ := ih w''
      exact ⟨rfl, rfl⟩

end Gear
