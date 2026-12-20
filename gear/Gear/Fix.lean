module

public import Std.Data.HashSet.Basic
public import Std.Data.HashMap.Basic
public import Std.Data.TreeSet.Basic

public section

namespace Gear.Fix

open Std (HashSet HashMap TreeSet)

inductive Step (α : Type) where
  | next (a : α)
  | stop (a : α)

inductive Outcome (α : Type) where
  | converged (a : α)
  | fuelOut (a : α)

inductive Until (α β : Type) where
  | done (b : β)
  | fuelOut (a : α)

def Outcome.settled {α : Type} : Outcome α → α × Bool
  | .converged a => (a, true)
  | .fuelOut a => (a, false)

@[specialize] def shrink {α : Type} (measure : α → Nat) (step : α → α) (a : α) : α :=
  let a' := step a
  if _h : measure a' < measure a then shrink measure step a' else a'
termination_by measure a

@[specialize] def shrinkM {m : Type → Type} [Monad m] {α : Type} (measure : α → Nat) (step : α → m α) (a : α) : m α := do
  let a' ← step a
  if _h : measure a' < measure a then shrinkM measure step a' else pure a'
termination_by measure a

@[inline] def Step.ofChanged {α : Type} (a : α) (changed : Bool) : Step α := if changed then .next a else .stop a

@[inline] def Step.ofSame {α : Type} (same : α → α → Bool) (a a' : α) : Step α := if same a' a then .stop a' else .next a'

@[specialize] def untilM {m : Type → Type} [Monad m] {α β : Type} (step : α → m (β ⊕ α)) : Nat → α → m (Until α β)
  | 0, a => pure (.fuelOut a)
  | n + 1, a => do
    match ← step a with
    | .inl b => pure (.done b)
    | .inr a' => untilM step n a'

@[inline] def iterateM {m : Type → Type} [Monad m] {α : Type} (step : α → m (Step α)) (fuel : Nat) (a : α) : m (Outcome α) := do
  let r ← untilM (fun a => do
    match ← step a with
    | .stop b => pure (.inl b)
    | .next b => pure (.inr b)) fuel a
  match r with
  | .done b => pure (.converged b)
  | .fuelOut b => pure (.fuelOut b)

@[inline] def iterate {α : Type} (step : α → Step α) (fuel : Nat) (a : α) : Outcome α :=
  Id.run (iterateM (m := Id) (fun a => pure (step a)) fuel a)

theorem length_partition_snd_lt {α : Type} {p : α → Bool} {l : List α} {x : α} {xs ys : List α}
    (h : l.partition p = (x :: xs, ys)) : ys.length < l.length := by
  rw [List.partition_eq_filter_filter] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hx : x ∈ l.filter p := h1 ▸ List.mem_cons_self
  obtain ⟨hm, hp⟩ := List.mem_filter.1 hx
  exact List.length_filter_lt_length_iff_exists.2 ⟨x, hm, by simp [hp]⟩

@[specialize] def lfpFrom {α : Type} [BEq α] [Hashable α] (add : HashSet α → α → Bool) (s : HashSet α) (rest : List α) : HashSet α :=
  match _h : rest.partition (add s) with
  | ([], _) => s
  | (x :: xs, rest') => lfpFrom add ((x :: xs).foldl (·.insert ·) s) rest'
termination_by rest.length
decreasing_by exact length_partition_snd_lt _h

@[inline] def lfp {α : Type} [BEq α] [Hashable α] (univ : List α) (add : HashSet α → α → Bool) (s : HashSet α := {}) : HashSet α :=
  lfpFrom add s (univ.filter (!s.contains ·))

@[specialize] def gfpFrom {α : Type} [BEq α] [Hashable α] (keep : HashSet α → α → Bool) (s : HashSet α) (cur : List α) : HashSet α :=
  match _h : cur.partition (!keep s ·) with
  | ([], _) => s
  | (x :: xs, cur') => gfpFrom keep ((x :: xs).foldl (·.erase ·) s) cur'
termination_by cur.length
decreasing_by exact length_partition_snd_lt _h

@[inline] def gfp {α : Type} [BEq α] [Hashable α] (start : List α) (keep : HashSet α → α → Bool) : HashSet α :=
  gfpFrom keep (HashSet.ofList start) start

@[specialize] def worklistFrom {φ σ : Type} [BEq φ] [Hashable φ] (readers : HashMap φ (Array Nat)) (step : σ → Nat → σ × List φ)
    (budget : Nat) : Nat → Array Nat → TreeSet Nat compare → TreeSet Nat compare → σ → Outcome σ
  | fuel, runs, cur, next, s => match cur.min? with
    | none => if next.isEmpty then .converged s else match fuel with
      | 0 => .fuelOut s
      | fuel + 1 => worklistFrom readers step budget fuel runs next {} s
    | some i => match fuel with
      | 0 => .fuelOut s
      | fuel + 1 =>
        if budget ≤ runs.getD i 0 then .fuelOut s else
        let (s, changed) := step s i
        let (cur, next) := changed.foldl (fun q f => (readers.getD f #[]).foldl (fun (cur, next) j =>
          if i < j then (cur.insert j, next) else (cur, next.insert j)) q) (cur.erase i, next)
        worklistFrom readers step budget fuel (runs.modify i (· + 1)) cur next s

@[specialize] def roundsFrom {φ σ β : Type} [BEq φ] [Hashable φ] (readers : HashMap φ (Array Nat)) (step : σ → Nat → β)
    (merge : σ → Array (Nat × β) → σ × List φ) : Nat → TreeSet Nat compare → σ → Outcome σ
  | fuel, dirty, s => if dirty.isEmpty then .converged s else match fuel with
    | 0 => .fuelOut s
    | fuel + 1 =>
      let (s, changed) := merge s (dirty.foldl (fun acc i => acc.push (i, step s i)) #[])
      roundsFrom readers step merge fuel (changed.foldl (fun q f => (readers.getD f #[]).foldl (·.insert ·) q) {}) s

structure Trace (σ β : Type) where
  rounds : Array (σ × Array β) := #[]
  settled : Bool := false

@[specialize] def tracedFrom {φ σ β : Type} [BEq φ] [Hashable φ] (n : Nat) (invalid : Nat → β → HashSet φ → Bool) (step : σ → Nat → β)
    (merge : σ → Array (Nat × β) → σ × List φ) (diff : σ → σ → HashSet φ) (fresh : Nat → Bool) (prior : Trace σ β) :
    Nat → Nat → Option (HashSet φ × Array β) → Array (σ × Array β) → σ → Outcome σ × Trace σ β
  | 0, _, _, tr, s => (.fuelOut s, { rounds := tr })
  | fuel + 1, r, prev, tr, s =>
    let pr : Option (σ × Array β) := if r < prior.rounds.size then prior.rounds[r]? else if prior.settled then prior.rounds.back? else none
    let pd := pr.map fun (ps, pb) => (diff s ps, pb)
    let reuse (i : Nat) (changed : HashSet φ) (old : Array β) : Option β := do
      let b ← old[i]?
      guard (!invalid i b changed)
      return b
    let (bs, news) := (List.range n).foldl (init := ((#[] : Array β), (#[] : Array (Nat × β)))) fun (bs, news) i =>
      match prev.bind (fun (ch, ob) => reuse i ch ob) with
      | some b => (bs.push b, news)
      | none =>
        let b := match (if fresh i then none else pd.bind fun (dset, pb) => reuse i dset pb) with
          | some b => b
          | none => step s i
        (bs.push b, news.push (i, b))
    let (s', changed) := merge s news
    let tr := tr.push (s, bs)
    if changed.isEmpty then (.converged s', { rounds := tr, settled := true })
    else tracedFrom n invalid step merge diff fresh prior fuel (r + 1) (some (changed.foldl (·.insert ·) {}, bs)) tr s'

@[inline] def tracedBy {φ σ β : Type} [BEq φ] [Hashable φ] (n : Nat) (invalid : Nat → β → HashSet φ → Bool) (step : σ → Nat → β)
    (merge : σ → Array (Nat × β) → σ × List φ) (diff : σ → σ → HashSet φ) (fresh : Nat → Bool) (prior : Trace σ β) (fuel : Nat) (s : σ) :
    Outcome σ × Trace σ β :=
  tracedFrom n invalid step merge diff fresh prior fuel 0 none #[] s

@[inline] def traced {φ σ β : Type} [BEq φ] [Hashable φ] (n : Nat) (reads : Nat → List φ) (step : σ → Nat → β)
    (merge : σ → Array (Nat × β) → σ × List φ) (diff : σ → σ → HashSet φ) (fresh : Nat → Bool) (prior : Trace σ β) (fuel : Nat) (s : σ) :
    Outcome σ × Trace σ β :=
  tracedBy n (fun i _ ch => (reads i).any ch.contains) step merge diff fresh prior fuel s

def readersOf {φ : Type} [BEq φ] [Hashable φ] (n : Nat) (reads : Nat → List φ) : HashMap φ (Array Nat) :=
  (List.range n).foldl (fun m i => (reads i).foldl (fun m f => m.insert f ((m.getD f #[]).push i)) m) {}

@[inline] def worklist {φ σ : Type} [BEq φ] [Hashable φ] (n : Nat) (reads : Nat → List φ) (step : σ → Nat → σ × List φ) (budget : Nat) (s : σ) :
    Outcome σ :=
  worklistFrom (readersOf n reads) step budget (2 * n * budget + 1) (.replicate n 0) ((List.range n).foldl (·.insert ·) {}) {} s

@[inline] def rounds {φ σ β : Type} [BEq φ] [Hashable φ] (n : Nat) (reads : Nat → List φ) (step : σ → Nat → β)
    (merge : σ → Array (Nat × β) → σ × List φ) (fuel : Nat) (s : σ) : Outcome σ :=
  roundsFrom (readersOf n reads) step merge fuel ((List.range n).foldl (·.insert ·) {}) s

end Gear.Fix
