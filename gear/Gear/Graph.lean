module

public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
import Std.Data.HashMap.Lemmas
public import Gear.Dedup

public section

namespace Gear

open Std (HashMap HashSet)

abbrev Graph (α : Type) [BEq α] [Hashable α] := HashMap α (List α)

namespace Graph

variable {α β : Type} [BEq α] [Hashable α]

@[inline] def ofNodes (succ : α → List α) (nodes : List α) : Graph α := nodes.foldl (fun g x => g.insert x (succ x)) {}

theorem size_erase_lt [LawfulBEq α] {g : Graph α} {x : α} {ss : List α} (h : g[x]? = some ss) : (g.erase x).size < g.size := by
  have hm : x ∈ g := HashMap.mem_iff_isSome_getElem?.2 (by simp [h])
  have he : g.isEmpty = false := HashMap.isEmpty_eq_false_iff_exists_mem.2 ⟨x, hm⟩
  have hs : 0 < g.size := by
    rw [HashMap.isEmpty_eq_size_eq_zero] at he
    simpa [Nat.pos_iff_ne_zero] using he
  rw [HashMap.size_erase]
  simp only [hm, ite_true]
  omega

structure Queue (γ : Type) where
  front : List γ := []
  back : List γ := []

def Queue.size {γ : Type} (q : Queue γ) : Nat := q.front.length + q.back.length

@[inline] def Queue.push {γ : Type} (q : Queue γ) (xs : List γ) : Queue γ := { q with back := xs.reverse ++ q.back }

@[inline] def Queue.pushFront {γ : Type} (q : Queue γ) (xs : List γ) : Queue γ := { q with front := xs ++ q.front }

@[inline] def Queue.add {γ : Type} (lifo : Bool) (q : Queue γ) (xs : List γ) : Queue γ := if lifo then q.pushFront xs else q.push xs

def Queue.pop? {γ : Type} : Queue γ → Option (γ × Queue γ)
  | ⟨x :: f, b⟩ => some (x, ⟨f, b⟩)
  | ⟨[], b⟩ => match b.reverse with
    | [] => none
    | x :: f => some (x, ⟨f, []⟩)

theorem Queue.size_pop {γ : Type} {q q' : Queue γ} {x : γ} (h : q.pop? = some (x, q')) : q'.size < q.size := by
  rcases q with ⟨_ | ⟨y, f⟩, b⟩
  · simp only [pop?] at h
    split at h
    · cases h
    · rename_i x' f' hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := congrArg List.length hb
      simp only [List.length_reverse, List.length_cons] at this
      simp [size]; omega
  · simp only [pop?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [size]

@[specialize] def visitFrom [LawfulBEq α] (stop : α → Bool) (lifo : Bool) (rest : Graph α) (q : Queue (α × β)) (seen : HashMap α β) (order : Array α) :
    HashMap α β × Array α :=
  match _hq : q.pop? with
  | none => (seen, order)
  | some ((x, b), q') =>
    if _hs : stop x || seen.contains x then visitFrom stop lifo rest q' seen order
    else match _hx : rest[x]? with
      | some ss => visitFrom stop lifo rest (q'.add lifo (ss.map (·, b))) (seen.insert x b) (order.push x)
      | none => visitFrom stop lifo rest q' (seen.insert x b) (order.push x)
termination_by ((rest.keys.filter (!seen.contains ·)).length, q.size)
decreasing_by
  · exact Prod.Lex.right _ (Queue.size_pop _hq)
  · apply Prod.Lex.left
    simp only [HashMap.contains_insert, Bool.not_or]
    rw [← List.filter_filter]
    apply List.length_filter_lt_length_iff_exists.2
    have hm := HashMap.mem_keys.2 (HashMap.mem_iff_isSome_getElem?.2 (by simp [_hx] : rest[x]?.isSome))
    have hn : ¬seen.contains x := fun h => _hs (by simp [h])
    exact ⟨x, List.mem_filter.2 ⟨hm, by simp [hn]⟩, by simp⟩
  · simp only [HashMap.contains_insert, Bool.not_or]
    rw [← List.filter_filter]
    rcases Nat.lt_or_eq_of_le (List.length_filter_le (fun y => !(x == y)) (rest.keys.filter (!seen.contains ·))) with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]
      exact Prod.Lex.right _ (Queue.size_pop _hq)

@[inline] def visit [LawfulBEq α] (g : Graph α) (roots : List (α × β)) (stop : α → Bool := fun _ => false) (lifo : Bool := false) : HashMap α β × Array α :=
  visitFrom stop lifo g (({} : Queue (α × β)).add lifo roots) {} #[]

@[inline] def reach [LawfulBEq α] (g : Graph α) (roots : List α) (stop : α → Bool := fun _ => false) (lifo : Bool := false) : HashSet α :=
  (visit g (roots.map (·, ())) stop lifo).2.foldl (·.insert ·) {}

def reachBack [LawfulBEq α] (g : Graph α) (roots : List α) : HashSet α :=
  match roots with
  | [] => {}
  | _ :: _ =>
    let predecessors : Graph α := g.fold (init := {}) fun m x ss =>
      ss.foldl (fun m s => m.insert s (x :: m.getD s [])) m
    reach predecessors roots

def greatestClosed [LawfulBEq α] (g : Graph α) : HashSet α :=
  let roots := g.fold (init := []) fun xs x ss => if ss.all g.contains then xs else x :: xs
  let bad := reachBack g roots
  g.fold (init := {}) fun s x _ => if bad.contains x then s else s.insert x

def Frame.weight {γ : Type} (st : List (γ × List γ)) : Nat := (st.map fun f => f.2.length + 1).sum

@[specialize] def finishFrom [LawfulBEq α] (rest : Graph α) (st : List (α × List α)) (roots : List α) (out : Array α) : Array α :=
  match st with
  | (x, s :: ss) :: st' =>
    match _hs : rest[s]? with
    | some ns => finishFrom (rest.erase s) ((s, ns) :: (x, ss) :: st') roots out
    | none => finishFrom rest ((x, ss) :: st') roots out
  | (x, []) :: st' => finishFrom rest st' roots (out.push x)
  | [] => match roots with
    | [] => out
    | r :: rs => match _hr : rest[r]? with
      | some ns => finishFrom (rest.erase r) [(r, ns)] rs out
      | none => finishFrom rest [] rs out
termination_by (rest.size, Frame.weight st + roots.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (size_erase_lt _hs)
    | exact Prod.Lex.left _ _ (size_erase_lt _hr)
    | (apply Prod.Lex.right; simp [Frame.weight] <;> omega)

@[specialize] def drain [LawfulBEq α] (rest : Graph α) (todo : List α) (acc : List α) : Graph α × List α :=
  match todo with
  | [] => (rest, acc)
  | x :: xs => match _hx : rest[x]? with
    | some ss => drain (rest.erase x) (ss ++ xs) (x :: acc)
    | none => drain rest xs acc
termination_by (rest.size, todo.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (size_erase_lt _hx)
    | (apply Prod.Lex.right; simp)

def transposeOn (g : Graph α) (xs : List α) : Graph α :=
  xs.foldr (fun x t => (g.getD x []).foldl (fun t s => if g.contains s then t.insert s (x :: t.getD s []) else t) t) (xs.foldl (fun t x => t.insert x []) {})

@[specialize] def assign [LawfulBEq α] (rest : Graph α) (order : List α) (out : Array (List α)) : Array (List α) :=
  match order with
  | [] => out
  | r :: rs =>
    if rest.contains r then
      let (rest', comp) := drain rest [r] []
      assign rest' rs (out.push comp)
    else assign rest rs out

def sccs [LawfulBEq α] (g : Graph α) (nodes : List α) : Array (List α) :=
  let fin := (finishFrom g [] (nodes ++ g.keys) #[]).toList
  (assign (transposeOn g fin) fin.reverse #[]).reverse

def cyclic (g : Graph α) : List α → Bool
  | [] => false
  | [x] => (g.getD x []).contains x
  | _ :: _ :: _ => true

def cycles [LawfulBEq α] (g : Graph α) (nodes : List α) : HashSet α :=
  (sccs g nodes).foldl (fun s c => if cyclic g c then s.insertMany c else s) {}

def order [LawfulBEq α] (g : Graph α) (nodes : List α) : Array α :=
  (sccs g nodes).foldl (fun out c => c.foldl (·.push ·) out) #[]

def condense [LawfulBEq α] (g : Graph α) (nodes : List α) : Array (List α × List Nat) :=
  let cs := (sccs g nodes).reverse
  let idx : HashMap α Nat := cs.zipIdx.foldl (fun m (c, i) => c.foldl (·.insert · i) m) {}
  let preds := cs.zipIdx.foldl (init := Array.replicate cs.size []) fun ps (c, i) =>
    c.foldl (init := ps) fun ps x => (g.getD x []).foldl (init := ps) fun ps s =>
      match idx[s]? with
      | some j => if j == i then ps else ps.modify j (i :: ·)
      | none => ps
  cs.zipIdx.map fun (c, i) => (c, dedup ((preds[i]?.getD []).toArray.qsort (· < ·)).toList)

def closed (g : Graph α) (roots : List α) : Graph α :=
  g.fold (fun h _ ss => ss.foldl (·.insertIfNew · []) h) (roots.foldl (·.insertIfNew · []) g)

@[specialize] def topoFrom [LawfulBEq α] (rest : Graph α) (gray : HashSet α) (st : List (α × List α)) (roots : List α) (out : Array α) :
    Option (Array α) :=
  match st with
  | (x, s :: ss) :: st' =>
    match _hs : rest[s]? with
    | some ns => topoFrom (rest.erase s) (gray.insert s) ((s, ns) :: (x, ss) :: st') roots out
    | none => if gray.contains s then none else topoFrom rest gray ((x, ss) :: st') roots out
  | (x, []) :: st' => topoFrom rest (gray.erase x) st' roots (out.push x)
  | [] => match roots with
    | [] => some out
    | r :: rs => match _hr : rest[r]? with
      | some ns => topoFrom (rest.erase r) (gray.insert r) [(r, ns)] rs out
      | none => topoFrom rest gray [] rs out
termination_by (rest.size, Frame.weight st + roots.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (size_erase_lt _hs)
    | exact Prod.Lex.left _ _ (size_erase_lt _hr)
    | (apply Prod.Lex.right; simp [Frame.weight] <;> omega)

def topo? [LawfulBEq α] (g : Graph α) (roots : List α) : Option (Array α) :=
  topoFrom (closed g roots) {} [] roots #[]

@[inline] def visitOf [LawfulBEq α] (succ : α → List α) (nodes : List α) (roots : List (α × β)) (stop : α → Bool := fun _ => false)
    (lifo : Bool := false) : HashMap α β × Array α :=
  visit (ofNodes succ nodes) roots stop lifo

@[inline] def reachOf [LawfulBEq α] (succ : α → List α) (nodes : List α) (roots : List α) (stop : α → Bool := fun _ => false)
    (lifo : Bool := false) : HashSet α :=
  reach (ofNodes succ nodes) roots stop lifo

end Graph

end Gear
