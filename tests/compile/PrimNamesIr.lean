module

import Leaner.Annot.Expect
import all Hpl.Front.Import.Clone
open Hpl

theorem collect_map {α β : Type} (f : Code → List α) (g : Code → List β) (m : α → β)
    (h : ∀ x, g x = (f x).map m) (c : Code) : c.collect g = (c.collect f).map m := by
  induction c with
  | «let» x t ct e k ih => rw [Code.collect_let, Code.collect_let, List.map_append, h, ih]
  | jp j ps jc b k ihb ihk => rw [Code.collect_jp, Code.collect_jp, List.map_append, List.map_append, h, ihb, ihk]
  | cases x alts d iha ihd =>
    rw [Code.collect_cases, Code.collect_cases, List.map_append, List.map_append, h, List.map_flatMap]
    have e : alts.flatMap (fun p => p.2.collect g) = alts.flatMap (fun p => (p.2.collect f).map m) := by
      exact congrArg List.flatten (List.map_congr_left iha)
    rw [e]
    cases d with
    | none => rfl
    | some a => exact congrArg (_ ++ ·) (congrArg (_ ++ ·) (ihd a rfl))
  | jmp => rw [Code.collect_jmp, Code.collect_jmp, h]
  | ret => rw [Code.collect_ret, Code.collect_ret, h]
  | unreachable => rw [Code.collect_unreachable, Code.collect_unreachable, h]
  | inc x n k ih => rw [Code.collect_inc, Code.collect_inc, List.map_append, h, ih]
  | dec x k ih => rw [Code.collect_dec, Code.collect_dec, List.map_append, h, ih]

@[expect elab]
theorem prim_names_order (c : Code) : Import.prims c = (Import.primCalls c).map Prod.fst := by
  unfold Import.prims Import.primCalls Import.collectPrims
  apply collect_map
  intro x
  cases x with
  | «let» _ _ _ e _ => cases e <;> rfl
  | _ => rfl
