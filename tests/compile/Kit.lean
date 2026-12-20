import Leaner.Annot.Expect
import Gear.Fix
import Gear.Graph
import Hpl.Front.Again
import Hpl.Front.IrFold
import Hpl.Front.CodeKit
import Hpl.Pass.RC
import Hpl.Pass.Reuse
open Gear
open Hpl

@[expect elab]
def noCalls (out : List (Var × Place.TL × Bool × Expr)) : List (Var × Place.TL × Bool × Expr) :=
  out.filter (fun q => !(q.2.2.2 matches .call ..))

theorem noCalls_all (out : List (Var × Place.TL × Bool × Expr)) : (noCalls out).all (fun q => !(q.2.2.2 matches .call ..)) = true := by
  simp [noCalls, List.all_filter]

def unfoldCalls (body : Lean.Name → List (Var × Place.TL × Bool × Expr)) : Code → Code :=
  Code.rewriteAgain (ρ := Unit) Code.Measure.calls (fun _ c rec => match c, rec with
    | .let x t ct (.call g ys) k, rec =>
      rec () ⟨Code.wrapLets (noCalls (body g)) k, .left _ _ (by
        show (Code.wrapLets _ k).calls.length < (Code.let x t ct (.call g ys) k).calls.length
        rw [Code.calls_wrapLets (noCalls_all _)]; exact Code.calls_lt_call)⟩
    | c, rec => catchall% Code.Measure.calls.descend (m := Id) {} () c fun r a => pure (rec r a)) ()

def renameInJp (x x' : Var) : Code → StateM Nat Code :=
  Code.rewriteAgain (ρ := Unit) Code.Measure.size (fun _ c rec => match c, rec with
    | .jp j ps jc b k, rec => do
      let k' ← rec () ⟨k, Code.Measure.size.child (by simp [Code.out, Code.F.children])⟩
      modify (· + 1)
      let b' ← rec () ⟨Code.mapVars (.uses fun y => if y = x then x' else y) b, .right _ (by
        rw [Code.nodeCount_mapVars, Code.nodeCount_jp]; omega)⟩
      return .jp j ps jc b' k'
    | c, rec => catchall% Code.Measure.size.descend {} () c fun r a => rec r a) ()

def o : Place.TL := .internal

def sample1 : Code :=
  .let 1 o false (.ctor 0 0 0 0 []) (.inc 1 1 (.inc 1 2 (.dec 1 (.jp 7 [(2, o)] {} (.inc 2 1 (.dec 2 (.ret 2))) (.cases 1 [(0, .inc 1 1 (.jmp 7 [1]))] (some (.dec 1 (.ret 1))))))))

def sample2 : Code :=
  .let 1 o false (.ctor 0 0 0 0 []) (.let 2 o false (.proj (.obj 0) 1) (.inc 2 2 (.let 3 o false (.var 2) (.cases 3 [(0, .ret 2)] (some (.inc 2 1 (.ret 2)))))))

def sample3 : Code :=
  .let 1 o false (.ctor 0 0 0 0 []) (.let 2 o false (.proj (.obj 0) 1) (.inc 2 2 (.inc 2 1 (.let 3 o false (.reset 1 1 []) (.ret 3)))))

#guard reprStr (RC.coalesce sample1) == reprStr (Code.let 1 o false (.ctor 0 0 0 0 []) (.inc 1 2 (.jp 7 [(2, o)] {} (.ret 2) (.cases 1 [(0, .inc 1 1 (.jmp 7 [1]))] (some (.dec 1 (.ret 1)))))) : Code)
#guard reprStr (RC.coalesce sample2) == reprStr sample2
#guard reprStr (Reuse.moveIncs {} sample1) == reprStr sample1
#guard reprStr (Reuse.moveIncs {} sample2) == reprStr sample2
#guard reprStr (Reuse.moveIncs {} sample3) == reprStr (Code.let 1 o false (.ctor 0 0 0 0 []) (.let 2 o false (.proj (.obj 0) 1) (.inc 2 2 (.let 3 o false (.reset 1 1 [(0, 2)]) (.ret 3)))) : Code)

#guard Fix.iterate (fun n => if n < 10 then .next (n + 1) else .stop n) 100 0 matches .converged 10
#guard Fix.iterate (fun n => if n < 10 then .next (n + 1) else .stop n) 5 0 matches .fuelOut 5
#guard Id.run (Fix.iterateM (m := Id) (fun n => pure (Fix.Step.ofSame (· == ·) n (min (n + 3) 7))) 10 0) matches .converged 7
#guard ((Fix.lfp (List.range 10) (fun s x => x == 0 || (s.contains (x - 1) && x ≤ 5))).toList.mergeSort) == [0, 1, 2, 3, 4, 5]
#guard ((Fix.gfp (List.range 10) (fun s x => x < 3 || s.contains (x + 1))).toList.mergeSort) == [0, 1, 2]

def g1 : Graph Nat := Graph.ofNodes (fun | 1 => [2] | 2 => [3] | 3 => [1, 6] | 4 => [1] | _ => []) [1, 2, 3, 4, 5, 6]

#guard (Graph.reach g1 [4]).toList.mergeSort == [1, 2, 3, 4, 6]
#guard (Graph.reach g1 [4] (stop := (· == 3))).toList.mergeSort == [1, 2, 4]
#guard (Graph.visit g1 [(4, "a"), (5, "b")]).2 == #[4, 5, 1, 2, 3, 6]
#guard ((Graph.visit g1 [(4, "a"), (1, "b")]).1[2]?) == some "b"
#guard (Graph.sccs g1 [1, 2, 3, 4, 5, 6]).toList.map (·.mergeSort) == [[6], [1, 2, 3], [4], [5]]

def fieldsL : List (Slot × Ty) := [(.obj 0, .int), (.obj 1, .adt (.lean (.app `L [] [])))]

def ctorL : Rec := Layout.hplRec 1 fieldsL

def lst : AdtInfo := { name := (.lean (.app `L [] [])), deep := true, ctors := [ctorL] }

def adts : Std.HashMap Ty.Key AdtInfo := ({} : Std.HashMap Ty.Key AdtInfo).insert (.lean (.app `L [] [])) lst

def both : AdtInfo := { name := (.lean (.app `T [] [])), deep := false, ctors := [Layout.hplRec 1 [(.obj 0, .sum (.lean (.app `S [] [])))]] }

def sumS : AdtInfo := { name := (.lean (.app `S [] [])), deep := false, ctors := [Layout.leanRec 0 [(.scalar 0 0 .u16, .u16)]], byValue := true }

def adtsT : Std.HashMap Ty.Key AdtInfo := (({} : Std.HashMap Ty.Key AdtInfo).insert (.lean (.app `T [] [])) both).insert (.lean (.app `S [] [])) sumS

#guard Ty.any {} {} (· matches .arr _) (.struct (.lean (.app `s [] [])) (Layout.structRec 0 [(.obj 0, .u8), (.obj 1, .arr .u8)]))
#guard !Ty.any {} { arr := false } (· matches .u16) (.arr .u16)
#guard Ty.any adts {} (· matches .int) (.arr (.adt (.lean (.app `L [] []))))
#guard !Ty.any adts { adt := false } (· matches .int) (.arr (.adt (.lean (.app `L [] []))))
#guard Ty.any adtsT {} (· matches .u16) (.adt (.lean (.app `T [] [])))
#guard !Ty.any adtsT { sum := false } (· matches .u16) (.adt (.lean (.app `T [] [])))
#guard Ty.fold {} {} (fun n _ => n + 1) 0 (.struct (.lean (.app `s [] [])) (Layout.structRec 0 [(.obj 0, .u8), (.obj 1, .arr .u8)])) == 4

#guard (Code.wrapPlain [(1, o, .lit (.nat 1)), (2, o, .var 1)] (.ret 2)).binders.map (·.1) == [1, 2]
#guard (Code.wrapLets [(1, o, true, .lit (.nat 1))] (.ret 1)).binders.map (·.1) == [1]
#guard (sample2.defs.toList.map (·.1)).mergeSort == [1, 2, 3]
#guard (sample2.tyMap.toList.map (·.1)).mergeSort == [1, 2, 3]
#guard sample1.letList.map (·.1) == [1]
#guard (Code.let 1 o false (.pap `f "" 1 []) (.ret 1)).closFns == [`f]

open Lean.IR in
#guard FnBody.callees (.vdecl ⟨1⟩ .object (.fap `f #[]) (.jdecl ⟨1⟩ #[] (.vdecl ⟨2⟩ .object (.pap `g #[]) (.ret (.var ⟨2⟩))) (.ret (.var ⟨1⟩)))) == #[`f, `g]

#guard reprStr (unfoldCalls (fun _ => [(9, o, false, .lit (.nat 3)), (8, o, false, .call `h [])]) (.let 1 o false (.call `f []) (.let 2 o false (.call `g []) (.ret 2)))) ==
  reprStr (Code.let 9 o false (.lit (.nat 3)) (.let 9 o false (.lit (.nat 3)) (.ret 2)) : Code)
#guard ((renameInJp 1 5 sample1).run 0).2 == 1
#guard reprStr ((renameInJp 2 5 (.jp 7 [(3, o)] {} (.ret 2) (.jmp 7 [2]))).run' 0) == reprStr (Code.jp 7 [(3, o)] {} (.ret 5) (.jmp 7 [2]))
