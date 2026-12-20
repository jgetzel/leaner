module

public import Hpl.Driver.Goals
public import Hpl.Spec.Wf
public import Hpl.Pass.Hoist
import all Hpl.Driver.Pipeline

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageExtractSpec : Prop :=
  StageRefines Passes.extract

def StageUniqueCheckSpec : Prop :=
  StageRefines Passes.uniqueCheck

def SafeExtractSpec : Prop :=
  StageSafe Passes.extract

def SafeUniqueCheckSpec : Prop :=
  StageSafe Passes.uniqueCheck

def WfStepsSpec : Prop :=
  ∀ (c : Cfg) (p0 q : Program) (tr : Array Snap), pipeline c p0 = .ok (q, tr) →
      ∀ i, i < tr.size → Wf.WellFormed (Snap.at tr i).prog ∧
        ((Snap.at tr i).phase.narrowed = false → Wf.Unnarrowed (Snap.at tr i).prog)

def RunTraceSpec : Prop :=
  ∀ {c : Cfg} {p0 q : Program} {tr : Array Snap} (h : pipeline c p0 = .ok (q, tr)), 0 < tr.size ∧ Snap.at tr 0 = { name := "imported", prog := p0 } ∧
      ∀ i j, 0 < i → i < j → j < tr.size → ∃ k k', (Snap.at tr i).pos = some k ∧ (Snap.at tr j).pos = some k' ∧ k < k'

def PhaseNamesSpec : Prop :=
  ∀ {c : Cfg} {p0 q : Program} {tr : Array Snap} (h : pipeline c p0 = .ok (q, tr)) {i : Nat} (hi : i < tr.size), (Snap.at tr i).phase.counted = ((tr.toList.take (i + 1)).map (·.name)).contains "rc-insert" ∧
      (Snap.at tr i).phase.intWord = ((tr.toList.take (i + 1)).map (·.name)).contains "unbox" ∧
      (Snap.at tr i).phase.facts = ((Snap.at tr i).name == "facts") ∧
      (Snap.at tr i).phase.narrowed = ((tr.toList.take (i + 1)).map (·.name)).contains "narrow"

end Hpl.Goals

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def SpanNamed (ns : List String) : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    ∀ i j, i ≤ j → j < tr.size → (∀ l, i < l → l ≤ j → (Snap.at tr l).name ∈ ns) →
      Refines L.entries L.args (L.cx tr i) (L.cx tr j)

def SpanSafeNamed (ns : List String) : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    ∀ i j, i ≤ j → j < tr.size → (∀ l, i < l → l ≤ j → (Snap.at tr l).name ∈ ns) →
      Safe L.entries L.args (L.cx tr i) → Safe L.entries L.args (L.cx tr j)

def HoistSplitSpec : Prop :=
  (StageRefines Passes.uniqueCheck → StageRefines Passes.hoist → SpanNamed [Passes.uniqueCheck.name, Passes.hoist.name]) ∧
    (StageSafe Passes.uniqueCheck → StageSafe Passes.hoist → SpanSafeNamed [Passes.uniqueCheck.name, Passes.hoist.name])

@[no_expose] def UniqueCheckSpec : Prop :=
  ∀ (prm : Passes.UniqueCheckP) (i : Passes.UniqueIn) (p q : Program) (o : Passes.UniqueOut) (log : Array Item),
    (Passes.uniqueCheck.run prm i p).run = (.ok (.out q, o), log) →
    q = if prm.pre.bake then (ConstEval.bakeProgram prm.lib prm.p0 prm.facts0 p prm.pre i.extract.judged.contains).1 else p

end Hpl.Goals

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageSurveySpec : Prop :=
  StageRefines Passes.survey

def SafeSurveySpec : Prop :=
  StageSafe Passes.survey

end Hpl.Goals
