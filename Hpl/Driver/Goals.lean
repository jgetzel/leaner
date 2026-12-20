module

public import Hpl.Spec.Goals
public import Hpl.Driver.Pipeline

public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

abbrev LeanSide.ctx0 (L : LeanSide) (tr : Array Snap) (i : Nat) : Ctx :=
  let s := Snap.at tr i
  { decls := declMap (if s.phase.facts then s.prog.decls.map Oracle.objShapes else s.prog.decls), aux := L.aux,
    exts := tr.foldl (fun m s => s.prog.exts.foldl (fun m e => m.insert e.name e) m) L.exts,
    adts := (tr.foldl (fun l s => l ++ s.prog.adts) []).foldl (fun m a => m.insert a.name a) {},
    prims := L.prims, raw := rawTab, counted := s.phase.counted, intWord := s.phase.intWord,
    facts := s.phase.facts }

def LeanSide.cx (L : LeanSide) (tr : Array Snap) (i : Nat) : Ctx :=
  let ini := initialise (L.ctx0 tr 0)
  { L.ctx0 tr i with heap0 := ini.heap0, consts0 := ini.consts0 }

abbrev Capstone : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    Refines L.entries L.args (L.cx tr 0) (L.cx tr (tr.size - 1))

def StageAt (k : Nat) : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    ∀ i, i + 1 < tr.size → (Snap.at tr (i + 1)).pos = some k → Refines L.entries L.args (L.cx tr i) (L.cx tr (i + 1))

def SafeAt (k : Nat) : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    ∀ i, i + 1 < tr.size → (Snap.at tr (i + 1)).pos = some k → Safe L.entries L.args (L.cx tr i) →
      Safe L.entries L.args (L.cx tr (i + 1))

def checked (chk : Program → Casts) (cx : Ctx) (P : Program) : Ctx := { cx with casts := some (chk P) }

def CastsAt (chk : Program → Casts) (k : Nat) : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    ∀ i, i + 1 < tr.size → (Snap.at tr (i + 1)).pos = some k →
      Safe L.entries L.args (checked chk (L.cx tr i) (Snap.at tr i).prog) →
      Safe L.entries L.args (checked chk (L.cx tr (i + 1)) (Snap.at tr (i + 1)).prog)

def StageNamed (n : String) : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    ∀ i, i + 1 < tr.size → (Snap.at tr (i + 1)).name = n → Refines L.entries L.args (L.cx tr i) (L.cx tr (i + 1))

def SafeNamed (n : String) : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    ∀ i, i + 1 < tr.size → (Snap.at tr (i + 1)).name = n → Safe L.entries L.args (L.cx tr i) →
      Safe L.entries L.args (L.cx tr (i + 1))

def CastsNamed (chk : Program → Casts) (n : String) : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
    ∀ i, i + 1 < tr.size → (Snap.at tr (i + 1)).name = n →
      Safe L.entries L.args (checked chk (L.cx tr i) (Snap.at tr i).prog) →
      Safe L.entries L.args (checked chk (L.cx tr (i + 1)) (Snap.at tr (i + 1)).prog)

def StageRefines {In Out : Type} {a b : Phase} (P : Pass In Out a b) : Prop := StageNamed P.name
def StageSafe {In Out : Type} {a b : Phase} (P : Pass In Out a b) : Prop := SafeNamed P.name
def StageCasts {In Out : Type} {a b : Phase} (chk : Program → Casts) (P : Pass In Out a b) : Prop := CastsNamed chk P.name

end Hpl.Goals
