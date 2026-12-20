module

public import Hpl.Spec.Goals
public import Hpl.Driver.Goals
public import Hpl.Back.EmitC.Program

public section

namespace Hpl.Goals
open Lean Hpl Hpl.Interp Hpl.Pipeline

def CModelledSpec : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap) (symOf : Name → Except String String) (e : EmitC.EmitIn) (items : List C.Item),
    Admitted c L p0 → pipeline c p0 = .ok (q, tr) → EmitC.cItems symOf q e = .ok items → C.Modelled items →
    ∀ f args sym bs, L.entries f → L.args f args → entryOf (e.symOf symOf) q f = some (sym, bs) → ∀ steps fuel w,
      (C.run (C.Item.fns items) (rtOf (L.cx tr (tr.size - 1)) q) (L.cx tr (tr.size - 1)).heap0 (L.cx tr (tr.size - 1)).consts0
        sym bs args steps fuel).result ≠ .error (.unmodelled w)

end Hpl.Goals
