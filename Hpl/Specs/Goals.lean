module

public import Hpl.Back.EmitC.Program
public import Hpl.Driver.Goals
public import HplRt

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def CapstoneSpec : Prop :=
  Capstone

def CapstoneTestSpec : Prop :=
  ∀ t, t.onlyRemovesRefusals → ∀ c L p0 q tr, Admitted c L p0 → pipelineWith t c p0 = .ok (q, tr) →
      Refines L.entries L.args (L.cx tr 0) (L.cx tr (tr.size - 1))

def CapstoneDivergesSpec : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 →
      pipeline c p0 = .ok (q, tr) → KeepsDivergence L.entries L.args (L.cx tr 0) (L.cx tr (tr.size - 1))

def CapstonePanicsSpec : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 →
      pipeline c p0 = .ok (q, tr) → RefinesPanics L.entries L.args (L.cx tr 0) (L.cx tr (tr.size - 1))

def FinalSafeSpec : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 →
      pipeline c p0 = .ok (q, tr) → Safe L.entries L.args (L.cx tr 0) → ∀ f args, L.entries f → L.args f args → ∀ s n,
        (∀ e, (run (L.cx tr (tr.size - 1)) f args s n).result = .error e → e = .fuel ∨ ∃ w, e = .refused w) ∧
        (∀ o, (run (L.cx tr (tr.size - 1)) f args s n).result = .ok o → (run (L.cx tr (tr.size - 1)) f args s n).leaked = 0)

def FinalCountedSpec : Prop :=
  ∀ (c : Cfg) (p0 q : Program) (tr : Array Snap), pipeline c p0 = .ok (q, tr) →
      ∀ L : LeanSide, (L.cx tr (tr.size - 1)).counted = true

def EmitcRefinesSpec : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap) (symOf : Name → Except String String)
      (e : EmitC.EmitIn) (items : List C.Item), Admitted c L p0 → pipeline c p0 = .ok (q, tr) → EmitC.cItems symOf q e = .ok items → C.Modelled items →
      CRefines L.entries L.args (L.cx tr (tr.size - 1)) (rtOf (L.cx tr (tr.size - 1)) q) items (entryOf (e.symOf symOf) q)
section Runtime

def RtStringGetSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.String.get = @String.Pos.Raw.get

def RtStringGetFastSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], ∀ s p h, HplRt.String.get s p = String.Pos.Raw.get' s p h

def RtStringNextSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.String.next = @String.Pos.Raw.next

def RtStringNextFastSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], ∀ s p h, HplRt.String.next s p = String.Pos.Raw.next' s p h

def RtStringPushSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.String.push = @String.push

def RtStringAppendSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.String.append = @String.append

def RtStringExtractSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], ∀ (s : String) (b e : s.Pos), HplRt.String.extract s b.offset e.offset = String.extract b e

def RtStringExtractRawSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.String.extractRaw = @String.Pos.Raw.extract

def RtStringMkSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.String.mk = @String.ofList

def RtStringOfUSizeSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.String.ofUSize = @USize.repr

def RtStringSetSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.String.set = @String.Pos.Raw.set

def RtStringDecEqSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], ∀ a b, HplRt.String.decEq a b = decide (a = b)

def RtStringLtSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], ∀ a b, HplRt.String.lt a b = decide (a < b)

def RtByteArrayPushSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.ByteArray.push = @ByteArray.push

def RtByteArrayCopySliceSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], ∀ a i b j n e, HplRt.ByteArray.copySlice a i b j n e = ByteArray.copySlice a i b j n e

def RtFloatArrayPushSpec : Prop :=
  ∀ [HplRt.String.Machine] [HplRt.ScalarArray.Machine], @HplRt.FloatArray.push = @FloatArray.push
end Runtime

end Hpl.Goals
