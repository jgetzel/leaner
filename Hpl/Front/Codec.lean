module

public import Hpl.Front.IR
public import Gear.Codec
import Gear.Codec.Derive

public section

namespace Hpl.Codec
open Gear.Codec
open Hpl

def _root_.Hpl.Slot.Of.codecPut {α : Type} (p : α → ByteArray → ByteArray) : Slot.Of α → ByteArray → ByteArray
  | .obj i => putTag 0 ≫ Codec.put i
  | .usize i => putTag 1 ≫ Codec.put i
  | .scalar w o t => putTag 2 ≫ Codec.put w ≫ Codec.put o ≫ p t

def _root_.Hpl.Slot.Of.codecGet {α : Type} (g : Dec α) (n : Nat) : Dec (Slot.Of α) :=
  getTag >>= fun t => match t with
  | 0 => do let i ← Codec.get n; pure (.obj i)
  | 1 => do let i ← Codec.get n; pure (.usize i)
  | 2 => do let w ← Codec.get n; let o ← Codec.get n; let t ← g; pure (.scalar w o t)
  | _ => Dec.fail

derive_codec Ty.Bound Ty.Lean Ty.Key

derive_codec Gear.Layout.Data

def _root_.Hpl.Ty.codecPut : Ty → ByteArray → ByteArray
  | .bool => putTag 0 | .u8 => putTag 1 | .u16 => putTag 2 | .u32 => putTag 3 | .u64 => putTag 4 | .usize => putTag 5
  | .f64 => putTag 6 | .f32 => putTag 7 | .obj => putTag 8 | .int => putTag 9
  | .struct nm r =>
      let h := r.leanHdr
      (if r.plc == Layout.plainPlc then putTag 10 else putTag 15 ≫ Codec.put r.plc) ≫ Codec.put nm ≫ Codec.put r.cidx ≫ Codec.put h.objs ≫ Codec.put h.usize ≫ Codec.put h.ssize ≫ Codec.put r.params ≫
      fun b => r.fields.foldl (fun b y => Ty.codecPut y.2 (Slot.Of.codecPut (fun _ => id) y.1 b)) (putNat r.fields.length b)
  | .arr e => putTag 11 ≫ Ty.codecPut e
  | .adt nm => putTag 12 ≫ Codec.put nm
  | .sum nm => putTag 13 ≫ Codec.put nm
  | .u128 => putTag 14

def _root_.Hpl.Ty.codecGetStruct (rec : Dec Ty) (n : Nat) (p : Rec.Plc) : Dec Ty := do
  let nm ← Codec.get n; let c ← Codec.get n; let s ← Codec.get n; let u ← Codec.get n; let ss ← Codec.get n
  let ps : List Nat ← Codec.get n
  let fs ← getList (getPair (Slot.Of.codecGet (pure ()) n) rec)
  let fs := fs.map fun (l, t) => (l.withTy t, t)
  let r := { (if nm matches .fixed .. then Layout.fixedRec fs else Layout.structRec c fs) with plc := p, params := ps }
  if r.cidx == c && r.leanHdr == ⟨s, u, ss⟩ then pure (.struct nm r) else Dec.fail

@[inline] def _root_.Hpl.Ty.codecGetK (rec : Dec Ty) (n t : Nat) : Dec Ty :=
  match t with
  | 0 => pure .bool | 1 => pure .u8 | 2 => pure .u16 | 3 => pure .u32 | 4 => pure .u64 | 5 => pure .usize
  | 6 => pure .f64 | 7 => pure .f32 | 8 => pure .obj | 9 => pure .int
  | 10 => Ty.codecGetStruct rec n Layout.plainPlc
  | 15 => do let p ← Codec.get n; Ty.codecGetStruct rec n p
  | 11 => do let e ← rec; pure (.arr e)
  | 12 => do let nm ← Codec.get n; pure (.adt nm)
  | 13 => do let nm ← Codec.get n; pure (.sum nm)
  | 14 => pure .u128
  | _ => Dec.fail

def _root_.Hpl.Ty.codecGet : Nat → Dec Ty
  | 0 => Dec.fail
  | n + 1 => getTag >>= fun t => Ty.codecGetK (Ty.codecGet n) n t

instance : Codec Ty := ⟨Ty.codecPut, Ty.codecGet⟩

instance : Codec Slot := ⟨Slot.Of.codecPut Codec.put, fun n => Slot.Of.codecGet (Codec.get n) n⟩

derive_codec SVal

instance : Codec Rec :=
  ⟨fun r => Codec.put r.lean ≫ Codec.put r.fields ≫ Codec.put r.plc ≫ Codec.put r.params,
   fun n => do pure { lean := ← Codec.get n, fields := ← Codec.get n, plc := ← Codec.get n, params := ← Codec.get n }⟩

derive_codec Lit AdtInfo CArg CRet

def _root_.Hpl.Place.LTy.codecPut : Place.LTy → ByteArray → ByteArray
  | .scalar => putTag 0 | .leaf => putTag 1 | .any => putTag 3 | .never => putTag 8
  | .fn ps r => putTag 2 ≫ (fun b => ps.foldl (fun b y => Place.LTy.codecPut y b) (putNat ps.length b)) ≫ Place.LTy.codecPut r
  | .data nm as => putTag 4 ≫ Codec.put nm ≫ fun b => as.foldl (fun b y => Place.LTy.codecPut y b) (putNat as.length b)
  | .array e => putTag 5 ≫ Place.LTy.codecPut e
  | .var i as => putTag 6 ≫ Codec.put i ≫ fun b => as.foldl (fun b y => Place.LTy.codecPut y b) (putNat as.length b)
  | .lam k e => putTag 7 ≫ Codec.put k ≫ Place.LTy.codecPut e

@[inline] def _root_.Hpl.Place.LTy.codecGetK (rec : Dec Place.LTy) (n t : Nat) : Dec Place.LTy :=
  match t with
  | 0 => pure .scalar | 1 => pure .leaf | 3 => pure .any | 8 => pure .never
  | 2 => do let ps ← getList rec; let r ← rec; pure (.fn ps r)
  | 4 => do let nm ← Codec.get n; let as ← getList rec; pure (.data nm as)
  | 5 => do let e ← rec; pure (.array e)
  | 6 => do let i ← Codec.get n; let as ← getList rec; pure (.var i as)
  | 7 => do let k ← Codec.get n; let e ← rec; pure (.lam k e)
  | _ => Dec.fail

def _root_.Hpl.Place.LTy.codecGet : Nat → Dec Place.LTy
  | 0 => Dec.fail
  | n + 1 => getTag >>= fun t => Place.LTy.codecGetK (Place.LTy.codecGet n) n t

instance : Codec Place.LTy := ⟨Place.LTy.codecPut, Place.LTy.codecGet⟩

derive_codec AOp Boundary.Site Conversion.Edge Conversion.Op Conversion.End Conversion

derive_codec Src Place.LField Place.LData Place.ObjectFacts Place.Facts Place.Hint Place.TL Ty.Data

derive_codec ExtKind Mode ExtParam CatLeaf ExtFn ArithOp LateOp FuseOp LbOp DropWin DropOp CatOp Cont ExclW ExclOp FlatSig CloTarget CloOp HplOp WideOp Operand Conv.Mode Conv Expr JpSrc JpContract Code

derive_codec Made.Fusion Made

derive_codec Baked.Ref Baked.Obj Baked

derive_codec Decl.Global Decl.BodyFacts Decl.JoinDriver Decl.ParDriver Decl.SlotPlan Decl.Facts

derive_codec Decl.WriteAuthority Decl.WriteOp Decl.Write

instance : Codec Decl.Writes :=
  ⟨fun w => Codec.put w.rows, fun n => do
    let some w := Decl.Writes.ofRows? (← Codec.get n) | Dec.fail
    return w⟩

instance : Codec Decl.Releases :=
  ⟨fun r => Codec.put r.rows, fun n => do
    let some r := Decl.Releases.ofRows? (← Codec.get n) | Dec.fail
    return r⟩

derive_codec ShapeFact Decl.Param Decl CbLib Callback DropField DropCtor DropTy TypeRow HeadSlot HeadCtor HeadInd TypeHead ProgramData

instance : Codec Program :=
  ⟨fun p => Codec.put p.toProgramData, fun n => do
    match Program.ofData (← Codec.get n) with
    | .ok p => pure p
    | .error _ => Dec.fail⟩

end Hpl.Codec
