module

public import Lean.Data.Json.FromToJson.Basic
public import Lean.Expr
public import Hpl.Front.IR.Decl

public section

namespace Hpl.KeyJson
open Lean

private def comps : Name → List Json
  | .anonymous => []
  | .str p s => comps p ++ [Json.str s]
  | .num p n => comps p ++ [Json.num n]

def name (n : Name) : Json := Json.arr (comps n).toArray

def nameOf? (j : Json) : Option Name := do
  let cs ← j.getArr?.toOption
  cs.foldlM (init := Name.anonymous) fun p c => match c with
    | .str s => some (.str p s)
    | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some (.num p n.mantissa.toNat) else none
    | _ => none

scoped instance (priority := high) nameJ : ToJson Name := ⟨name⟩
scoped instance u32J : ToJson UInt32 := ⟨fun n => toJson n.toNat⟩
scoped instance u16J : ToJson UInt16 := ⟨fun n => toJson n.toNat⟩
scoped instance u8J : ToJson UInt8 := ⟨fun n => toJson n.toNat⟩

private def level : Level → Json
  | .zero => Json.str "z"
  | .succ l => Json.arr #["s", level l]
  | .max a b => Json.arr #["max", level a, level b]
  | .imax a b => Json.arr #["imax", level a, level b]
  | .param n => Json.arr #["p", name n]
  | .mvar m => Json.arr #["m", name m.name]

private def syn : Syntax → Json
  | .missing => Json.str "missing"
  | .node _ k args => Json.arr #["node", name k, Json.arr (args.map syn)]
  | .atom _ v => Json.arr #["atom", v]
  | .ident _ raw v pre => Json.arr #["ident", raw.toString, name v, Json.arr (pre.toArray.map fun
      | .namespace ns => Json.arr #["ns", name ns]
      | .decl n fs => Json.arr #["decl", name n, toJson fs])]

private def dataValue : DataValue → Json
  | .ofString s => Json.arr #["str", s]
  | .ofBool b => Json.arr #["bool", b]
  | .ofName n => Json.arr #["name", name n]
  | .ofNat n => Json.arr #["nat", n]
  | .ofInt i => Json.arr #["int", toJson i]
  | .ofSyntax s => Json.arr #["syntax", syn s]

private def binderInfo : BinderInfo → Json
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

def expr : Lean.Expr → Json
  | .bvar i => Json.arr #["bvar", i]
  | .fvar f => Json.arr #["fvar", name f.name]
  | .mvar m => Json.arr #["mvar", name m.name]
  | .sort l => Json.arr #["sort", level l]
  | .const n ls => Json.arr #["const", name n, Json.arr (ls.toArray.map level)]
  | .app f a => Json.arr #["app", expr f, expr a]
  | .lam n t b bi => Json.arr #["lam", name n, expr t, expr b, binderInfo bi]
  | .forallE n t b bi => Json.arr #["pi", name n, expr t, expr b, binderInfo bi]
  | .letE n t v b nd => Json.arr #["let", name n, expr t, expr v, expr b, nd]
  | .lit (.natVal n) => Json.arr #["nat", n]
  | .lit (.strVal s) => Json.arr #["str", s]
  | .mdata d e => Json.arr #["mdata", Json.arr (d.entries.toArray.map fun pa => Json.arr #[name pa.1, dataValue pa.2]), expr e]
  | .proj s i e => Json.arr #["proj", name s, i, expr e]

def bag (xs : Array Json) : Json := Json.arr (xs.qsort (fun a b => a.compress < b.compress))

end Hpl.KeyJson

namespace Hpl
open Lean Hpl.KeyJson

def Slot.Of.atJson {α : Type} : Slot.Of α → Json
  | .obj i => Json.mkObj [("obj", Json.mkObj [("i", toJson i)])]
  | .usize i => Json.mkObj [("usize", Json.mkObj [("i", toJson i)])]
  | .scalar w o _ => Json.mkObj [("scalar", Json.mkObj [("words", toJson w), ("off", toJson o)])]

instance : ToJson Ty.Key := ⟨fun k => toJson k.render⟩

deriving instance ToJson for CAbi, Order

mutual
def Ty.json : Ty → Json
  | .bool => toJson "bool" | .u8 => toJson "u8" | .u16 => toJson "u16" | .u32 => toJson "u32" | .u64 => toJson "u64"
  | .usize => toJson "usize" | .f64 => toJson "f64" | .f32 => toJson "f32" | .obj => toJson "obj" | .int => toJson "int"
  | .struct n r =>
    let h := r.leanHdr
    Json.mkObj [("struct", Json.mkObj ([("name", toJson n), ("cidx", toJson r.cidx), ("size", toJson h.objs), ("usize", toJson h.usize),
      ("ssize", toJson h.ssize), ("fields", Json.arr (Ty.jsonFields r.fields).toArray)] ++
      (if r.plc == Layout.plainPlc then [] else [("order", toJson r.order), ("planar", toJson r.planar)]) ++
      if r.params.isEmpty then [] else [("params", toJson r.params)]))]
  | .arr e => Json.mkObj [("arr", Json.mkObj [("elem", Ty.json e)])]
  | .adt n => Json.mkObj [("adt", Json.mkObj [("name", toJson n)])]
  | .sum n => Json.mkObj [("sum", Json.mkObj [("name", toJson n)])]
  | .u128 => toJson "u128"
def Ty.jsonFields : List (Slot × Ty) → List Json
  | [] => []
  | (l, t) :: fs => Json.arr #[l.atJson, Ty.json t] :: Ty.jsonFields fs
end

instance : ToJson Ty := ⟨Ty.json⟩

mutual
private def SVal.json : SVal → Json
  | .scalar n => Json.mkObj [("scalar", Json.mkObj [("n", toJson n)])]
  | .ctor c fs => Json.mkObj [("ctor", Json.mkObj [("cidx", toJson c), ("fs", Json.arr (SVal.jsonAll fs).toArray)])]
  | .clo f s n fs =>
    Json.mkObj [("clo", Json.mkObj [("fn", toJson f), ("sym", toJson s), ("arity", toJson n), ("fixed", Json.arr (SVal.jsonAll fs).toArray)])]
  | .str s => Json.mkObj [("str", Json.mkObj [("s", toJson s)])]
private def SVal.jsonAll : List SVal → List Json
  | [] => []
  | v :: vs => SVal.json v :: SVal.jsonAll vs
end

private instance : ToJson SVal := ⟨SVal.json⟩

private instance : ToJson Operand := ⟨fun a => if a.cast.isSome then Json.mkObj [("cast", toJson a.var)] else toJson a.var⟩
deriving instance ToJson for Slot.Of, LeanForm

instance : ToJson Rec := ⟨fun r => Json.mkObj ([("lean", toJson r.lean), ("fields", toJson r.fields), ("order", toJson r.order), ("planar", toJson r.planar)] ++
  if r.params.isEmpty then [] else [("params", toJson r.params)])⟩

deriving instance ToJson for Lit, Ty.Bound, Ty.Lean, AOp, CArg, Boundary.Site, Conversion.Edge, Conversion.Op, Conversion.End, Conversion

deriving instance ToJson for Ty.Data, Place.LTy, Place.LField, Place.LData, Src, Place.ObjectFacts, Place.Facts, Place.Hint, Place.TL, AdtInfo, CRet, CbLib, ExtKind, Mode, ExtParam,
  CatLeaf, ExtFn, ArithOp, LateOp, FuseOp, LbOp, DropWin, DropOp, CatOp, Cont, ExclW, ExclOp, FlatSig, CloTarget, CloOp, HplOp, WideOp, Conv.Mode, Conv, Expr, JpSrc, JpContract

private def Code.json (c : Code) : Json := Code.para (fun _ fc => match fc with
  | .let x t _ e k => Json.mkObj [("let", Json.mkObj [("x", toJson x), ("ty", toJson t), ("e", toJson e), ("k", k)])]
  | .jp j ps ct b k => Json.mkObj [("jp", Json.mkObj [("j", toJson j), ("params", toJson ps), ("ct", toJson ct), ("body", b), ("k", k)])]
  | .jmp j xs => Json.mkObj [("jmp", Json.mkObj [("j", toJson j), ("args", toJson xs)])]
  | .cases x alts d =>
    Json.mkObj [("cases", Json.mkObj [("x", toJson x), ("alts", Json.arr (alts.map fun p => Json.arr #[toJson p.1, p.2]).toArray), ("dflt", d.getD Json.null)])]
  | .ret x => Json.mkObj [("ret", Json.mkObj [("x", toJson x)])]
  | .unreachable => toJson "unreachable"
  | .inc x n k => Json.mkObj [("inc", Json.mkObj [("x", toJson x), ("n", toJson n), ("k", k)])]
  | .dec x k => Json.mkObj [("dec", Json.mkObj [("x", toJson x), ("k", k)])]) c

private instance : ToJson Code := ⟨Code.json⟩

deriving instance ToJson for Made.Fusion, Made

private instance : ToJson ByteArray := ⟨fun b => toJson (b.toList.map (·.toNat))⟩

deriving instance ToJson for Baked.Ref, Baked.Obj, Baked

deriving instance ToJson for Decl.BodyFacts, Decl.JoinDriver, Decl.ParDriver, Decl.SlotPlan, Decl.Facts

deriving instance ToJson for Decl.WriteAuthority, Decl.WriteOp, Decl.Write

instance : ToJson Decl.Writes := ⟨fun w => toJson w.rows⟩

instance : ToJson Decl.Releases := ⟨fun r => toJson r.rows⟩

deriving instance ToJson for ShapeFact, DropField, DropCtor, DropTy, Decl.Param, Decl, Callback, TypeRow, HeadSlot, HeadCtor, HeadInd, TypeHead, ProgramData

instance : ToJson Program := ⟨fun p => toJson p.toProgramData⟩

end Hpl
