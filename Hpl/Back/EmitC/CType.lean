module

public import Hpl.Spec.C
public import Hpl.Back.C
import Hpl.Back.EmitC.Names
public import Hpl.Back.EmitC.Conv
import Hpl.Back.EmitC.ArrOp
open Gear

public section

open Lean

namespace Hpl.EmitC
open Gen Kit

mutual

partial def refStmts (adts : List AdtInfo) (e : C.Expr) (f : C.Expr → C.Stmt) (fa : C.Expr → C.Stmt := f) : Ty → List C.Stmt
  | .sum m => sumRefs adts m e f
  | .struct _ { fields := fs, .. } => fs.zipIdx.flatMap fun ((_, ft), i) => refStmts adts (.member e s!"f{i}") f fa ft
  | .arr _ => [fa e]
  | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f64) | t@(.f32) | t@(.obj) | t@(.int) | t@(.adt _) | t@(.u128) => (refPaths e t).map f

private partial def sumRefs (adts : List AdtInfo) (n : Ty.Key) (e : C.Expr) (f : C.Expr → C.Stmt) : List C.Stmt :=
  match adts.find? (·.name == n) with
  | none => []
  | some a =>
    let cases := a.vals.zipIdx.filterMap fun (fs, k) =>
      let ss := fs.zipIdx.flatMap fun (ft, i) => refStmts adts (.member (.member (.member e "u") s!"c{k}") s!"f{i}") f f ft
      if ss.isEmpty then none else some (some k, C.Stmt.block (ss ++ [.brk]))
    if cases.isEmpty then [] else [.switch (.member e "tag") (cases ++ [(none, .brk)])]

end




def cValTy (t : Ty) (signed : Bool) : String :=
  match t.cAbi? with
  | some a => s!"struct {a.cname}"
  | none => if signed then ((cTy t).drop 1).toString else cTy t

def cOrder (cs : List Ty) : Except String (List (Ty × CAbi)) := do
  let ns := (cs.filterMap fun t => t.cAbi?.map (t, ·)).toArray
  let idx := List.range ns.size
  let succ (i : Nat) : List Nat := match ns[i]? with
    | some (c, a) => (c.cMembers a).flatMap fun (_, t, _) => idx.filter fun j => ns[j]?.any (·.1.key == t.key)
    | none => []
  let some order := Graph.topo? (Graph.ofNodes succ idx) idx
    | throw "leaner: @[c_layout] structures contain each other by value; C cannot lay them out"
  return order.toList.filterMap (ns[·]?)

private def cMems (t : Ty) (a : CAbi) : String := " ".intercalate ((t.cMembers a).map fun (n, ft, sg) => s!"{cValTy ft sg} {n};")

def cPlaced (lay : Gear.Layout.Data) (t : Ty) : Except String Gear.Layout.Placed :=
  match t.placedOn? lay {} with
  | some (_, _, p) => pure p
  | none => throw s!"leaner: @[c_layout] structure `{t.key}`: hpl has no layout for it on this target"

def structTok (lay : Gear.Layout.Data) (t : Ty) (a : CAbi) : Except String String := do
  let p ← cPlaced lay t
  return s!"hpl_layout_{a.cname}_{CText.hex (hash s!"{cMems t a}|{p.offsets}|{p.size}|{p.align}").toNat}"

def tokTops (ref tok : String) : List C.Top :=
  [.ext (.const .char) tok, .item (.global { scope := .static, attrs := [.used] } (.const (.ptr (.const .char))) ref (some (.addr (.var tok))))]

def cStructDef (lay : Gear.Layout.Data) (t : Ty) (a : CAbi) : Except String (List C.Top) := do
  let c := a.cname
  unless plainC c do throw s!"leaner: @[c_layout] structure `{t.key}`: `{c}` cannot be its C name; rename the structure"
  for (n, _) in a.members do
    unless plainC n do throw s!"leaner: @[c_layout] structure `{t.key}`: field `{n}` cannot be a C member name (not an identifier, a C keyword, or lean_/hpl_); rename it"
  let p ← cPlaced lay t
  let tok ← structTok lay t a
  let st := s!"struct {c}"
  let eq (l : C.Expr) (k : Nat) : C.Expr := .bin .eq l (.lit (.dec k))
  let layout := (a.members.zip p.offsets).foldl (fun e ((n, _), o) => .bin .land e (eq (.call (.var "offsetof") [.raw st, .var n]) o))
    (.bin .land (eq (.sizeof st) p.size) (eq (.call (.var "_Alignof") [.raw st]) p.align))
  let ms := t.cMembers a
  return [C.Top.guarded (.cType c) ([.structDef c (ms.map fun (_, ft, sg) => .named (cValTy ft sg)) (ms.map (·.1)),
    .item (.staticAssert layout s!"hpl: @[c_layout] {t.key}: this C compiler lays it out differently from hpl")] ++ tokTops s!"hpl_ref_{c}" tok)]

def typeProto (lay : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (shares : Ty.Shares) (shaped : Std.HashSet Ty.Key) (t : Ty) : List C.Top :=
  ((Conv.of lay adts shares t shaped).map (·.protos)).getD []

def typeDef (lay : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (shares : Ty.Shares) (shaped : Std.HashSet Ty.Key) (t : Ty) : List C.Top :=
  match Conv.of lay adts shares t shaped, t with
  | some c, _ => match c.shape with
    | .arr env => ArrOp.defs env (fun
        | .box => some (c.arrFn env .box .copy)
        | .unbox => some (c.arrFn env .unbox .copy)
        | .boxm => if c.consume then some (c.arrFn env .box .move) else none
        | .unboxm => if c.consume then some (c.arrFn env .unbox .move) else none
        | _ => none) ++ c.identityFns
    | .record .. | .sum _ | .heap _ => c.fns
  | none, .adt n | none, .sum n | none, .struct n _ => [.error s!"hpl: no layout for {n}"]
  | none, .bool | none, .u8 | none, .u16 | none, .u32 | none, .u64 | none, .usize | none, .f64 | none, .f32 | none, .obj | none, .int | none, .arr _ | none, .u128 => []

end Hpl.EmitC
