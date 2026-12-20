module

public import Hpl.Front.IR.Decl
import Hpl.Front.CodeKit
import Hpl.Pass.VersionBase

public section

open Lean

namespace Hpl.EmitC

structure DeclIndex where
  tls : Std.HashMap Var Place.TL := {}
  keys : Std.HashMap Var Ty.Lean := {}
  defs : Std.HashMap Var Expr := {}
  tokens : Std.HashSet Var := {}
  repeatedJps : Std.HashSet JoinId := {}
  loopJps : Std.HashSet JoinId := {}
  jpArgs : Thunk (Std.HashMap Var (List Var))

private def DeclIndex.bind (i : DeclIndex) (x : Var) (t : Place.TL) : DeclIndex :=
  { i with tls := i.tls.insertIfNew x t, keys := i.keys.insert x t.key }

private def DeclIndex.of (d : Decl) (f : Decl.Facts) : DeclIndex :=
  let i : DeclIndex := {
    jpArgs := Thunk.mk fun _ => Version.jpArgs d.body
    loopJps := Std.HashSet.ofList f.body.loopJps }
  let i := d.formals.foldl (fun i p => i.bind p.x p.tl) i
  (d.body.fold (fun (i, seen) c => match c with
    | .let x t _ e _ =>
      let tokens := if e matches .reset .. then i.tokens.insert x else i.tokens
      ({ i with tls := i.tls.insertIfNew x t, keys := i.keys.insert x t.key, defs := i.defs.insert x e, tokens }, seen)
    | .jp j .. =>
      let i := c.binderStep DeclIndex.bind i
      if seen.contains j then ({ i with repeatedJps := i.repeatedJps.insert j }, seen)
      else (i, seen.insert j)
    | _ => catchall% (i, seen)) (i, ({} : Std.HashSet JoinId))).1

structure DeclInput where
  private mk ::
  decl : Decl
  facts : Decl.Facts
  valid : decl.facts = some facts
  private indexThunk : Thunk DeclIndex

def DeclInput.of (d : Decl) : Except String DeclInput := match h : d.facts with
  | some f => .ok ⟨d, f, h, Thunk.mk fun _ => DeclIndex.of d f⟩
  | none => .error s!"leaner: internal: `{d.name}` has no declaration facts: the emitfacts pass did not run on it (Hpl/Pass/DeclFacts.lean)"

def DeclInput.index (i : DeclInput) : DeclIndex := i.indexThunk.get

def declTys (d : Decl) : List Ty :=
  (Place.lays (d.params ++ Code.binders d.body)).map (·.2) ++ [d.ret.lay] ++ exprTys d.body
where
  exprTys (c : Code) : List Ty := c.collect fun
    | .let _ _ _ e _ => match e with
      | .conv c _ => [c.src, c.dst].filter (· != .obj)
      | .op (.arr _ e) _ => [.arr e]
      | .lit _ | .var _ | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => []
    | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => []

section

local instance : BEq Ty := ⟨Ty.sameStorage⟩

structure TyTab where
  arr : Array Ty := #[]
  private seen : Std.HashSet Ty := {}
  adts : Std.HashMap Ty.Key AdtInfo := {}

def TyTab.ofAdts (adts : List AdtInfo) : TyTab := { adts := adts.foldl (fun m a => m.insertIfNew a.name a) {} }

def TyTab.has (s : TyTab) (t : Ty) : Bool := s.seen.contains t

def TyTab.push (s : TyTab) (t : Ty) : TyTab :=
  let (found, seen) := s.seen.containsThenInsert t
  { s with arr := if found then s.arr else s.arr.push t, seen }

end

partial def addTy (s : TyTab) (t : Ty) : TyTab :=
  match t with
  | .struct _ { fields := fs, .. } =>
    if s.has t then s else (fs.foldl (fun s (_, f) => addTy s f) s).push t
  | .arr e =>
    if s.has t then s else (addTy s e).push t
  | .sum n =>
    if s.has t then s else
    let fs := ((s.adts[n]?).map fun a => a.byValueTys).getD []
    (fs.foldl addTy s).push t
  | .adt n =>
    if s.has t then s else
    let fs := ((s.adts[n]?).map fun a => a.fieldTys).getD []
    let s := (fs.filter (· matches .struct ..)).foldl addTy s
    fs.foldl addTy (s.push t)
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => s

end Hpl.EmitC
