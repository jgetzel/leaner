module

public import Lean.Data.NameMap.Basic
public import Hpl.Front.IR.Decl
public import Hpl.Front.ExprView
public import Hpl.Front.IR.ClosureAbi
import Hpl.Front.Fresh
import Hpl.Front.DeclEq

public section

namespace Hpl
open Lean

local instance (priority := high) strongNat : Hashable Nat :=
  ⟨fun n => if n < 18446744073709551616 then n.toUInt64 else hash (toString n)⟩

mutual
def SVal.hashOf : SVal → UInt64
  | .scalar n => mixHash 0 (hash n)
  | .ctor c fs => mixHash (mixHash 1 (hash c)) (SVal.hashAll 7 fs)
  | .clo f s n fs => mixHash (mixHash (mixHash (mixHash 2 (hash f)) (hash s)) (hash n)) (SVal.hashAll 7 fs)
  | .str s => mixHash 3 (hash s)
def SVal.hashAll (r : UInt64) : List SVal → UInt64
  | [] => r
  | v :: vs => SVal.hashAll (mixHash r (SVal.hashOf v)) vs
end

instance : Hashable SVal := ⟨SVal.hashOf⟩

def plcHash (t : Ty) : UInt64 :=
  Ty.fold {} { adt := false, sum := false } (fun h u => match u with
    | .struct _ r => let h := if r.plc == Layout.plainPlc then h else mixHash h (hash r.plc)
      if r.params.isEmpty then h else mixHash h (hash r.params)
    | _ => h) (hash t) t

local instance (priority := high) plcTy : Hashable Ty := ⟨plcHash⟩

deriving instance Hashable for CArg, Boundary.Site, AOp

deriving instance Hashable for Conversion.Edge, Conversion.Op, Conversion.End, Conversion

deriving instance Hashable for Lit, AdtInfo, CRet, CbLib, ExtKind, Mode, ExtParam,
  CatLeaf, ExtFn, ArithOp, WideOp, LateOp, FuseOp, LbOp, DropWin, DropOp, CatOp, Cont, ExclW, ExclOp, FlatSig, CloTarget, CloOp, HplOp, Conv.Mode, Conv, Expr

deriving instance Hashable for Src, Ty.Data, Place.LField, Place.LData, Place.ObjectFacts, Place.Facts, Place.Hint, Place.TL, JpSrc, JpContract

private def Code.hashOf (c : Code) : UInt64 := Code.para (fun _ fc => match fc with
  | .let x t _ e k => mixHash (mixHash (mixHash (mixHash 0 (hash x)) (hash t)) (hash e)) k
  | .jp j ps ct b k => mixHash (mixHash (mixHash (mixHash (mixHash 1 (hash j)) (hash ps)) (hash ct)) b) k
  | .jmp j xs => mixHash (mixHash 2 (hash j)) (hash xs)
  | .cases x alts d => mixHash (mixHash (mixHash 3 (hash x)) (alts.foldl (fun r p => mixHash r (mixHash (hash p.1) p.2)) 7)) (match d with
    | none => 11
    | some h => mixHash h 13)
  | .ret x => mixHash 4 (hash x)
  | .unreachable => 5
  | .inc x n k => mixHash (mixHash (mixHash 6 (hash x)) (hash n)) k
  | .dec x k => mixHash (mixHash 7 (hash x)) k) c

private instance : Hashable Code := ⟨Code.hashOf⟩

deriving instance Hashable for Decl.BodyFacts, Decl.JoinDriver, Decl.ParDriver, Decl.SlotPlan, Decl.Facts

deriving instance Hashable for Decl.WriteAuthority, Decl.WriteOp, Decl.Write

instance : Hashable Decl.Writes := ⟨fun w => hash w.rows⟩

instance : Hashable Decl.Releases := ⟨fun r => hash r.rows⟩

deriving instance Hashable for ShapeFact, DropField, DropCtor, DropTy, Decl.Param, Decl, Callback, TypeRow, HeadSlot, HeadCtor, HeadInd, TypeHead, ProgramData

instance : Hashable Program := ⟨fun p => hash p.toProgramData⟩

def addNameAndPrefixes (s : NameSet) (n : Name) : NameSet := Id.run do
  let mut s := s
  let mut m := n
  while !m.isAnonymous && !s.contains m do
    s := s.insert m
    m := m.getPrefix
  return s

@[specialize] def Decl.foldRefs {α : Type} (d : Decl) (s : α) (add : α → Name → α)
    (flat : Name → Bool) (visit : α → Expr → α) (plans := false) : α := Id.run do
  let ref (s : α) : Expr.NameRole × Name → α
    | (.call, f) => add s f
    | (.prim, f) | (.target, f) => add s f
    | (.pap n, f) | (.clo n, f) =>
      let s := add s f
      let entry := flatEntryName f n
      if flat entry then add s entry else s
  let s := d.bakedClosures.foldl (fun ns (n, _, _) => add ns n) s
  return d.body.fold (fun s n => match n with
    | .let _ _ _ e _ =>
      let s := match e with
        | .op (.clo o@(.call _)) _ => add s o.ext.name
        | .conv c _ => if plans then c.refs.foldl add s else s
        | _ => catchall% s
      visit (e.refs.foldl ref s) e
    | _ => catchall% s) (add s d.name)

@[specialize] def Decl.collectRefNames (d : Decl) (s : NameSet) (add : NameSet → Name → NameSet)
    (flat : Name → Bool) (plans := false) : NameSet :=
  d.foldRefs s add flat (fun s _ => s) plans

def Decl.refNames (d : Decl) (s : NameSet := {}) (plans := false) : NameSet :=
  d.collectRefNames s addNameAndPrefixes (fun _ => true) plans

def contentNames (old : NameSet) (ds : List Decl) : List Decl × Std.HashMap Name Name × List Name := Id.run do
  let fresh := ds.filter (!old.contains ·.name)
  if fresh.isEmpty then return (ds, {}, [])
  let isNew : NameSet := fresh.foldl (·.insert ·.name) {}
  let counter : Std.HashMap Name (Name × Made.Fusion) := fresh.foldl (init := {}) fun m d => match d.made with
    | (b, .fusion k _) :: _ => m.insert d.name (b, k)
    | _ => m
  let place (n : Name) : Name := if isNew.contains n then `_hpl_self else n
  let tag : Made → Made
    | .fusion k _ => .other k.tag
    | t => t
  let bare (d : Decl) : Decl := d.mapTL fun _ t => { t with facts := { t.facts with name := none, src := t.facts.src.filter (·.assume.isSome) } }
  let h0 : Std.HashMap Name UInt64 := fresh.foldl (init := {}) fun m d =>
    m.insert d.name (hash (bare { Fresh.renRefs place d with name := .anonymous, made := d.made.map fun (b, t) => (place b, tag t) }))
  let deps : Std.HashMap Name (List Name) := fresh.foldl (init := {}) fun m d =>
    let base := match counter[d.name]? with | some (b, _) => [b] | none => []
    m.insert d.name ((base ++ d.made.map (·.1) ++ (Decl.refNames d (plans := true)).toList).filter fun n => n != d.name && isNew.contains n)
  let classes (h : Std.HashMap Name UInt64) : Nat := (h.fold (fun (s : Std.HashSet UInt64) _ v => s.insert v) {}).size
  let mut h := h0
  for _ in [0:fresh.length] do
    let h' : Std.HashMap Name UInt64 := h0.fold (init := {}) fun m n v =>
      m.insert n ((deps.getD n []).foldl (fun a q => mixHash a (h.getD q 0)) (mixHash v 7))
    let same := classes h' == classes h
    h := h'
    if same then break
  let derived : Std.HashMap Name (Name × Made) := fresh.foldl (init := {}) fun m d => match d.made with
    | (b, t) :: _ =>
      let n0 := t.name b
      if !counter.contains d.name && (d.name == n0 || d.name.getPrefix == n0 && d.name.isNum) then m.insert d.name (b, t) else m
    | [] => m
  let rec ren (fuel : Nat) (n : Name) : Name :=
    match fuel with
    | 0 => n
    | fuel + 1 => match counter[n]?, derived[n]? with
      | some (b, k), _ => (Made.fusion k (h.getD n 0).toNat).name (ren fuel b)
      | none, some (b, t) => t.name (ren fuel b)
      | none, none => match n with
        | .str p s => .str (ren fuel p) s
        | .num p i => .num (ren fuel p) i
        | .anonymous => .anonymous
  let map : Std.HashMap Name Name := fresh.foldl (init := {}) fun m d =>
    let n := ren (d.name.components.length + fresh.length) d.name
    if n == d.name then m else m.insert d.name n
  let r (n : Name) : Name := map.getD n n
  let rec lineage (child : Name) : List (Name × Made) → List (Name × Made)
    | [] => []
    | (b, t) :: ts =>
      let role := match counter[child]? with
        | some (_, k) => Made.fusion k (h.getD child 0).toNat
        | none => t
      (r b, role) :: lineage b ts
  let renamed := fun (d : Decl) => { Fresh.renRefs r d with name := r d.name, made := lineage d.name d.made }
  if map.isEmpty then return (ds, map, [])
  let mut seen : Std.HashMap Name (Decl × Name) := {}
  let mut clash : List Name := []
  let mut out : Array Decl := #[]
  for d in ds do
    let e := renamed d
    match seen[e.name]? with
    | some (q, n) => if !(DeclEq.instBEqDecl.beq (bare q) (bare e)) then clash := .str (.str e.name n.toString) d.name.toString :: clash
    | none =>
      seen := seen.insert e.name (e, d.name)
      out := out.push e
  return (out.toList, map, clash.reverse)

end Hpl
