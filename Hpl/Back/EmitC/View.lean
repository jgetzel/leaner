module

public import Hpl.Spec.C
public import Hpl.Back.EmitC.Names
public import Hpl.Back.EmitC.Facts
import Hpl.Front.IRKey
import Hpl.Front.Fresh
import Hpl.Front.Par
import Hpl.Front.PrimSym
public import Hpl.Pass.Report
import Gear.Codec.Derive
public import Hpl.Front.Codec

public section

open Lean

namespace Hpl.EmitC

structure Shared extends EmitOpts where
  adts : List AdtInfo
  split : Bool
  poolGive : Bool := false
  keepAbi : List Name := []
  deriving Hashable

def Shared.keepsAbi (c : Shared) (d : Decl) : Bool :=
  d.flatOf?.isSome || (Par.kind? d).isSome || (Par.job? d).isSome || (d.madeAs .ffi).isSome ||
    c.keepAbi.contains d.name || (d.madeAs .hpl).any c.keepAbi.contains

structure Callee where
  params : List (Var × Ty)
  ret : Ty
  borrowed : List Var
  nats : List Var
  io : Option Var
  keepsAbi : Bool
  assumes : Bool
  internal : Bool
  hpl : Option Name
  refined : Bool
  pap : PapEntry

def Callee.of (s : Shared) (input : DeclInput) : Callee :=
  let d := input.decl
  { params := Place.lays d.params, ret := d.ret.lay, borrowed := d.borrowed, nats := d.nats
    io := input.facts.io, keepsAbi := s.keepsAbi d, assumes := !d.assumed.isEmpty, internal := d.internal
    hpl := d.madeAs .hpl, refined := (d.madeAs .refined).isSome, pap := papEntry d }

def Callee.flatSig (c : Callee) : List Ty × Ty := ((c.params.drop 1).map (·.2), c.ret)

abbrev Callees := Std.HashMap Name (List Callee)

def calleeIndex (s : Shared) (ds : List DeclInput) : Callees :=
  ds.reverse.foldl (fun m d => m.insert d.decl.name (Callee.of s d :: m.getD d.decl.name [])) {}

structure PrimitiveView where
  exts : List ExtFn
  providers : List Name

inductive HookKey where
  | binding (x : Var)
  | inc (x : Var)
  | dec (x : Var)
  | jump (j : JoinId)
  deriving BEq, Hashable

def HookKey.of : Code → Option HookKey
  | .let x .. => some (.binding x)
  | .inc x .. => some (.inc x)
  | .dec x .. => some (.dec x)
  | .jmp j [] => some (.jump j)
  | .jmp .. | .jp .. | .cases .. | .ret _ | .unreachable => none

structure Profile where
  base : Nat
  sites : List (HookKey × List Report.Finding.Kind)

def Profile.of (base : Nat) (fs : Array Report.Finding) : Profile :=
  let kinds := fs.foldr (init := ({} : Std.HashMap HookKey (List Report.Finding.Kind))) fun f m =>
    match HookKey.of f.code with
    | none => m
    | some k@(.binding _) => m.insert k (f.tag :: m.getD k [])
    | some k => m.insert k [f.tag]
  { base, sites := kinds.toList }

structure View extends PrimitiveView where
  input : DeclInput
  sigs : List (Name × List Callee)
  syms : List (Name × Except String String)
  exports : List (Name × String)
  par : List Name
  prof : Option Profile := none
  fnIdx : Option Nat := none
  join : Bool
  eager : Bool
  deferDec : Bool
  drain : Option Nat
  drainCalls : List (Name × Nat) := []
  pos : Option String
  passAs : List (Name × Name)
  boxed : List (Name × String) := []

def PrimitiveView.of (present : Name → Bool) (exts : List ExtFn) : PrimitiveView :=
  let names := exts.foldl (init := ({} : NameSet)) fun names e => match e.kind with
    | .standard sym => (Prim.rtRows sym).foldl (fun ns row => match row.decl? with
      | some n => if present n then ns.insert n else ns
      | none => ns) names
    | _ => names
  { exts, providers := (names.toArray.qsort Name.quickLt).toList }

private structure Refs where
  symbols : NameSet := {}
  entries : NameSet := {}
  ops : NameSet := {}
  paps : Array (Name × String × Nat) := #[]

private def Refs.visit (passAs : Bool) (r : Refs) (e : Expr) : Refs :=
  let r := match e with
    | .op op _ => if passAs then (op.name?).elim r fun n => { r with ops := r.ops.insert n } else r
    | _ => catchall% r
  match e with
  | .pap g s n _ => { r with paps := r.paps.push (g, s, n) }
  | .lit (.static v) => { r with paps := r.paps ++ v.clos.toArray }
  | .op (.clo o@(.call _)) _ => { r with entries := r.entries.insert o.ext.name }
  | .op (.clo (.test (.entry n ..) _)) _ => { r with entries := r.entries.insert n }
  | .op (.clo (.test (.flat n b entry) _)) _ =>
    { r with entries := if entry then (r.entries.insert n).insert b else r.entries.insert n }
  | _ => catchall% r

structure DeclRefs where
  private mk ::
  input : DeclInput
  symbols : NameSet
  names : NameSet
  entries : NameSet
  paps : Array (Name × String × Nat)

private def DeclRefs.of (p : Program) (d : Decl) : Except String DeclRefs := do
  let input ← DeclInput.of d
  let refs := d.foldRefs ({} : Refs) (fun r n => { r with symbols := r.symbols.insert n })
    p.declMap.contains (Refs.visit (!p.extAs.isEmpty))
  let symbols := refs.symbols.foldl (fun ns n => match (p.decl? n).bind (·.madeAs .hpl) with
    | some f => ns.insert f
    | none => ns) refs.symbols
  return ⟨input, symbols, refs.ops.foldl NameSet.insert symbols, refs.entries, refs.paps⟩

structure Backend where
  private mk ::
  prog : Program
  decls : List DeclRefs

def Backend.of (p : Program) : Except String Backend := do
  let p ← p.checked
  return ⟨p, ← p.decls.mapM (DeclRefs.of p)⟩

structure ViewIndex where
  callees : Callees
  exts : Std.HashMap Name ExtFn
  allExts : List ExtFn
  syms : Name → Except String String
  exports : Std.HashMap Name String
  par : NameSet
  passAs : Std.HashMap Name Name
  boxed : Std.HashMap Name String

def ViewIndex.of (callees : Callees) (p : Program) (syms : Name → Except String String)
    (exports : List (Name × String)) (par : List Name) (boxed : List (Name × String)) : ViewIndex :=
  let first {α : Type} (xs : List (Name × α)) := xs.foldl (init := ({} : Std.HashMap Name α)) fun m (n, x) => m.insertIfNew n x
  { callees, syms, exports := first exports, par := par.foldl (·.insert ·) {}, passAs := first p.extAs, boxed := first boxed
    exts := p.extMap
    allExts := p.exts }

def View.of (idx : ViewIndex) (refs : DeclRefs) (eager deferDec : Bool) (drain : Option Nat)
    (pos : Option String) (drainCalls : List (Name × Nat)) : View :=
  let input := refs.input
  let d := input.decl
  let names := refs.names
  let ns := names.toList
  let select {α : Type} (m : Std.HashMap Name α) : List (Name × α) := ns.filterMap fun n => m[n]?.map (n, ·)
  let exts := ns.filterMap (idx.exts[·]?)
  let exts := if exts.any (·.kind matches .cffi ..) then
    idx.allExts.filter (fun e => names.contains e.name || e.kind matches .cffi ..) else exts
  { input, sigs := select idx.callees, toPrimitiveView := .of idx.callees.contains exts
    syms := refs.symbols.toList.map fun n => (n, idx.syms n)
    exports := select idx.exports, par := if input.facts.inRegion then [] else ns.filter idx.par.contains
    join := Par.kind? d == some .join && idx.par.contains d.name
    eager, deferDec, drain, drainCalls, pos, passAs := select idx.passAs, boxed := select idx.boxed }

end Hpl.EmitC

namespace Hpl.Codec.EmitView
open Gear.Codec

instance : Codec EmitC.DeclInput :=
  ⟨fun input => Codec.put input.decl, fun n => do
    match EmitC.DeclInput.of (← Codec.get n) with
    | .ok input => pure input
    | .error _ => Dec.fail⟩

derive_codec EmitC.EmitOpts EmitC.Shared EmitC.PapEntry EmitC.Callee EmitC.PrimitiveView EmitC.HookKey Report.Finding.Kind EmitC.Profile EmitC.View
end Hpl.Codec.EmitView
