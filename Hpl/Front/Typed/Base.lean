module

public import Lean.Compiler.LCNF.Basic
import Lean.Util.FoldConsts
import Gear.Graph
import Hpl.Front.LcnfWalk
import Leaner.Annot

open Leaner

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

structure BaseRoot where
  name : Name
  reason : String
  deriving BEq, Hashable

inductive BaseSource where
  | local
  | olean
  | ir
  deriving BEq

structure BaseRefs where
  calls : Array (Name × Option Nat) := #[]
  ctors : Array Name := #[]
  types : Array Name := #[]
  helpers : Array Name := #[]

def BaseRefs.consts (refs : BaseRefs) : Array Name :=
  refs.calls.map Prod.fst

private structure RefSets where
  calls : Std.HashMap Name (Option Nat) := {}
  ctors : NameSet := {}
  types : NameSet := {}
  helpers : NameSet := {}

private def RefSets.addType (refs : RefSets) (type : Expr) : RefSets :=
  { refs with types := type.foldConsts refs.types fun n ns => ns.insert n }

private def RefSets.addParams (refs : RefSets) (ps : Array (Param .pure)) : RefSets :=
  ps.foldl (fun refs p => refs.addType p.type) refs

private def RefSets.addArgs (refs : RefSets) (as : Array (Arg .pure)) : RefSets :=
  as.foldl (fun refs a => match a with
    | .type t _ => refs.addType t
    | .erased | .fvar _ => refs) refs

private def RefSets.addValue (refs : RefSets) : LetValue .pure → RefSets
  | .const n _ as _ =>
    let arity := some as.size
    let calls := refs.calls.alter n fun prev => some (if prev.getD arity == arity then arity else none)
    { refs.addArgs as with calls }
  | .fvar _ as => refs.addArgs as
  | .proj n _ _ _ => { refs with types := refs.types.insert n }
  | .lit _ | .erased => refs
  | .ctor _ _ h | .oproj _ _ h | .uproj _ _ h | .sproj _ _ _ h | .fap _ _ h
  | .pap _ _ h | .reset _ _ h | .reuse _ _ _ _ h | .box _ _ h | .unbox _ h
  | .isShared _ h => nomatch h

private def RefSets.addNode (refs : RefSets) : Code .pure → RefSets
  | .let d _ => (refs.addType d.type).addValue d.value
  | .fun d _ _ | .jp d _ => (refs.addType d.type).addParams d.params
  | .jmp _ as => refs.addArgs as
  | .unreach t => refs.addType t
  | .cases cs =>
    let refs := { refs with types := refs.types.insert cs.typeName }
    cs.alts.foldl (init := refs.addType cs.resultType) fun refs a => match a with
      | .alt n ps _ _ => { refs.addParams ps with ctors := refs.ctors.insert n }
      | .default _ => refs
      | .ctorAlt _ _ h => nomatch h
  | .return _ => refs
  | .oset _ _ _ _ h | .uset _ _ _ _ h | .sset _ _ _ _ _ _ h | .setTag _ _ _ h
  | .inc _ _ _ _ _ h | .dec _ _ _ _ _ _ h | .del _ _ h => nomatch h

private def sortedNames (ns : NameSet) : Array Name :=
  ns.toList.toArray.qsort Name.quickLt

def BaseRefs.ofDecl (d : Lean.Compiler.LCNF.Decl .pure)
    (helpers : Code .pure → Except String (Array Name)) : Except String BaseRefs := do
  let refs := (({} : RefSets).addType d.type).addParams d.params
  let refs ← match d.value with
    | .code c => Lcnf.foldM (fun refs node => do
        let ns ← helpers node
        return { refs.addNode node with helpers := ns.foldl (·.insert ·) refs.helpers }) refs c
    | .extern _ => pure refs
  return { calls := refs.calls.toArray.qsort (fun a b => Name.quickLt a.1 b.1), ctors := sortedNames refs.ctors
           types := sortedNames refs.types, helpers := sortedNames refs.helpers }

structure InitAction where
  type : Expr
  isMeta : Bool

inductive CopyLimit where
  | disabled
  | depth (max : Nat)
  | threshold (nodes max : Nat)
  deriving BEq

def valueAnnotation (n : Name) : Bool :=
  n == ``Leaner.copy || n == ``Leaner.assume_no_alloc

inductive BaseProvider where
  | source
  | annotation
  | automatic
  | hpl (limit : Option CopyLimit)
  | lean (limit : Option CopyLimit)
  deriving BEq

structure BaseDecl where
  decl : Lean.Compiler.LCNF.Decl .pure
  owner : Name
  source : BaseSource
  publicSignature? : Option (Lean.Compiler.LCNF.Signature .pure)
  publicOpaque : Bool
  initializer? : Option Name
  startup? : Option InitAction
  refs : BaseRefs
  provider : BaseProvider := .source
  checkBody : Bool := false

def BaseDecl.automatic (d : BaseDecl) : Bool := d.provider == .automatic

def BaseDecl.linked (d : BaseDecl) : Bool := d.automatic || (d.provider matches .hpl _)

def BaseDecl.importedGlobal (d : BaseDecl) (target : Name) : Bool :=
  d.owner != target && d.decl.params.isEmpty && (d.initializer?.isSome || (d.decl.value matches .code _))

def BaseDecl.startupRoots (target : Name) (decls : Array BaseDecl) : List Name :=
  decls.toList.filterMap fun d =>
    if d.owner == target && d.startup?.isSome then some d.decl.name else none

structure BaseCtor where
  name : Name
  induct : Name
  owner : Name

inductive BaseIntrinsicKind where
  | quotMk
  | quotInv
  deriving BEq

structure BaseIntrinsic where
  kind : BaseIntrinsicKind
  info : ConstantVal
  owner : Name
  baseType : Expr

structure BaseProgram where
  moduleName : Name
  roots : Array BaseRoot
  decls : Array BaseDecl
  ctors : Array BaseCtor
  intrinsics : Array BaseIntrinsic
  sccs : Array (List Name)

structure BaseCaller where
  name : Name
  owner : Name

inductive BaseUse where
  | root (reason : String)
  | constant (caller : BaseCaller)
  | constructor (caller : BaseCaller)
  | helper (caller : BaseCaller)
  | initialization (caller : BaseCaller)

structure BaseDemand where
  name : Name
  use : BaseUse
  arity? : Option Nat := none
  checkBody : Bool := false

def BaseDemand.ordinary (use : BaseDemand) (arity : Nat) : Bool :=
  !use.checkBody && use.arity? == some arity

private def BaseDemand.stronger (use : BaseDemand) (d : BaseDecl) : Bool :=
  (d.automatic && !use.ordinary d.decl.params.size) ||
    (d.provider == .source && use.checkBody && !d.checkBody)

structure BaseClosure where
  moduleName : Name
  roots : Array BaseRoot
  todo : List BaseDemand
  later : List BaseDemand := []
  depth : Nat := 0
  visited : NameMap Nat := {}
  decls : Std.HashMap Name BaseDecl := {}
  ctors : Std.HashMap Name BaseCtor := {}
  intrinsics : Std.HashMap Name BaseIntrinsic := {}

def BaseClosure.start (moduleName : Name) (roots : Array BaseRoot) : BaseClosure :=
  let roots := ((Gear.dedup roots.toList).mergeSort fun a b =>
    if a.name == b.name then a.reason ≤ b.reason else Name.quickLt a.name b.name).toArray
  { moduleName, roots, todo := roots.toList.map fun r => { name := r.name, use := .root r.reason } }

def BaseClosure.addRoots (s : BaseClosure) (roots : Array BaseRoot) : BaseClosure :=
  let more := start s.moduleName (s.roots ++ roots)
  let todo := more.todo.filter fun d =>
    s.visited.find? d.name != some 0 || s.decls[d.name]?.any d.stronger
  { s with roots := more.roots, todo, later := [], depth := 0 }

private def BaseClosure.takeNext (s : BaseClosure) : Option (BaseDemand × BaseClosure) :=
  pick s.todo
where
  pick : List BaseDemand → Option (BaseDemand × BaseClosure)
    | [] => none
    | d :: ds => match d.use with
      | .constructor _ =>
        if s.ctors.contains d.name then pick ds
        else some (d, { s with todo := ds })
      | _ =>
        if (s.visited.find? d.name).any (· ≤ s.depth) then
          if s.decls[d.name]?.any d.stronger then some (d, { s with todo := ds }) else pick ds
        else some (d, { s with todo := ds, visited := s.visited.insert d.name s.depth })

def BaseClosure.next (s : BaseClosure) : Option (BaseDemand × BaseClosure) :=
  s.takeNext <|> { s with todo := s.later, later := [], depth := s.depth + 1 }.takeNext

def BaseClosure.addDecl (s : BaseClosure) (d : BaseDecl) : BaseClosure :=
  let caller := { name := d.decl.name, owner := d.owner : BaseCaller }
  let demand (use : BaseUse) (name : Name) := { name, use, checkBody := d.checkBody : BaseDemand }
  let calls := d.refs.calls.toList.map fun (n, arity?) => { demand (.constant caller) n with arity? }
  let demands := calls ++ d.refs.ctors.toList.map (demand (.constructor caller)) ++
    d.refs.helpers.toList.map (demand (.helper caller)) ++ d.initializer?.toList.map (demand (.initialization caller))
  let s := { s with decls := s.decls.insert d.decl.name d }
  if d.owner == s.moduleName then { s with todo := demands ++ s.todo }
  else { s with later := demands ++ s.later }

def BaseClosure.addCtor (s : BaseClosure) (owner : Name) (ctor : ConstructorVal) : BaseClosure :=
  { s with ctors := s.ctors.insert ctor.name ⟨ctor.name, ctor.induct, owner⟩ }

def BaseClosure.addIntrinsic (s : BaseClosure) (intrinsic : BaseIntrinsic) : BaseClosure :=
  { s with intrinsics := s.intrinsics.insert intrinsic.info.name intrinsic }

def BaseDecl.groups (decls : Array BaseDecl) : Array (List Name) :=
  let code := decls.filter fun d => (d.decl.value matches .code _) || d.initializer?.isSome
  let graph : Gear.Graph Name := code.foldl (init := {}) fun g d =>
    g.insert d.decl.name (sortedNames (NameSet.ofList (d.refs.consts.toList ++ d.refs.helpers.toList ++ d.initializer?.toList))).toList
  (Gear.Graph.sccs graph (code.toList.map (·.decl.name))).map (·.mergeSort Name.quickLt)

def BaseClosure.finish (s : BaseClosure) : BaseProgram :=
  let decls := s.decls.valuesArray.qsort fun a b => Name.quickLt a.decl.name b.decl.name
  { moduleName := s.moduleName
    roots := s.roots
    decls
    ctors := s.ctors.toArray.map (·.2) |>.qsort fun a b => Name.quickLt a.name b.name
    intrinsics := s.intrinsics.valuesArray.qsort fun a b => Name.quickLt a.info.name b.info.name
    sccs := BaseDecl.groups decls }

end Hpl.Typed
