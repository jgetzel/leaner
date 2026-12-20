module

public import Hpl.Pass.Linkage
public import Hpl.Pass.PassM
import Hpl.Front.IRKey
import Hpl.Front.IRUtil
open Gear

namespace Hpl.Fold

open Lean
open Std (HashMap)

public section

def selfName : Name := `_hpl_fold_self

def eraseUnclaimed (d : Decl) : Decl :=
  { d with
    formals := d.formals.map fun p => if p.assumed then p else { p with tl := p.tl.eraseTy }
    ret := d.ret.eraseTy
    body := d.body.eraseTy
    writes := d.writes.mapExpr (fun _ => Expr.eraseTy) }

def keyDecl (r : HashMap Name Name) (d : Decl) (self := selfName) : Decl :=
  let m (n : Name) : Name := let q := r.getD n n; if q == d.name then self else q
  let e := eraseUnclaimed (d.mapFacts fun _ f => { f with name := none, src := f.src.filter (·.assume.isSome) })
  { Fresh.renRefs m e with name := .anonymous, made := [], facts := none }

deriving instance BEq for Lit, CatLeaf, Expr

end

structure Key where
  digest : UInt64
  decl : Decl

abbrev CachedKey := { k : Key // k.digest = hash k.decl }

instance : Hashable CachedKey := ⟨fun k => k.val.digest⟩

namespace Exact

local instance : BEq Ty := ⟨Ty.sameStorage⟩
local instance : BEq Slot := ⟨Ty.sameSlot⟩
local instance [BEq Expr] [BEq Place.TL] : BEq Code := ⟨Code.beqWith (· == ·) (· == ·)⟩

deriving instance BEq for CArg, Boundary.Site, Conversion.Edge, Conv, Lit,
  WideOp, FlatSig, CloTarget, CloOp, HplOp, Expr, Place.Facts, Place.Hint, Place.TL, Decl.Param,
  Decl.BodyFacts, Decl.JoinDriver, Decl.ParDriver, Decl.SlotPlan, Decl.Facts, Decl, Key

end Exact

public def sameKey (a b : Decl) : Bool := Exact.instBEqDecl.beq a b

structure St where
  r : HashMap Name Name := {}
  keys : Array (Option CachedKey)
  log : Array String := #[]

def round (self : Name) (ds : Array Decl) (removable : Nat → Bool) (callers : HashMap Name (Array Nat)) (s : St) : St := Id.run do
  let mut r := s.r
  let mut keys := s.keys
  let mut log := s.log
  let mut index : HashMap CachedKey Nat := {}
  let mut classes : Array (Array Nat) := #[]
  for i in [0:ds.size] do
    let key ← match keys[i]! with
      | some k => pure k
      | none =>
        if r.contains ds[i]!.name then continue
        let d := keyDecl r ds[i]! self
        let k : CachedKey := ⟨⟨hash d, d⟩, rfl⟩
        keys := keys.set! i (some k)
        pure k
    let (old, next) := index.getThenInsertIfNew? key classes.size
    index := next
    match old with
    | some j => classes := classes.modify j (·.push i)
    | none => classes := classes.push #[i]
  for c in classes do
    if c.size > 1 then
      let rep := (c.find? fun i => !removable i).getD c[0]!
      let repName := ds[rep]!.name
      for i in c do
        if i != rep && removable i then
          r := r.insert ds[i]!.name repName
          keys := keys.set! i none
          log := log.push s!"folded\t{ds[i]!.name}\t{repName}"
  r := r.fold (fun m k v => m.insert k (r.getD v v)) {}
  for (g, rep) in r do
    if s.r[g]? != some rep then
      for i in callers.getD g #[] do
        keys := keys.set! i none
  return { r, keys, log }

public section

def merge (p : Program) (keep : Lean.Name → Bool) : Program × Array String := Id.run do
  let ds := p.decls.toArray
  let n := ds.size
  let removable (i : Nat) : Bool := match ds[i]? with | some d => !keep d.name && !d.made.isEmpty | none => false
  let mut callers : HashMap Name (Array Nat) := {}
  for i in [0:n] do
    for g in (ds[i]!.refNames (plans := true)).toList do
      callers := callers.insert g ((callers.getD g #[]).push i)
  let self := if callers.contains selfName then Fresh.pick (Std.HashSet.ofList callers.keys) selfName else selfName
  let s0 : St := { keys := Array.replicate n none }
  let s := Fix.shrink (fun s => n - s.r.size) (round self ds removable callers) s0
  let r := s.r
  if r.isEmpty then return (p, #[])
  let m (g : Name) : Name := r.getD g g
  let representatives := r.fold (fun (ns : NameSet) _ f => ns.insert f) {}
  let mut decls := #[]
  for i in [0:n] do
    let d := ds[i]!
    if r.contains d.name then continue
    decls := decls.push (Fresh.renRefs m (if representatives.contains d.name then eraseUnclaimed d else d))
  return ({ p.withDecls decls.toList with callbacks := p.callbacks.map fun cb => { cb with fn := m cb.fn } }, s.log)

def program (p : Program) (keep : Lean.Name → Bool) : Program × Array String := merge p keep

structure In where
  linked : Pipeline.Linked
  entered : Pipeline.Entered

end

end Hpl.Fold

public section

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def fold : Pass Fold.In Unit phC phC where
  name := "fold"
  Params := NameSet × PassCache.Facts.Index × Outside
  params c _ := (abiDefsOf c.pre, c.facts.index, c.outside)
  enabled c := !c.flags.off .fold
  run := fun (abiDefs, ix, o) i prog => do
    let opn := opnOf i.linked o i.entered abiDefs
    return (.out (← logged (Fold.program prog (fun g => opn g || ix.locals.contains g || prog.entry? == some g))), ())

end Hpl.Pipeline.Passes
