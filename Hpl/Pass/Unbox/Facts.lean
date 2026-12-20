module

import Hpl.Front.CodeKit
import Hpl.Front.Rep
public import Hpl.Pass.PassTypes
import Hpl.Pass.Unbox.Analysis
import Hpl.Pass.Unbox.Conv
import Hpl.Front.IR.ClosureAbi

public section

namespace Hpl.Unbox

open Std

inductive CellSource where
  | made
  | outside

def cellSource? : Expr → Option CellSource
  | .var _ | .lit _ | .reset .. => none
  | .call _ xs | .prim _ xs => if xs.isEmpty then none else some .outside
  | .ctor _ _ _ _ fs => if fs.isEmpty then none else some .made
  | .conv .. | .reuse .. | .mk .. | .vmk .. | .pap .. => some .made
  | .proj .. | .ap .. | .arith .. | .natCmp .. | .field .. | .vfield .. | .op .. | .wide .. => some .outside

mutual
def leanCellIn (held : Ty.Held) (n : Ty.Key) : Ty → Ty → Bool
  | .struct _ w, .struct _ l => leanCellsIn held n w.fields l.fields
  | .arr w, .arr l => leanCellIn held n w l
  | w, l => catchall% (w.holdsStructIn held [n] && !l.holdsStructIn held [n])
def leanCellsIn (held : Ty.Held) (n : Ty.Key) : List (Slot × Ty) → List (Slot × Ty) → Bool
  | (_, w) :: ws, (_, l) :: ls => leanCellIn held n w l || leanCellsIn held n ws ls
  | _, _ => false
end

def leanCellOf? (held : Ty.Held) (ns : List Ty.Key) (want lay : Ty) : Option (Ty.Key × Ty) :=
  (ns.find? (leanCellIn held · want lay)).map (·, want)

def convertedAs (body : Code) : HashMap Var Ty := body.fold (fun m c => match c with
  | .let x _ _ (.conv c y) _ =>
    match c.layKind with
    | .unbox => m.insertIfNew y.var c.held
    | .box => m.insertIfNew x c.held
    | .rebox | .natBox | .natSmall | .retag | .reshape => m
  | _ => catchall% m) {}

def leanCells (held : Ty.Held) (ns cs : List Ty.Key) (cellOf : Place.TL → Option (Ty.Key × Ty)) (params : List (Var × Place.TL)) (body : Code) :
    List (Var × Reason) :=
  let conv := convertedAs body
  let firstUse (x : Var) : Var := (body.find? fun
    | .let z _ _ e _ => if (Expr.vars e).contains x then some z else none
    | .jp .. | .cases .. | .jmp .. | .ret .. | .unreachable | .inc .. | .dec .. => none).getD x
  let cell (x : Var) (t : Place.TL) (src : Option CellSource) : List (Var × Reason) :=
    let found := ((conv[x]?).bind (leanCellOf? held ns · t.lay)).orElse fun _ => cellOf t
    match found, src with
    | some (n, w), some s =>
      let why (site : Var) (text : String) := [(site, Reason.unboxedConv n.render (cs.contains n) text)]
      match s with
      | .made => why x s!"box {w.show} for {((consumer x body).map (·.text)).getD "a later use"}"
      | .outside => why (firstUse x) s!"unbox {w.show} (x_{x}, {((producer x body).map (·.text)).getD "a parameter or a join point parameter in Lean's layout"})"
    | _, _ => []
  params.flatMap (fun (x, t) => cell x t (some .outside)) ++ body.collect fun
    | .let x t _ e _ => cell x t (cellSource? e)
    | .jp _ ps _ _ _ => ps.flatMap fun (x, t) => cell x t (some .outside)
    | .cases .. | .jmp .. | .ret .. | .unreachable | .inc .. | .dec .. => []

def deepConversion (adts : HashMap Ty.Key AdtInfo) (body : Code) (shaped := Ty.leanShaped adts) : Bool := body.any fun
  | .let _ _ _ (.conv c _) _ => Rep.conversionCost adts shaped c == .walk
  | _ => catchall% false

def leanLeaf (adts : HashMap Ty.Key AdtInfo) (t : Ty) : Ty :=
  if !deepTy adts t then t else .obj

def leanDeepFields (adts : HashMap Ty.Key AdtInfo) : Ty → Ty
  | .struct n r => .struct n { r with fields := r.fields.map fun f =>
      (f.1, if f.2 matches .struct .. then leanDeepFields adts f.2 else leanLeaf adts f.2) }
  | t => t

def leanWant (adts : HashMap Ty.Key AdtInfo) (t : Ty) : Option Ty :=
  match t with
  | .struct .. => some (leanDeepFields adts t)
  | t => match leanLeaf adts t with
    | .obj => if t == .obj then some t else none
    | u => some u

def objOnly : Ty → Bool
  | .obj => true
  | .struct _ { fields := fs, .. } => !fs.isEmpty && fs.all (objOnly ·.2)
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .int | .arr .. | .adt .. | .sum .. | .u128 => false

def closureStructs.guarded (c : Code) : List (Var × Lean.Name) := c.collect fun
  | .let _ _ _ (.op (.clo (.test t _)) [c]) _ => t.guardNames.map (c.var, ·)
  | _ => []

def closureStructs.apVars (gs : List Var) (c : Code) : List Var := c.collect fun
  | .let x _ _ (.ap c ys) _ => if gs.contains c.var then [] else x :: ys.map (·.var)
  | _ => []

structure BodyFacts where
  calls : List Lean.Name
  paps : List (Lean.Name × Nat × Nat)
  guarded : List (Var × Lean.Name)
  apVars : List Var
  papTargets : List Lean.Name

def BodyFacts.of (c : Code) : BodyFacts :=
  let guarded := closureStructs.guarded c
  { calls := Hpl.Unbox.callsStoppingAtRc c, paps := papSites c, guarded, apVars := closureStructs.apVars (guarded.map (·.1)) c,
    papTargets := closureStructs.papTargets c }

def closureStructs.keys (ts : List Ty) : List Ty.Key := ts.filterMap fun t => match t with
  | .struct n .. => if objOnly t then some n else none
  | _ => none

structure DeclInfo where
  d : Decl
  facts : BodyFacts
  apKeys : List Ty.Key
  sigKeys : List Ty.Key

def DeclInfo.of (d : Decl) (facts : BodyFacts) : DeclInfo :=
  { d, facts,
    apKeys := if facts.apVars.isEmpty then [] else
      let ws := d.wants
      closureStructs.keys (facts.apVars.map (ws.getD · .obj)),
    sigKeys := closureStructs.keys (d.params.map (fun (_, t) => t.want.getD t.lay) ++ [d.ret.want.getD d.ret.lay]) }

def closureStructs.of (info : Decl → DeclInfo) (p : Program) : HashSet Ty.Key :=
  let direct : HashSet Lean.Name := p.decls.foldl (fun s d => (info d).facts.guarded.foldl (·.insert ·.2) s) {}
  let tgts : HashSet Lean.Name := p.decls.foldl (fun s d => (info d).facts.papTargets.foldl (·.insert ·) s) {}
  p.decls.foldl (init := {}) fun acc d =>
    let i := info d
    let acc := i.apKeys.foldl (·.insert ·) acc
    if tgts.contains d.name && !direct.contains d.name then i.sigKeys.foldl (·.insert ·) acc else acc

def closureStructs (facts : Decl → BodyFacts) (p : Program) : HashSet Ty.Key :=
  closureStructs.of (fun d => DeclInfo.of d (facts d)) p

def mentions (ns : HashSet Ty.Key) (t : Ty) : Bool := Ty.any {} { arr := false, adt := false, sum := false } (fun
  | .struct n .. => ns.contains n
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 | .arr _ | .adt _ | .sum _ => false) t

def cellValues (exts : HashMap Lean.Name ExtFn) (s : HashSet Var) (c : Code) : HashSet Var :=
  c.fold (fun s node => match node with
    | .let x _ _ e _ => if cellValue exts e then s.insert x else s
    | _ => catchall% s) s

unsafe def samePtrImpl {α : Type} (a b : α) : Bool := ptrEq a b
@[implemented_by samePtrImpl] opaque samePtr {α : Type} (a b : α) : Bool

deriving instance BEq for Lit, CatLeaf, Expr

def sameSig : Option (List Ty × Ty) → Option (List Ty × Ty) → Bool
  | some a, some b => samePtr a b || a == b
  | none, none => true
  | _, _ => false

def bagAdd {α : Type} [BEq α] : List (α × Nat) → α → List (α × Nat)
  | [], x => [(x, 1)]
  | (u, n) :: r, x => if u == x then (u, n + 1) :: r else (u, n) :: bagAdd r x

def bagDel {α : Type} [BEq α] : List (α × Nat) → α → List (α × Nat)
  | [], _ => []
  | (u, n) :: r, x => if u == x then (if n ≤ 1 then r else (u, n - 1) :: r) else (u, n) :: bagDel r x

def bagAt {κ α : Type} [BEq κ] [Hashable κ] [BEq α] (add : Bool) (m : HashMap κ (List (α × Nat))) (k : κ) (x : α) :
    HashMap κ (List (α × Nat)) :=
  let l := m.getD k []
  let m := m.erase k
  let l := if add then bagAdd l x else bagDel l x
  if l.isEmpty then m else m.insert k l

end Hpl.Unbox
