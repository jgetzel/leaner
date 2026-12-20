module

public import Hpl.Front.IR

public section

namespace Hpl.Boundary

inductive Placement where
  | lean
  | slot
  | c (arg : Option CArg)

def requires : Site → Option Placement
  | .leanParam | .leanResult | .constRead | .callback | .externResult false => some .lean
  | .externParam t _ false => if t == .obj then some .lean else none
  | .externParam _ _ true | .externResult true => some .slot
  | .papArg typed => if typed then none else some .slot
  | .cffiArg a => some (.c a)
  | .apArg | .taskPayload | .cloLeanEntry _ | .erased => some .slot

def Site.slot (s : Site) : Bool := requires s matches some .slot

def Placement.lay : Placement → Ty → Ty
  | .lean, t => if t.place matches .word | .float | .tagged | .lean then t else .obj
  | .slot, t => if t.keptInSlot then t else .obj
  | .c a, t => CArg.want t a

def Site.lay (s : Site) (t : Ty) : Ty :=
  match requires s with
  | some p => p.lay t
  | none => t

def leanOnly : List Lean.Name := [``Thunk, ``Task]

private def workerSite (lay : Ty) (poly : Bool) (formal : Option Ty.Lean) : Option Site :=
  if lay == .obj && (poly || formal == some .anyTy || formal matches some (.var _)) then some .erased else none

def extArgSite (e : ExtFn) (i : Nat) : Option Site := do
  let p ← e.params[i]?
  match e.kind with
  | .hpl _ ps _ =>
    guard (!p.erased)
    workerSite (← ps[i]?) p.poly (e.keys.bind fun (ks, _) => ks[i]?)
  | .cffi _ _ args _ _ =>
    guard (!p.erased)
    let j := ((e.params.take i).filter (!·.erased)).length
    some (.cffiArg args[j]?)
  | .standard _ | .inline _ | .lean _ | .const .. | .static .. => some (.externParam p.ty p.erased p.poly)

def extResultSite (e : ExtFn) : Option Site :=
  match e.kind with
  | .hpl _ _ r => workerSite r e.rpoly (e.keys.map (·.2))
  | .const .. | .static .. => some .constRead
  | .standard _ | .inline _ | .lean _ | .cffi .. => some (.externResult e.rpoly)

def cloResultSite (op : CloOp) : Option Site :=
  match op with
  | .get _ => some (.cloLeanEntry true)
  | .keep | .test .. | .call _ => extResultSite op.ext

end Hpl.Boundary

namespace Hpl

def Ty.Lean.leanOnly : Ty.Lean → Bool
  | .app h _ _ => Boundary.leanOnly.contains h
  | _ => false

end Hpl
