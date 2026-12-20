module

public import Hpl.Front.IRUtil
public import Hpl.Pass.PassTypes
import Hpl.Front.Analysis
import Gear.Dedup
import Hpl.Pass.Narrow.Range
open Gear

public section

namespace Hpl.Narrow

def natUses (c : Code) : List Var := c.collect fun
  | .let _ _ _ (.prim g xs) _ =>
    if (natArith? g).isSome || (natCmp? g).isSome then xs.map (·.var)
    else match Prim.op? g with
      | some (.arr .arr .get!) | some (.arr .arr .get) | some (.arr .arr .set!) | some (.arr .arr .set) => ((Prim.arg? g .idx).bind (xs[·]?)).map (·.var) |>.toList
      | _ => []
  | _ => []

def objFields (nu ps : List Var) (c : Code) : List Var := c.fold (fun ps n => match n with
  | .let x _ _ (.proj (.obj _) y) _ => if ps.contains y.var && !nu.contains x then x :: ps else ps
  | _ => ps) ps

def colBit (el : Ty) (k : Nat) : Option Nat :=
  match el with
  | .struct _ { fields := fs, .. } =>
    if !el.strided then none else
    (fs.findIdx? (·.1 == Slot.Of.obj k)).bind fun i =>
      let j := ((fs.take i).map (·.2.leaves.length)).sum
      if fs[i]!.2 == .obj && j < 7 then some j else none
  | _ => none

def colMask (d : Decl) (es : List Entry) (p : Nat) : Option (Ty × Nat) := do
  let (_, t) ← d.params[p]?
  let ks := es.filterMap fun | .col q k => if q == p then some k else none | _ => none
  match t.want with
  | some (.arr el) =>
    let bits ← ks.mapM (colBit el)
    return (el, (dedup bits).foldl (fun m j => m + 2 ^ j) 0)
  | some _ => none
  | none => if !ks.isEmpty && ks.all (· == elemCol) then some (.obj, 1) else none

def colCands (d : Decl) : List Entry :=
  d.params.zipIdx.flatMap fun ((_, t), p) => match t.want with
    | some (.arr el) => allCols.filterMap fun k => (colBit el k).map fun _ => Entry.col p k
    | _ => []

def recheck (d : Decl) (base slow : Lean.Name) (bad : List (Var × List Entry)) (body : Code) : StateM Nat Code := Code.rewriteM (Code.Hooks.toRewrite {
  «let» := fun _ x t ct e c rk => match e, c with
  | .call g xs, .let _ _ _ _ k => do
    let some es := bad.lookup x | return .let x t ct (.call g xs) (← rk)
    unless k matches .ret _ do return .let x t ct (.call base xs) (← rk)
    let r : Operand := match k with | .ret r => r | _ => .of x
    let slowCall : StateM Nat Code := do
      let sv ← fresh
      return .let sv (t.produced t.lay) ct (.call slow xs) (.ret { r with var := sv })
    let mut c : Code := .let x t ct (.call g xs) k
    for p in dedup (es.filterMap fun | .col p _ => some p | _ => none) do
      match colMask d es p, xs[p]? with
      | some (el, m), some a =>
        let tv ← fresh
        c := .let tv (.bool) false (.op (.arr (.small m) el) [a]) (.cases (Operand.of tv) [(0, ← slowCall), (1, c)] none)
      | _, _ => c ← slowCall
    for e in es do
      if let .gseed p b := e then
       if let some a := xs[p]? then
        let (bu, bv, tv) := (← fresh, ← fresh, ← fresh)
        c := .let bu (.usize) false (.lit (.int .usize b)) (.let bv Place.TL.nat false (.natBox (Operand.of bu)) (.let tv (.bool) false (.natCmp .le a (Operand.of bv) true) (.cases (Operand.of tv) [(0, ← slowCall), (1, c)] none)))
    return c
  | _, _ => return .let x t ct e (← rk) }) () body

def natVars (c : Code) : List Var := c.collect fun
  | .let _ _ _ (.prim g xs) _ => if (Prim.numOp? .nat g).any [.add, .sub, .mul, .decLt, .decLe, .decEq].contains then xs.map (·.var) else []
  | _ => []

private def arrayDemand (nat : Var → Bool) (d : Decl) : Analysis.Demand :=
  let direct := d.body.collect fun
    | .let x _ _ (.prim f ys) _ =>
      let read := (colReads.lookup f).bind fun (a, _) => if nat x then ys[a]? else none
      let write := (colWrites.lookup f).bind fun (a, v?) =>
        if (v?.bind (ys[·]?)).any (nat ·.var) then ys[a]? else none
      (read.toList ++ write.toList).map (·.var)
    | _ => []
  let flows := d.body.collect fun
    | .let x _ _ (.var y) _ => [(x, y.var)]
    | .let x _ _ (.prim f ys) _ =>
      ((colWrites.lookup f).bind fun (a, _) => ys[a]?).toList.map fun y => (x, y.var)
    | _ => catchall% []
  { direct, flows }

def natArrays (p : Program) : Std.HashMap Lean.Name (List Nat) :=
  let nums := Analysis.demand p (fun d => { direct := natVars d.body }) (seed := (·.facts.nat))
  let arrays := Analysis.demand p (fun d => arrayDemand (fun x => nums.contains (.value d.name x)) d)
    (eligible := fun t => t.lay == .obj && t.want.isNone)
  p.decls.foldl (init := {}) fun m d =>
    let ps := (List.range d.formals.length).filter fun i => arrays.contains (.param d.name i)
    if ps.isEmpty then m else m.insert d.name ps

def loads (c : Code) : List Var := c.collect fun
  | .let x _ _ e _ => match e with | .proj (.obj _) _ => [x] | .prim g _ => if (colReads.lookup g).isSome then [x] else [] | .lit .. | .var .. | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => []
  | .jp .. | .cases .. | .jmp .. | .ret .. | .unreachable | .inc .. | .dec .. => []

end Hpl.Narrow
