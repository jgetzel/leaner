module

public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
import Hpl.Pass.Operands
public import Hpl.Front.WalkP

public section

namespace Hpl.SlotMove

open Std (HashMap)

def writeName (o : AOp) (checked : Bool) : Lean.Name :=
  if checked then (ExclW.arr .arr o).name else (ExclOp.write (.arr .arr o)).name

def writeOf? (a i : Var) (op : AOp) : Expr → Option (Bool × List Operand)
  | .prim g xs@([_, a', i', _, _]) =>
    if a' == a && i' == i && Prim.nameOf? (.arr .arr op) == some g then some (true, xs) else none
  | .op (.excl (.write (.arr .arr o))) xs@([_, a', i', _, _]) =>
    if a' == a && i' == i && o == op then some (false, xs) else none
  | _ => catchall% none

abbrev Pend := List (Var × Var × Var × AOp × Bool)

@[inline] def applyPend (pend : Pend) (ct : Bool) (e : Expr) : Bool × Expr × Pend :=
  if pend.isEmpty then (ct, e, pend) else pend.foldl (fun (ct, e, rest) p =>
    let (x, a, i, op, checked) := p
    match writeOf? a i op e with
    | some (_, xs) => (false, .op (.excl (.take op checked)) (Operand.of x :: xs), rest)
    | none => (ct, e, rest ++ [p])) (ct, e, [])

def findWrite (writes : Decl.Writes) (x a i : Var) (op : AOp) (c : Code) (pend : Pend := []) : Option Bool := Code.walk (fun pend _ fc => match fc with
  | .let dst _ ct e k =>
    let (_, e, pend) := applyPend pend ct e
    ((writeOf? a i op e).map fun (checked, _) => checked && !(writes.at? dst e).any (·.target == a)).orElse fun _ => if (Expr.vars e).contains x then none else k pend
  | .inc y _ k | .dec y k => if y == x then none else k pend
  | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable => none) pend c

abbrev Hit := Var × Var × Lean.Name

def lowerCode (writes : Decl.Writes) (rd : HashMap Var (Var × Var × AOp)) (c : Code) : StateM (Array Hit) Code :=
  Code.walkP (fun (rd, pend) _ fc => match fc with
  | .let x t ct e (_, k) => do
    let (ct, e, pend) := applyPend pend ct e
    let rd := match e.borrowedSlot? with
      | some slot => rd.insert x slot
      | none => rd
    return .let x t ct e (← k (rd, pend))
  | .inc x n (k0, k) => do
    let hit := match rd[x]? with
      | some (a, i, o) => (findWrite writes x a i o k0 pend).map fun checked => (a, i, o, checked)
      | none => none
    match hit with
    | some (a, i, o, checked) =>
      modify (·.push (x, a, writeName o checked))
      let k ← k (rd, pend ++ [(x, a, i, o, checked)])
      return if n == 1 then k else .inc x (n - 1) k
    | none => return .inc x n (← k (rd, pend))
  | .dec x (_, k) => return .dec x (← k (rd, pend))
  | .jp j ps jc (_, b) (_, k) => return .jp j ps jc (← b (rd, [])) (← k (rd, []))
  | .cases x alts d => return .cases x (← alts.mapM fun ta => return (ta.1, ← ta.2.2 (rd, []))) (← d.mapM (·.2 (rd, [])))
  | .jmp j xs => return .jmp j xs
  | .ret x => return .ret x
  | .unreachable => return .unreachable) (rd, ([] : Pend)) c

def program (p : Program) : Program × Array String :=
  p.mapDeclsLogged fun d =>
    let (body, hits) := (lowerCode d.writes {} d.body).run #[]
    let log := hits.map fun (x, a, g) => s!"slotmove\t{d.name}\tx_{x}\tarray=x_{a}\twrite={g}"
    (if hits.isEmpty then d else { d with body, writes := d.writes.current body }, log)

end Hpl.SlotMove

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def slotmove : Pass Unit Unit phC phC :=
  withFrozenJpContracts {
    name := "slotmove"
    enabled c := !c.flags.off .slotmove
    run _ _ p := do return (.out (← logged (SlotMove.program p)), ()) }

end Hpl.Pipeline.Passes
