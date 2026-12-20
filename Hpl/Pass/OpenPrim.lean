module

import Hpl.Front.CodeKit
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
public import Hpl.Pass.Bounds
import Hpl.Pass.ArrayLength
import Hpl.Pass.VersionBase
import Hpl.Front.WalkP
import Gear.Dedup
public import Hpl.Front.Codec
open Gear (dedup)

public section

namespace Hpl.OpenPrim

def opens : List Bounds.Access :=
  Version.checkedOps.filter (fun a => Prim.op? a.checked == some (.arr .arr .get!))

def introduced : List Lean.Name := dedup (Prim.namesOf [.num .nat .decLt] ++ opens.map (·.proven) ++ opens.map (·.sizeFn))

private structure St where
  next : Var
  nextJ : JoinId
  log : Array String := #[]

private abbrev M := StateM St

private instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }
private instance : Supply .join St := { get := St.nextJ, set := fun s n => { s with nextJ := n } }

private def computed (consts : List Lean.Name) (s : Std.HashSet Var) (t : Place.TL) : Expr → Bool
  | .lit _ | .ctor .. | .mk _ | .vmk .. => false
  | .var y => s.contains y.var
  | .prim f [] => !consts.contains f
  | .conv c y =>
    match c.kind t.key with
    | .box | .retag => s.contains y.var
    | .unbox | .rebox | .natBox | .natSmall | .reshape => true
  | .call .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .field .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .prim .. => true

private def writes (a : Var) (c : Code) : Bool := c.any fun
  | .let _ _ _ e _ => match e with
      | .prim g xs | .call g xs => (Bounds.preserving.lookup g).any (fun i => (xs[i]?.map (·.var)) == some a)
      | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false
  | .jp .. | .cases .. | .inc .. | .dec .. | .jmp .. | .ret _ | .unreachable => false

private def openRead (exts : Std.HashMap Lean.Name ExtFn) (comp : Std.HashSet Var) (fn : Lean.Name) (env : List Code) (x : Var) (ty : Place.TL) (ct : Bool) (g : Lean.Name) (xs : List Operand) (k : Code) : M (Option Code) := do
  let some op := opens.find? (fun op => op.checked == g && op.arity == xs.length) | return none
  let (some a, some i, some dv) := (xs[op.owner]?, xs[op.index]?, op.fallback.bind (xs[·]?)) | return none
  unless comp.contains dv.var do return none
  if writes a.var k || env.any (writes a.var) then return none
  let some se := exts[op.sizeFn]? | return none
  let some lt := Prim.nameOf? (.num .nat .decLt) | return none
  unless exts.contains op.proven && exts.contains lt do return none
  let mut pre : List (Var × Place.TL × Expr) := []
  let mut args := []
  for q in se.params do
    if q.erased then
      let e ← fresh
      pre := pre ++ [(e, Place.TL.erased, .lit .erased)]
      args := args ++ [Operand.of e]
    else args := args ++ [a]
  let (n, b, h, x1, x2) := (← fresh, ← fresh, ← fresh, ← fresh, ← fresh)
  modify fun s => { s with log := s.log.push s!"open\t{fn}\tx_{x}\t{g}\topened" }
  let branch (toK : Var → Code) :=
    let hot : Code := .let h .erased false (.lit .erased) (.let x1 ty ct (op.apply xs h) (toK x1))
    let cold : Code := .let x2 ty ct (.prim g xs) (toK x2)
    Code.wrapPlain pre
      (.let n (.stated .natTy .obj) false (.prim op.sizeFn args) (.let b .cmp false (.prim lt [i, Operand.of n]) (.cases (Operand.of b) [(0, cold), (1, hot)] none)))
  if let .ret r := k then
    if r.var == x then return some (branch fun v => .ret { r with var := v })
  let j ← freshJ
  return some (.jp j [(x, ty)] {} k (branch fun v => .jmp j [Operand.of v]))

private def go (exts : Std.HashMap Lean.Name ExtFn) (comp : Std.HashSet Var) (fn : Lean.Name) (env : List Code) (c : Code) : M Code :=
  Code.walkP (ρ := List Code) (fun env c fc => match fc with
  | .let x ty ct e (_, k) => do
    let k ← k env
    if let .prim g xs := e then
      if let some c ← openRead exts comp fn env x ty ct g xs k then return c
    return .let x ty ct e k
  | .jp j ps jc (b, fb) (_, fk) => return .jp j ps jc (← fb env) (← fk (b :: env))
  | .cases x alts d => do
    let mut alts' := []
    for p in alts do alts' := alts' ++ [(p.1, ← p.2.2 env)]
    let d' ← match d with | some (_, a) => some <$> a env | none => pure none
    return .cases x alts' d'
  | .inc x n (_, k) => return .inc x n (← k env)
  | .dec x (_, k) => return .dec x (← k env)
  | .jmp .. | .ret _ | .unreachable => pure c) env c

def program (p : Program) (exts : List ExtFn) (word : Nat) : Program × Array String := Id.run do
  let extended := p.addExtDefaults (exts.filter fun e => introduced.contains e.name)
  let arrays := ArrayLength.Context.of extended.extMap word
  let consts := (p.exts.filter (·.kind matches .const ..)).map (·.name)
  let mut log := #[]
  let mut decls := []
  for d in p.decls do
    let mut d := d
    if let some body := arrays.forward? d then
      log := log.push s!"open\t{d.name}\tforwarded array reads"
      d := { d with body }
    let comp := d.body.fold (fun s c => match c with
      | .let x t _ e _ => if computed consts s t e then s.insert x else s
      | _ => catchall% s) {}
    let (body, st) := (go extended.extMap comp d.name [] d.body).run { next := Decl.firstVar d, nextJ := d.firstJoin }
    if st.log.isEmpty then decls := decls ++ [d]; continue
    log := log ++ st.log
    decls := decls ++ [{ d with body }]
  if log.isEmpty then return (p, log)
  return (extended.withDecls decls, log)

end Hpl.OpenPrim

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def «open» : Pass Unit Unit {} {} where
  name := "open"
  Params := List ExtFn × Nat
  params c _ := (c.pre.vexts, c.flags.word)
  enabled c := !c.flags.off .«open»
  finish := .snapS
  run prm _ p := return (.out (← logged (OpenPrim.program p prm.1 prm.2)), ())

end Hpl.Pipeline.Passes
