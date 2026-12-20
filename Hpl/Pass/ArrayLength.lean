module

public import Hpl.Front.IR.Decl
import Hpl.Front.CodeKit
import Hpl.Front.IRUtil
import Hpl.Front.PrimSym

public section

namespace Hpl.ArrayLength

open Std

structure Context where
  prims : HashMap Lean.Name (AOp × List Bool)
  usizeLimit : Nat

def Context.of (exts : HashMap Lean.Name ExtFn) (word : Nat) : Context :=
  let prims := Prim.rows.foldl (fun m row =>
    let entry : Option (AOp × Bool) := match row.op with
      | .empty _ => some (.mkEmpty, true)
      | .arr _ op => some (op, false)
      | _ => none
    match entry with
    | none => m
    | some (op, empty) => row.names.foldl (fun m f =>
      let ext? := exts[f]?.filter (!·.foreign)
      let ok (e : ExtFn) := if empty then e.op == some row.op else match e.kind with
        | .standard sym => row.op.sym? == some sym
        | _ => false
      match ext?.filter ok with
      | some e => m.insert f (op, e.params.map fun p => !empty && !p.erased)
      | none => m) m) {}
  { prims, usizeLimit := 2 ^ word }

private def operation? (ctx : Context) : Expr → Option (AOp × List Operand)
  | .op (.arr op _) args => some (op, args)
  | .prim f args => do
    let (op, live) ← ctx.prims[f]?
    guard (args.length == live.length)
    return (op, ((args.zip live).filter (·.2)).map (·.1))
  | _ => catchall% none

private def kind? (ctx : Context) : Expr → Option AOp
  | .op (.arr op _) _ => some op
  | .prim f _ => ctx.prims[f]?.map (·.1)
  | _ => catchall% none

private structure Cells where
  writes : Lean.PersistentHashMap Nat Operand := {}
  initial : Option Operand := none

private inductive Fact where
  | array (n : Nat) (cells : Cells)
  | number (n : Nat)

private abbrev Env := Lean.PersistentHashMap Var Fact

private def value? (env : Env) (a : Operand) : Option Fact :=
  if a.cast.isNone then env.find? a.var else none

private def length? (env : Env) (a : Operand) : Option Nat := do
  let .array n _ ← value? env a | none
  return n

private def number? (env : Env) (a : Operand) : Option Nat := do
  let .number n ← value? env a | none
  return n

private def resultLength? (env : Env) (op : AOp) (args : List Operand) : Option Nat := do
  match op, args with
  | .mkEmpty, _ => return 0
  | .replicate, [n, _] => number? env n
  | .push, [a, _] => return (← length? env a) + 1
  | .pop, [a] => return (← length? env a) - 1
  | .append, [a, b] => return (← length? env a) + (← length? env b)
  | .shrink, [a, n] => return min (← length? env a) (← number? env n)
  | .reverse, [a] | .swap, [a, _, _] | .swapIfInBounds, [a, _, _]
  | .set, [a, _, _] | .set!, [a, _, _] | .uset, [a, _, _] => length? env a
  | _, _ => none

private def sizeLiteral? (op : AOp) (n : Nat) : Option Lit :=
  match op with
  | .size => some (.nat n)
  | .usize => some (.int .usize n)
  | _ => none

def emptySize? (usize : Bool) : Expr → Option Lit
  | .prim f _ => do
    let _ ← Prim.emptyOf? f
    let n ← resultLength? {} .mkEmpty []
    sizeLiteral? (if usize then .usize else .size) n
  | _ => none

private abbrev Types := HashMap Var Place.TL

private def updated (env : Env) (op : AOp) (args : List Operand) : Cells := Id.run do
  if let (.replicate, [_, v]) := (op, args) then return { initial := some v }
  let some a := args.head? | return {}
  let some (.array n cells) := value? env a | return {}
  match op, args with
  | .push, [_, v] => return { cells with writes := cells.writes.insert n v }
  | .pop, _ | .shrink, _ => return cells
  | .set, [_, i, v] | .set!, [_, i, v] | .uset, [_, i, v] =>
    let some j := number? env i | return {}
    if j < n then return { cells with writes := cells.writes.insert j v }
  | _, _ => pure ()
  return {}

private def read? (tys : Types) (env : Env) (t : Place.TL) (op : AOp) (args : List Operand) : Option Operand := do
  guard (op.arr? == some .get)
  let i :: a :: _ := args.reverse | none
  let .array n cells ← value? env a | none
  let j ← number? env i
  guard (j < n)
  let v ← cells.writes.find? j <|> cells.initial
  guard (v.cast.isNone && (← tys[a.var]?).key.elem? == some t.key)
  let src ← tys[v.var]?
  guard (src.semantic.beq t.semantic && src.lay.sameStorage t.lay)
  return v

private def analyze (ctx : Context) (types : Option Types) (env : Env) (t : Place.TL) (ct : Bool) (e : Expr) :
    Option Expr × Option Fact := Id.run do
  if !ct then
    match e with
    | .var a => return (none, value? env a)
    | .lit (.nat n) => return (none, some (.number n))
    | .lit (.int .usize n) => if n < ctx.usizeLimit then return (none, some (.number n))
    | .conv c a =>
      if c.mode == .copy &&
          (match c.src, c.dst with | .arr _, .arr _ | .arr _, .obj | .obj, .arr _ => true | _, _ => catchall% false) then
        return (none, (length? env a).map (.array · {}))
    | _ => catchall% pure ()
  let some (op, args) := operation? ctx e | return (none, none)
  if let some tys := types then
    if let some v := read? tys env t op args then return (some (.var v), value? env v)
  else
    if ct then return (none, none)
    if let some n := args.head?.bind (length? env) then
      if (op != .usize || n < ctx.usizeLimit) then
        if let some l := sizeLiteral? op n then
          return (some (.lit l), some (.number n))
  let some n := resultLength? env op args | return (none, none)
  return (none, some (.array n (if types.isSome then updated env op args else {})))

private def replacements (ctx : Context) (types : Option Types) (c : Code) : StateM (HashMap Var Expr) Unit :=
  Code.walk (ρ := Env) (fun env _ fc => match fc with
    | .let x t ct e k => do
      let (replacement, fact?) := analyze ctx types env t ct e
      if let some r := replacement then modify (·.insert x r)
      k (fact?.elim env (env.insert x))
    | .inc _ _ k | .dec _ k => k env
    | .jp _ _ _ b k => b env *> k env
    | .cases _ alts d => do
      for (_, a) in alts do a env
      if let some a := d then a env
    | .jmp .. | .ret _ | .unreachable => pure ()) {} c

private def rewrite? (ctx : Context) (types : Option Types) (dead : Var → Expr → Bool) (c : Code) : Option Code := do
  let replace := ((replacements ctx types c).run {}).2
  guard (!replace.isEmpty)
  return (c.dceMap replace.getD
    (fun x e => dead x e || (kind? ctx e).any (· matches .mkEmpty | .push))).1

def Context.forward? (ctx : Context) (d : Decl) : Option Code := do
  let hasOp (p : AOp → Bool) := d.body.any fun
    | .let _ _ _ e _ => (kind? ctx e).any p
    | _ => catchall% false
  guard (hasOp (· matches .push | .replicate | .uset | .set | .set!) && hasOp (·.arr? == some .get))
  rewrite? ctx (some d.tlMap) (fun _ e => e matches .lit _ | .var _) d.body

def Context.finish? (ctx : Context) (tidy : Bool) (dead : Var → Expr → Bool) (c : Code) : Option Code := do
  let reads := c.any fun
    | .let _ _ false e _ => (kind? ctx e).any (· matches .size | .usize)
    | _ => catchall% false
  if reads then
    if let some body := rewrite? ctx none dead c then return body
  guard tidy
  return (c.dce dead).1

end Hpl.ArrayLength
