module

import Hpl.Front.IRUtil
public import Hpl.Spec.C
public import Hpl.Back.EmitC.View
public import Hpl.Back.C
public import Lean.Data.PersistentHashMap
import Hpl.Front.LeanWf
import Hpl.Back.EmitC.Names
import Hpl.Back.EmitC.ArrOp
import Hpl.Pass.SlotPlan

public section

open Lean

namespace Hpl.EmitC
open Gen

structure JoinTarget where
  params : List (Var × Place.TL)
  label : String

structure DeclCtx where
  input : DeclInput
  prof : Option (Nat × Std.HashMap HookKey (List Report.Finding.Kind)) := none
  fnIdx : Option Nat := none
  deferDec : Bool := false
  drain : Option Nat := none
  drainCalls : List (Name × Nat) := []
  eager : Bool := false
  par : List Name := []
  ctors : List (Var × Nat) := []
  slot : Option Decl.SlotPlan := none
  unroll : Bool := false
  joins : PersistentHashMap JoinId JoinTarget := {}
  jpLoop : Option String := none
  byval : Std.HashSet Var := {}
  drv : Option (Name × Var × Name × String) := none
  lbFrame : Bool := false

structure Ctx extends Shared, DeclCtx, PrimitiveView where
  symOf : Name → Except String String
  adtTab : Std.HashMap Ty.Key AdtInfo
  callees : Callees
  passName : Name → Name := id
  exports : List (Name × String) := []
  boxed : List (Name × String) := []

def Ctx.cur (c : Ctx) : Decl := c.input.decl

def Ctx.index (c : Ctx) : DeclIndex := c.input.index

def Ctx.named (c : Ctx) (n : Name) : List Callee := c.callees.getD n []

structure St where
  items : Array C.Item := #[]
  out : Array C.Stmt := #[]
  site : Nat := 0
  tmp : Nat := 0
  temps : Array (C.Ty × String) := #[]
  gpre : String := ""
  gk : Nat := 0
  nextJp : Nat := 0

abbrev M := ReaderT Ctx (StateT St (Except String))

def Gen.emit (s : C.Stmt) : M Unit := modify fun st => { st with out := st.out.push s }

def Gen.emits (ss : List C.Stmt) : M Unit := ss.forM emit

def Gen.sub (m : M Unit) : M (List C.Stmt) := do
  let o := (← get).out
  modify fun st => { st with out := #[] }
  m
  let r := (← get).out
  modify fun st => { st with out := o }
  return r.toList

def Gen.subR (m : M α) : M (List C.Stmt × α) := do
  let o := (← get).out
  modify fun st => { st with out := #[] }
  let a ← m
  let r := (← get).out
  modify fun st => { st with out := o }
  return (r.toList, a)

def Gen.withTemps (m : M α) : M (α × List (C.Ty × String)) := do
  let o := (← get).temps
  modify fun st => { st with temps := #[] }
  let a ← m
  let r := (← get).temps
  modify fun st => { st with temps := o }
  return (a, r.toList)

def Gen.temp (t : C.Ty) : M String := modifyGet fun st =>
  let x := s!"_e{st.tmp}"
  (x, { st with tmp := st.tmp + 1, temps := st.temps.push (t, x) })

def Gen.bindE (t : C.Ty) (e : C.Expr) : M String := do
  let x ← modifyGet fun st => (s!"_e{st.tmp}", { st with tmp := st.tmp + 1 })
  emit (.decl t x e)
  return x

def Gen.inBlock (m : M Unit) : M Unit := do
  let ss ← sub m
  if ss.any (· matches .decl ..) then emit (.block ss) else emits ss

def Gen.into (x : String) (r : C.Rhs) : M Unit := emits (r.into (some x))

def Gen.eff (r : C.Rhs) : M Unit := emits (r.into none)

def Gen.value (t : C.Ty) : C.Rhs → M C.Expr
  | .pure e => pure e
  | r => do
    let x ← temp t
    into x r
    return .var x

def Gen.condR (c : C.Expr) (a b : M C.Rhs) : M C.Rhs := do
  let (sa, ra) ← subR a
  let (sb, rb) ← subR b
  match sa, ra, sb, rb with
  | [], .pure ea, [], .pure eb => return .pure (.paren (.cond c ea eb))
  | _, _, _, _ => return .ite c (sa, ra) (sb, rb)

def Gen.item (i : C.Item) : M Unit := modify fun st => { st with items := st.items.push i }

def Gen.globalName : M String := modifyGet fun st => (s!"{st.gpre}___k{st.gk}", { st with gk := st.gk + 1 })

def Gen.lit (l : Lit) : M C.Rhs := do
  let (is, r) := litE (← globalName) l
  is.forM item
  return r

def certMsg (tab : String) (x : Var) (extra : String := "") : M C.Expr := do
  return .str s!"leaner -T certify: {tab}: {(← read).cur.name} {v x}{extra}"

private def symE (n : Name) : M String := do
  match (← read).symOf n with
  | .ok s => return s
  | .error e => throw e

def Gen.sym (n : Name) : M String := do
  if let some s := (← read).exports.lookup n then return s
  if let some d := ((← read).named n).find? (·.internal) then
    let f := d.hpl.getD n
    if f != n && ((← read).named f).any (·.internal) then return "hpl_w_" ++ (← symE f)
    return "hpl_" ++ (← symE f)
  symE n

def Ctx.declaresPlain (ctx : Ctx) (g : Name) : Bool :=
  (ctx.named g).any (fun d => !d.internal || !d.assumes) || (ctx.exports.lookup g).isSome

def papSym? (g : Name) (s : String) : M (Option String) := do
  let ctx ← read
  let some d := (ctx.named g).head? | return some s
  if d.pap != .lean && !ctx.declaresPlain g then return none
  match d.pap with
  | .own => return some (← sym g)
  | .args => return some ((← sym g) ++ "___args")
  | .boxed => return ctx.boxed.lookup g
  | .lean => return some s
  | .unavailable => return none

def papSym (g : Name) (s : String) : M String := do
  let some entry ← papSym? g s | throw s!"leaner: internal: missing closure entry for `{g}` (EmitC papSym)"
  return entry

def fixClos : SVal → M SVal
  | .clo f s n fs => return .clo f (← papSym f s) n (← fs.mapM fixClos)
  | .ctor c fs => return .ctor c (← fs.mapM fixClos)
  | v@(.scalar _) | v@(.str _) => pure v

def callSym (n : Name) : M String := do
  let s ← sym n
  return if ((← read).named n).any (·.assumes) then s ++ "___hpl_u" else s

def flatSym (n : Name) (ps : List Ty) (r : Ty) : M String := do
  let c ← read
  if (flatIo c.layout c.adtTab c.inout c.split ps r).isSome then return (← callSym n) ++ "___io" else sym n

def flatOf (g : Name) (k n : Nat) : M (Option (String × String)) := do
  let c ← read
  let some (name, d) := flatEntryFor? (fun h => (c.named h).head?) (·.assumes) g n k | return none
  let (ps, r) := d.flatSig
  return some (trampSym (fkey c.layout c.adtTab c.inout c.split ps r) k, ← flatSym name ps r)

def callee (f : Name) : M String := do
  if (← read).par.contains f then return "hpl_par_" ++ (← sym f)
  callSym f

def Gen.ct (t : Ty) : M String := return cTyIn t

def Gen.ctC (t : Ty) : M C.Ty := return cTyC t

private def Ctx.tl (c : Ctx) (x : Var) : Option Place.TL := c.index.tls[x]?

def Ctx.ty (c : Ctx) (x : Var) : Option Ty := (c.tl x).map (·.lay)

def Ctx.facts (c : Ctx) (x : Var) : Place.Facts := ((c.tl x).map (·.facts)).getD {}

def Gen.val (x : Var) : M C.Expr := do
  let c ← read
  unless c.byval.contains x do return vE x
  return .paren (.cond (.lit (.dec 1)) (vE x) (vE x))

def copyShape (r : Ctx) (w : Var) : Option (Nat × Nat × Nat × Nat) := if r.keep then (r.facts w).keep else none

def eagerShape (r : Ctx) (w : Var) : Option (Nat × Nat × Nat × Nat) := if r.eager then (r.facts w).eager else none

def callArgs (xs : List Var) : M (List C.Expr) := do
  let c ← read
  xs.mapM fun x => do
    if c.lbFrame && (c.facts x).lbFrame then return pcall .lbfOut [← val x, .addr (.var "hpl_hd")] else val x

def regLeaves (d : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (regs regBytes : Nat) (t : Ty) : Option (List (Ty × String)) :=
  if !(t matches .struct ..) || !plainStruct t || !(t.layoutOn? d adts).any (·.1 ≤ regs * regBytes) then none else
  let ls := Slot.leaves t
  if ls.isEmpty || ls.length > regs || ls.any (·.1 matches .sum _) then none else some ls

def Ctx.leaves (c : Ctx) (keep : Bool) (t : Ty) : Option (List (Ty × String)) :=
  if keep then none else regLeaves c.layout c.adtTab c.aggRegs c.regBytes t

def leafVar (x : Var) (p : String) : String := v x ++ "_" ++ p.replace "." "_"

def leafE (e : C.Expr) (p : String) : C.Expr := (p.splitOn ".").foldl .member e

def Gen.cParams (d : Decl) (ty : Decl.Param → C.Ty) (over : Decl.Param → Option (C.Ty × String) := fun _ => none) : M (List (C.Ty × String)) := do
  let c ← read
  let k := c.keepsAbi d
  return d.formals.flatMap fun p => match over p, c.leaves k p.tl.lay with
    | some param, _ => [param]
    | none, some ls => ls.map fun (lt, path) => (cTyC lt, leafVar p.x path)
    | none, none => [(ty p, v p.x)]

def Gen.ioParams (d : Decl) (x : Var) (nm : Option String := none) : M (List (C.Ty × String)) :=
  cParams d (fun p => cTyC p.tl.lay) fun p => if p.x == x then some (C.Ty.ptr (cTyC p.tl.lay), nm.getD (v x)) else none

def Gen.unflat (d : Decl) (skip : Var → Bool := fun _ => false) : M (List (C.Ty × String) × List C.Stmt) := do
  let c ← read
  let k := c.keepsAbi d
  let fs := d.params.filterMap fun (x, t) => if skip x then none else (c.leaves k t.lay).map (x, t.lay, ·)
  return (fs.map fun (x, t, _) => (cTyC t, v x), fs.flatMap fun (x, _, ls) => ls.map fun (_, p) => C.Stmt.set (leafE (vE x) p) (.var (leafVar x p)))

def Gen.fwd (d : Decl) (arg : Var → C.Expr) : M (List C.Expr) := do
  let c ← read
  let k := c.keepsAbi d
  return d.params.flatMap fun (x, t) => match c.leaves k t.lay with
    | some ls => ls.map fun (_, p) => C.Expr.var (leafVar x p)
    | none => [arg x]

def Gen.argFor (keep : Bool) (t : Ty) (x : Var) (e : C.Expr) : M (List C.Expr) := do
  match (← read).leaves keep t with
  | none => return [e]
  | some ls =>
    let b ← if e == vE x || e == .paren (.cond (.lit (.dec 1)) (vE x) (vE x)) then pure (vE x) else do
      let y ← temp (cTyC t)
      emit (.assign y e)
      pure (.var y)
    return ls.map fun (_, p) => leafE b p

def Gen.argsFor (keep : Bool) (ts : List Ty) (xs : List Var) : M (List C.Expr) := do
  let es ← callArgs xs
  return (← ((xs.zip es).zipIdx.mapM fun ((x, e), i) => match ts[i]? with
    | some t => argFor keep t x e
    | none => pure [e])).flatten

def Gen.argsTo (f : Name) (xs : List Var) : M (List C.Expr) := do
  let c ← read
  match (c.named f).head? with
  | some d => argsFor d.keepsAbi (d.params.map (·.2)) xs
  | none => callArgs xs

def allocCtor (c : Ctx) (x : Var) : String := if c.poolGive && ((c.facts x).object.bind (·.dropKey)).isSome then "hpl_alloc_ctor" else "lean_alloc_ctor"

def knownObjs (c : Ctx) (byType : Bool) (x : Var) : Option Nat :=
  if c.deferDec || !(c.ty x matches some .obj) then none
  else if byType then (c.facts x).object.bind (·.objs) else c.ctors.lookup x

def neverScalar (c : Ctx) (x : Var) : Bool :=
  (c.ty x matches some .obj) && (c.facts x).heap

def ensureT (t? : Option Ty) (arg : C.Expr) : M C.Rhs := do
  return crhs (ArrOp.ensureSym (← read).layout t?) [arg]

def ensureE (x : Var) (arg : C.Expr) : M C.Rhs := do ensureT ((← read).ty x) arg

def Gen.setTo (lhs : C.Expr) (t : C.Ty) (r : C.Rhs) : M Unit := do
  match lhs, r with
  | .var x, r => into x r
  | lhs, .pure e => emit (.set lhs e)
  | lhs, r => do emit (.set lhs (← value t r))

end Hpl.EmitC
