module

import Hpl.Front.Analysis
public import Hpl.Front.IR.Decl
import Hpl.Front.PrimSym

public section

namespace Hpl.Par

open Lean

def frozenVal : Name := `LeanerPar.Frozen.val

end Hpl.Par

namespace Hpl.Version

open Std

def renameExpr (ren : HashMap Var Var) (e : Expr) : Expr := e.mapOps fun y => y.map fun v => ren.getD v v

def substOp (σ : HashMap Var Operand) (a : Operand) : Operand := a.subst fun v => σ.getD v (.of v)

@[expose] def substExpr (σ : HashMap Var Operand) (e : Expr) : Expr := e.mapOps (substOp σ)

def substWrite (ren : HashMap Var Operand) (dst : Var) (rhs : Expr) (w : Decl.Write) (out : Decl.Writes) : Decl.Writes :=
  out.add dst rhs (substOp ren (.of w.target)).var w.authority

def ofVars (ren : HashMap Var Var) : HashMap Var Operand := ren.fold (fun m k v => m.insert k (.of v)) {}

end Hpl.Version

namespace Hpl.Reuse

open Std

def liveIn (x : Var) (jps : HashMap JoinId Bool) (c : Code) : Bool :=
  Code.walk (ρ := HashMap JoinId (Thunk Bool)) (fun env _ fc => match fc with
    | .let _ _ _ e k => (Expr.vars e).contains x || k env
    | .cases y alts d => y.var == x || alts.any (·.2 env) || d.any (· env)
    | .jp j _ _ b k => k (env.insert j (Thunk.mk fun _ => b env))
    | .jmp j ys => ys.any (·.var == x) || (match env[j]? with | some t => t.get | none => jps.getD j false)
    | .ret y => y.var == x
    | .unreachable => false
    | .inc y _ k | .dec y k => y == x || k env) {} c

abbrev Shape := Nat × Nat × Nat

def boxCtor (mks : HashMap Var (List Operand)) : Expr → Option Expr
  | .conv c v => do
    guard (c.mode == .copy && c.dst == .obj)
    let .struct nm r := c.src | none
    guard (Ty.struct nm r).fixed?.isNone
    let vs ← mks[v.var]?
    guard (vs.length == r.fields.length)
    let slots ← (r.fields.zip vs).mapM fun ((loc, ft), x) => match loc, ft with
      | .obj i, .obj => some (Slot.Of.obj i, x)
      | .usize i, .usize => some (Slot.Of.usize i, x)
      | .scalar w o _, t@(.u8) | .scalar w o _, t@(.u16) | .scalar w o _, t@(.u32) | .scalar w o _, t@(.u64)
      | .scalar w o _, t@(.f64) | .scalar w o _, t@(.f32) | .scalar w o _, t@(.bool) => some (Slot.Of.scalar w o t, x)
      | _, _ => catchall% none
    return .ctor r.cidx r.leanHdr.objs r.leanHdr.usize r.leanHdr.ssize slots
  | _ => none

def allocOf (mks : HashMap Var (List Operand)) (e : Expr) : Option Expr :=
  match e with | .ctor .. => some e | _ => boxCtor mks e


def reaches (fb : HashMap JoinId Bool) (c : Code) : Bool :=
  let A : Analysis (Analysis.T Id Bool) Unit Bool Bool := {
    node := fun _ _ fc => match fc with
      | .let _ _ _ _ (_, k) | .inc _ _ (_, k) | .dec _ (_, k) => k ()
      | .cases _ alts d => do
        for a in alts do if ← a.2.2 () then return true
        match d with
        | some (_, a) => a ()
        | none => return false
      | .ret _ | .unreachable | .jp .. | .jmp .. => return false
    jump := fun _ _ _ e => pure (e, e.getD false)
    jp := Analysis.back fun _ b => b }
  (A.run () c).run' fb

def copyable (sh : Shape) (n : Nat) (found : Bool) (c : Code) : Bool := Code.walk (fun (n, found) _ fc => match fc with
  | .let _ _ _ e k => n > 0 && k (n - 1, found || (match e with | .ctor _ s u ss _ => (s, u, ss) == sh | _ => false))
  | .ret _ => found
  | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. | .dec .. => false) (n, found) c

attribute [irreducible] copyable

def mksOf (m : HashMap Var (List Operand)) (c : Code) : HashMap Var (List Operand) := c.fold (fun m c => match c with
  | .let v _ _ (.mk vs) _ => m.insert v vs
  | _ => m) m

section
set_option linter.unusedSimpArgs false

end

attribute [irreducible] mksOf

end Hpl.Reuse

namespace Hpl.RC

open Std

abbrev VarSet := Std.HashSet Var

structure Ctx where
  objs : VarSet
  unowned : VarSet
  masks : Std.HashMap Lean.Name (List Bool)
  consts : Std.HashSet Lean.Name
  derived : Std.HashMap Var Var := {}
  stable : VarSet := {}
  projOwn : Bool := false
  uniq : VarSet := {}
  jpar : Std.HashMap JoinId (List Var) := {}
  jpp : VarSet := {}
  jlent : Std.HashMap JoinId (List Var) := {}
  inv : VarSet := {}

def boxClass : Ty → Option Nat
  | .u64 | .f64 => some 8
  | .usize => some 0
  | _ => catchall% none

def boxable (bt : Ty) (b : UInt64) : Bool :=
  match bt with
  | .f64 => (Float.ofBits b).toBits == b
  | _ => true

def litBits : Expr → Option UInt64
  | .lit (.int t n) => some (match t with
    | .bool | .u8 => n.toUInt64 &&& 0xFF | .u16 => n.toUInt64 &&& 0xFFFF | .u32 => n.toUInt64 &&& 0xFFFFFFFF | .u64 | .usize | .f64 | .f32 | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => n.toUInt64)
  | .lit (.f64 b) => if (Float.ofBits b).toBits == b then some b else none
  | _ => catchall% none

def intWord (iop : Lean.Name → Option String) (vals : Std.HashMap Var SVal) (iw : Std.HashMap Var Int) : Expr → Option Int
  | .prim f [a] => match (iop f).bind Prim.intOp?, vals[a.var]?, iw[a.var]? with
    | some .ofNat, some (.scalar n), _ => some n
    | some .negSucc, some (.scalar n), _ => some (-(n : Int) - 1)
    | some .neg, _, some v => some (-v)
    | _, _, _ => catchall% none
  | _ => none

def staticExpr (lits : Std.HashMap Var UInt64) (vals : Std.HashMap Var SVal) (iw : Std.HashMap Var Int) (key : Ty.Lean) (e : Expr) : Expr × Option SVal :=
  match e with
  | .lit (.nat n) => (e, if n < 2 ^ 63 then some (.scalar n) else none)
  | .lit .erased => (e, some (.scalar 0))
  | .lit (.str s) => (e, some (.str s))
  | .ctor cidx 0 0 0 [] => (e, some (.scalar cidx))
  | .conv c y => match c.kind key with
    | .box =>
      let bt := c.held
      match boxClass bt, lits[y.var]?, iw[y.var]? with
      | some _, some b, _ => if boxable bt b then (.lit (.boxed bt b), none) else (e, none)
      | _, _, some v => match bt with
        | .int => if -2 ^ 31 ≤ v && v < 2 ^ 31 then let n := (v % 2 ^ 32).toNat; (.lit (.nat n), some (.scalar n)) else (e, none)
        | _ => (e, none)
      | _, _, _ => (e, none)
    | .unbox | .rebox | .natSmall | .natBox | .retag | .reshape => (e, none)
  | .pap fn sym arity ys =>
    let vs := ys.map (vals[·.var]?)
    if vs.all (·.isSome) then let s := SVal.clo fn sym arity (vs.filterMap id); (.lit (.static s), some s) else (e, none)
  | .ctor cidx size 0 0 fs =>
    let vs := (List.range size).map fun i => (fs.find? (·.1 == .obj i)).bind fun (_, y) => vals[y.var]?
    if size > 0 && fs.length == size && vs.all (·.isSome) then let s := SVal.ctor cidx (vs.filterMap id); (.lit (.static s), some s) else (e, none)
  | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.boxed ..) | .lit (.static _) | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => (e, none)

def iopsOf (p : Program) : Std.HashMap Lean.Name String :=
  p.exts.foldl (init := {}) fun m e => match e.int, e.kind with | true, .standard c => m.insert e.name c | _, _ => m

def constsOf (p : Program) : Std.HashSet Lean.Name :=
  p.exts.foldl (init := {}) fun s e => match e.kind with | .const .. => s.insert e.name | _ => if e.name == Par.frozenVal then s.insert e.name else s

def sumsOf (p : Program) : Std.HashMap Ty.Key (List (List Ty)) :=
  p.adts.foldl (fun m a => if a.byValue then m.insert a.name a.vals else m) {}

end Hpl.RC
