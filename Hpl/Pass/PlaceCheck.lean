module

import Hpl.Front.CodeKit
import Hpl.Pass.PlaceSub
public import Hpl.Spec.Place
import Hpl.Pass.Place

public section

set_option autoImplicit false

namespace Hpl.Place
open Std

mutual
def ltyName : LTy → String
  | .scalar => "scalar" | .leaf => "leaf" | .any => "any" | .never => "never"
  | .data n [] => s!"data {n}"
  | .data n (a :: as) => s!"data {n} [{ltyNames (a :: as)}]"
  | .array e => s!"array ({ltyName e})"
  | .fn ps r => s!"fn [{ltyNames ps}] ({ltyName r})"
  | .var i [] => s!"var {i}"
  | .var i (a :: as) => s!"var {i} [{ltyNames (a :: as)}]"
  | .lam k b => s!"lam {k} ({ltyName b})"
def ltyNames : List LTy → String
  | [] => ""
  | [t] => ltyName t
  | t :: u :: ts => ltyName t ++ ", " ++ ltyNames (u :: ts)
end

def laysB (G : Types) (top : Bool) : Nat → LTy → Ty → Bool
  | 0, _, _ => false
  | n + 1, a, t =>
    match a with
    | .any => top || t == .obj || !t.holds
    | .scalar | .never => true
    | .fn .. | .var .. => t == .obj
    | .lam .. => false
    | .leaf =>
      t == .obj || t == .int || !t.holds ||
        (match t with
         | .arr e => !e.holds
         | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .adt _ | .sum _ | .struct .. | .u128 => false)
    | .data .. =>
      (match t with
       | .obj => true
       | .adt k | .sum k => (G.of k).any fun t' => subB G true (2 * G.insts.length + 8) [] t' a
       | .struct _ r =>
         (match (G.ctors a)[r.cidx]? with
          | some ls => ls.length == r.fields.length && (ls.zip r.fields).all fun p => laysB G top n p.1.ty p.2.2
          | none => false)
       | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .int | .arr _ | .u128 => false)
    | .array e =>
      (match t with
       | .obj => true
       | .arr u => laysB G top n e u
       | .struct _ { fields := fs, .. } => fs.all fun q => laysB G top n e q.2
       | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .int | .adt _ | .sum _ | .u128 => false)

inductive Site where
  | bind (K : List (Var × Nat)) (x : Var) (t : TL) (ct : Bool) (e : Expr)
  | jp (j : JoinId) (ps : List (Var × TL))
  | jmp (j : JoinId) (ys : List Operand)
  | ret (r : Operand)

def sites (K : List (Var × Nat)) (c : Code) : List Site :=
  Code.walk (ρ := List (Var × Nat)) (γ := List Site) (fun K _ fc => match fc with
  | .let x t ct e k => .bind K x t ct e :: k (fact x K e)
  | .jp j ps _ b k => .jp j ps :: (b K ++ k K)
  | .cases x alts d => alts.flatMap (fun a => a.2 ((x, a.1) :: K)) ++ (match d with | some a => a K | none => [])
  | .inc _ _ k | .dec _ k => k K
  | .jmp j ys => [.jmp j ys]
  | .ret r => [.ret r]
  | .unreachable => []) K c

abbrev Key := Lean.Name × Option Var

structure Viol where
  key : Key
  clause : String
  kind : String
  fix : LTy → LTy
  src : LTy := .any
  from_ : Lean.Name × Var := (.anonymous, 0)

def ekind : Expr → String
  | .lit _ => "lit" | .var _ => "var" | .call .. => "call" | .prim .. => "prim" | .ctor .. => "ctor" | .proj .. => "proj"
  | .conv cv _ => match cv.layKind with
    | .box => "box" | .unbox => "unbox" | .rebox => "boxReuse" | .natSmall => "natSmall" | .natBox => "natBox" | .retag => "retag" | .reshape => "reshape"
  | .pap .. => "pap" | .ap .. => "ap" | .arith .. => "arith" | .natCmp .. => "natCmp" | .mk _ => "mk" | .field .. => "field"
  | .vmk .. => "vmk" | .vfield .. => "vfield" | .op (.arr ..) _ => "aop" | .op (.clo (.call _)) _ => "prim" | .op .. => catchall% "op" | .reset .. => "reset" | .reuse .. => "reuse" | .wide .. => "wide"

private def Types.partFix (G : Types) (s : Step) (ty : LTy) : LTy → LTy
  | .array e => if s == .elem then .array (G.lub e ty) else .any
  | a => G.widen a fun d => d != a && (G.step d s).any (G.le ty ·)

structure Cx where
  P : Program
  G : Types
  cfg : Cfg
  top : Bool
  vars : HashMap (Lean.Name × Var) TL
  decls : HashMap Lean.Name Decl
  shapes : HashMap (List Nat) (List LTy)

def Cx.of (P : Program) (cfg : Cfg) (top : Bool) : Cx :=
  let G := Types.ofProgram P
  { P, cfg, top, G
    vars := P.decls.foldl (fun m d => d.foldBinders (fun m x t => m.insert (d.name, x) t) m) {}
    decls := P.declMap
    shapes := G.insts.foldl (fun m t => let k := (G.ctors t).map (·.length); m.insert k (t :: m.getD k [])) {} }

def layName : Ty → String
  | .obj => "obj" | .int => "int" | .arr t => s!"arr({layName t})" | .adt n => s!"adt {n}" | .sum n => s!"sum {n}"
  | .struct n r => s!"struct {n}#{r.cidx}"
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => "word"

def hasPlaces (t : LTy) : Bool := isData t || isArray t || t.isFn

private def Cx.layTy (c : Cx) : Ty → Option LTy
  | .adt m | .sum m => c.G.of m
  | .struct nm _ =>
    nm.untuple.leanType?.bind fun t => (c.P.types.find? (·.key == t)).bind (·.place)
  | .arr t => if t.holds then some (.array ((c.layTy t).getD .any)) else none
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => none

private def Cx.srcTy (c : Cx) (tl : TL) : Expr → LTy
  | .ctor .. | .reuse .. | .mk _ | .vmk .. => if hasPlaces tl.ty then tl.ty else (c.layTy tl.lay).getD tl.ty
  | .op (.arr op _) _ =>
    (match op with
     | .mkEmpty | .replicate => if isArray tl.ty then tl.ty else (c.layTy tl.lay).getD (.array .any)
     | .size => if tl.ty == .any && tl.lay == .obj then .leaf else tl.ty
     | .extract | .usize | .small _ | .get | .uget | .getBor | .ugetBor | .get! | .getBor! | .set! | .set | .uset | .push | .pop | .swap | .swapIfInBounds | .reverse | .shrink | .append => tl.ty)
  | .pap .. => if tl.ty.isFn then tl.ty else .closure
  | .lit .erased => if tl.ty == .any then .scalar else tl.ty
  | .lit _ | .var _ | .call .. | .prim .. | .op .. | .proj .. | .conv .. | .ap .. | .arith .. | .natCmp .. | .field .. | .vfield .. | .reset .. | .wide .. => tl.ty

private def Cx.sig (c : Cx) (g : Lean.Name) : Option (List Nat × List LTy × LTy) :=
  match c.decls[g]? with
  | some d => some (d.tvars, d.formals.map (·.tl.ty), d.ret.ty)
  | none => c.G.sig g

private def Cx.extSig (c : Cx) (look : Var → Option TL) (tx : LTy) (ys : List Operand) (s : List Nat × List LTy × LTy) :
    List Operand × List LTy × LTy :=
  let ts := c.G.targs true s.1 s.2.1 s.2.2 (ys.map fun y => (lookOp look y).map (·.ty)) tx
  (ys, s.2.1.map (·.inst ts), s.2.2.inst ts)

private def Cx.siteSig (c : Cx) (look : Var → Option TL) (tx : LTy) : Expr → Option (List Operand × List LTy × LTy)
  | .call g ys => (c.sig g).map fun s =>
    let ts := c.G.targs (!c.decls.contains g) s.1 s.2.1 s.2.2 (ys.map fun y => (lookOp look y).map (·.ty)) tx
    (ys, s.2.1.map (·.inst ts), s.2.2.inst ts)
  | .prim g ys => (c.G.sig g).map (c.extSig look tx ys)
  | .pap g _ _ ys => (c.sig g).map fun s =>
    let ts := c.G.targs (!c.decls.contains g) s.1 (s.2.1.take ys.length) (LTy.arrow (s.2.1.drop ys.length) s.2.2) (ys.map fun y => (lookOp look y).map (·.ty)) tx
    (ys, (s.2.1.take ys.length).map (·.inst ts), LTy.arrow ((s.2.1.drop ys.length).map (·.inst ts)) (s.2.2.inst ts))
  | .ap f ys => (lookOp look f).bind fun tf => (tf.ty.applied ys.length).map fun u => (ys, tf.ty.argTys, u)
  | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => none
  | .op o ys => o.place.map (c.extSig look tx ys)

private def Cx.owner (c : Cx) : Expr → Option Decl
  | .call g _ | .pap g _ _ _ => c.decls[g]?
  | .prim .. | .ap .. | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none

private def Cx.capture (c : Cx) : Expr → Step → Option (Option (Lean.Name × Var × TL))
  | .pap g _ _ _, .capture _ i => some ((c.decls[g]?).bind fun gd => gd.formals[i]?.map (g, ·.binder))
  | .pap .., .field .. | .pap .., .elem => some none
  | .lit _, _ | .var _, _ | .call .., _ | .prim .., _ | .ctor .., _ | .proj .., _ | .conv .., _ | .ap .., _ | .arith .., _ | .natCmp .., _ | .mk _, _ | .field .., _ | .vmk .., _ | .vfield .., _ | .op .., _ | .reset .., _ | .reuse .., _ | .wide .., _ => none

def Cx.violations (c : Cx) : Array Viol := Id.run do
  let G := c.G
  let le (a b : LTy) : Bool := G.le a b
  let mut out : Array Viol := #[]
  for d in c.P.decls do
    let f := d.name
    let look (y : Var) : Option TL := c.vars[(f, y)]?
    let T (y : Var) : Option LTy := (look y).map (·.ty)
    let TO (a : Operand) : Option LTy := (lookOp look a).map (·.ty)
    let lays (x : Var) (tl : TL) (kind : String) : Option Viol :=
      if laysB G c.top laysFuel tl.ty tl.lay then none else some { key := (f, some x), clause := "lays", kind, fix := fun _ => .any }
    for q in d.params do
      if let some v := lays q.1 q.2 "param" then out := out.push v
    unless laysB G c.top laysFuel d.ret.ty d.ret.lay do out := out.push { key := (f, none), clause := "ret-lays", kind := "result", fix := fun _ => .any }
    let mut jps : HashMap JoinId (List Var) := {}
    for s in sites [] d.body do
      match s with
      | .bind K x tl ct e =>
        let k := ekind e
        if let some v := lays x tl k then out := out.push v
        let tx := tl.ty
        if tx != .any then
          unless srcOkWith G c.cfg look K x tl ct e do out := out.push { key := (f, some x), clause := "source", kind := k, fix := fun _ => .any }
          for p in typedWith G c.cfg look K x ct e do
            if let some ty := TO p.1 then
              match p.2 with
              | .same => unless le ty tx do out := out.push { key := (f, some x), clause := "same", kind := k, fix := (G.lub · ty), src := ty }
              | .child st =>
                match G.step ty st with
                | some u => unless le u tx do out := out.push { key := (f, some x), clause := "child", kind := k, fix := (G.lub · u), src := u }
                | none => out := out.push { key := (f, some x), clause := "child-none", kind := k, fix := fun _ => .any, src := ty }
              | .part st =>
                match c.capture e st with
                | some none => pure ()
                | some (some _) => pure ()
                | none => unless (G.step tx st).any (le ty ·) do out := out.push { key := (f, some x), clause := "part", kind := k, fix := G.partFix st ty, src := ty }
        if let some (ys, ps, r) := c.siteSig look (if ct then .any else tx) e then
          if tx != .any && !ct then
            unless le r tx do out := out.push { key := (f, some x), clause := "result", kind := k, fix := (G.lub · r), src := r }
          for (p, i) in (ys.zip ps).zipIdx do
            if let some ty := TO p.1 then
              unless le ty p.2 do
                match (c.owner e).bind fun gd => gd.formals[i]?.map fun q => (gd.name, q.x) with
                | some (g, q) => out := out.push { key := (g, some q), clause := "call", kind := "param", fix := (G.lub · ty), src := ty, from_ := (f, p.1.var) }
                | none => out := out.push { key := (f, some x), clause := "sig-arg", kind := k, fix := id, src := ty, from_ := (f, p.1.var) }
      | .jp j ps =>
        jps := jps.insert j (ps.map (·.1))
        for q in ps do
          if let some v := lays q.1 q.2 "jparam" then out := out.push v
      | .jmp j ys =>
        for (q, y) in (jps.getD j []).zip ys do
          if let (some tq, some ty) := (T q, TO y) then
            unless le ty tq do out := out.push { key := (f, some q), clause := "jump", kind := "jparam", fix := (G.lub · ty), src := ty, from_ := (f, y.var) }
      | .ret r =>
        if let some tr := TO r then
          unless le tr d.ret.ty do out := out.push { key := (f, none), clause := "rets", kind := "result", fix := (G.lub · tr), src := tr, from_ := (f, r.var) }
  return out

private def Cx.apply (c : Cx) (vs : Array Viol) : Program × Nat := Id.run do
  let mut tab : HashMap Key LTy := {}
  let mut n := 0
  for v in vs do
    let cur : LTy := (tab[v.key]?).getD (match v.key with
      | (f, some x) => ((c.vars[(f, x)]?).map (·.ty)).getD .any
      | (f, none) => ((c.decls[f]?).map (·.ret.ty)).getD .any)
    let new := v.fix cur
    let new := if new == cur then .any else new
    unless tab.contains v.key do n := n + 1
    tab := tab.insert v.key new
  let decls := c.P.decls.map fun d =>
    let T (x : Var) (tl : TL) : TL := match tab[(d.name, some x)]? with | some t => tl.withTy t | none => tl
    { d.mapTL T with
             ret := match tab[(d.name, (none : Option Var))]? with | some t => d.ret.withTy t | none => d.ret }
  return (c.P.withDecls decls, n)

def bump (m : HashMap String Nat) (k : String) : HashMap String Nat := m.insert k (m.getD k 0 + 1)

def callOf? : Expr → Option Lean.Name
  | .call g _ => some g
  | .lit _ | .var _ | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none

private def papOf? : Expr → Option Lean.Name
  | .pap g _ _ _ => some g
  | .lit _ | .var _ | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none

def Cx.openWhy (c : Cx) : HashMap Lean.Name String := Id.run do
  let mut paps : HashSet Lean.Name := {}
  let mut called : HashSet Lean.Name := {}
  for d in c.P.decls do
    for st in sites [] d.body do
      match st with
      | .bind _ _ _ _ e =>
        if let some g := papOf? e then paps := paps.insert g
        match e with
        | .call g _ => if g != d.name then called := called.insert g
        | .lit _ | .var _ | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => pure ()
      | .jp .. | .jmp .. | .ret _ => pure ()
  return c.P.decls.foldl (fun s d => if c.cfg.fixed d.name then s.insert d.name "fixed" else if paps.contains d.name then s.insert d.name "pap"
    else if !called.contains d.name then s.insert d.name "uncalled" else s) {}

def Cx.opened (c : Cx) : HashSet Lean.Name := c.openWhy.fold (fun s n _ => s.insert n) {}

def closeLoop (cfg : Cfg) (top : Bool) : Nat → Program → Program × Nat × Nat
  | 0, P => (P, 0, (Cx.of P cfg top).violations.size)
  | n + 1, P =>
    let c := Cx.of P cfg top
    let all := c.violations
    let vs := all.filter (·.clause != "sig-arg")
    if vs.isEmpty then (P, 0, all.size)
    else
      let (P', k) := c.apply vs
      let (Q, m, o) := closeLoop cfg top n P'
      (Q, k + m, o)

private def laysFix (G : Types) (tl : TL) : TL := if laysB G true laysFuel tl.ty tl.lay then tl else tl.withTy .any

private def castArg (le : LTy → LTy → Bool) (look : Var → Option TL) (y : Operand) (want : LTy) : StateM Nat Operand :=
  if (lookOp look y).all (le ·.ty want) then pure y else do
    modify (· + 1)
    pure { y with cast := some want }

private def castArgs (le : LTy → LTy → Bool) (look : Var → Option TL) (ys : List Operand) (want : Nat → Option LTy) : StateM Nat (List Operand) :=
  ys.zipIdx.mapM fun p =>
    match want p.2 with
    | some t => castArg le look p.1 t
    | none => pure p.1

private def castLet (c : Cx) (le : LTy → LTy → Bool) (look : Var → Option TL) (K : List (Var × Nat)) (x : Var) (tl : TL) (ct : Bool) (e : Expr) : StateM Nat (Bool × Expr) := do
  let G := c.G
  if ct then return (ct, e)
  let wantOf (st : Step) : Option LTy × Bool := match c.capture e st with
    | some none => (none, false)
    | some (some _) => (none, false)
    | none => if tl.ty == .any then (none, false) else match G.step tl.ty st with
      | some u => (some u, false)
      | none => (none, true)
  let ops := e.ops.toArray
  let base := ops.foldl (fun m a => max m a.var) x + 1
  let lookN (y : Var) : Option TL := if y ≥ base then (ops[y - base]?).bind fun a => look a.var else look y
  let KN := K ++ ops.toList.zipIdx.filterMap fun p => (K.lookup p.1.var).map (base + p.2, ·)
  let es := typedWith G c.cfg lookN KN x false (e.mapOpsIdx fun i a => { a with var := base + i })
  let mut fl : List (Nat × LTy) := []
  let mut bad := false
  for p in es do
    match p.2 with
    | .part st =>
      let w := wantOf st
      if w.2 then bad := true
      if let some u := w.1 then
        unless (lookOp lookN p.1).all (le ·.ty u) do
          modify (· + 1)
          fl := (p.1.var - base, u) :: fl
    | .same => if tl.ty != .any then unless (lookOp lookN p.1).all (le ·.ty tl.ty) do bad := true
    | .child st =>
      if tl.ty != .any then
        match (lookOp lookN p.1).map (·.ty) with
        | some ty => unless (G.step ty st).any (le · tl.ty) do bad := true
        | none => pure ()
  if let some (ys, ps, r) := c.siteSig look tl.ty e then
    let off := e.ops.length - ys.length
    for (p, i) in (ys.zip ps).zipIdx do
      unless (lookOp look p.1).all (le ·.ty p.2) do
        modify (· + 1)
        fl := (i + off, p.2) :: fl
    if tl.ty != .any then unless le r tl.ty do bad := true
  let e' := e.mapOpsIdx fun i a => match fl.lookup i with
    | some u => { a with cast := some u }
    | none => a
  if tl.ty != .any then
    unless srcOkWith G c.cfg look K x tl false e do bad := true
  if bad then
    modify (· + 1)
    return (true, e')
  return (false, e')

private def castCode (c : Cx) (le : LTy → LTy → Bool) (d : Decl) (look : Var → Option TL) (jps : List (JoinId × List (Var × TL))) (K : List (Var × Nat)) (code : Code) : StateM Nat Code :=
  Code.walkM (ρ := List (JoinId × List (Var × TL)) × List (Var × Nat)) (fun env _ fc =>
    let jps := env.1
    let K := env.2
    match fc with
    | .let x tl ct e k => do
      let (ct', e') ← castLet c le look K x tl ct e
      return .let x tl ct' e' (← k (jps, fact x K e))
    | .jp j ps jc b k => return .jp j ps jc (← b ((j, ps) :: jps, K)) (← k ((j, ps) :: jps, K))
    | .cases x alts dflt => return .cases x (← alts.mapM fun a => return (a.1, ← a.2 (jps, (x, a.1) :: K))) (← dflt.mapM fun a => a (jps, K))
    | .inc x n k => return .inc x n (← k (jps, K))
    | .dec x k => return .dec x (← k (jps, K))
    | .jmp j ys => do
      let ps := (jps.lookup j).getD []
      return .jmp j (← castArgs le look ys fun i => ps[i]?.map (·.2.ty))
    | .ret r => return .ret (← castArg le look r d.ret.ty)
    | .unreachable => return .unreachable) (jps, K) code

def castify (cfg : Cfg) (P : Program) (strict : Bool := false) : Program × Nat :=
  let G := Types.ofProgram P
  let P := (P.mapDecls fun d =>
    { d.mapTL (fun _ tl => laysFix G tl) with ret := laysFix G d.ret })
  let c := Cx.of P cfg true
  let r := P.decls.foldl (fun (acc : Array Decl × Nat) d =>
    let (b, n) := (castCode c (if strict then c.G.leStrict else c.G.le) d (fun y => c.vars[(d.name, y)]?) [] [] d.body).run 0
    (acc.1.push { d with body := b }, acc.2 + n)) (#[], 0)
  (P.withDecls r.1.toList, r.2)

def valTyAt (G : Types) (h : Array Interp.Cell) : Nat → LTy → Ty → Interp.Val → Bool
  | 0, _, _, _ => false
  | n + 1, ty, lay, v =>
    match ty with
    | .data .. =>
      let cs := G.ctors ty
      match v with
      | .box c => (cs[c]?).any (·.isEmpty)
      | .int c => (cs[c.toNat]?).any (·.isEmpty)
      | .ref _ | .struct _ | .sum .. =>
        match ctorOf h lay v with
        | some (c, os) =>
          match cs[c]? with
          | some fs => (List.range fs.length).all fun i =>
            match G.slotShape ty lay c i with
            | some (.obj k, t, l) => (os[k]?).any (valTyAt G h n t l)
            | some (.usize _, _) | some (.scalar .., _) => true
            | none => false
          | none => false
        | none => false
      | .f64 _ | .f32 _ | .iw _ => false
    | .array e =>
      match v with
      | .ref a =>
        match h[a]? with
        | some c => !c.freed && match c.obj with
          | .arr _ | .sarr .. => (elemsOf c.obj).all (valTyAt G h n e (elemLay lay))
          | .ctor .. | .nat _ | .bigint _ | .str _ | .clo .. | .mref _ => false
        | none => false
      | .struct fs => fs.all (valTyAt G h n e (elemLay lay))
      | .int _ | .f64 _ | .f32 _ | .iw _ | .box _ | .sum .. => false
    | .never => false
    | .scalar | .leaf | .var .. | .fn .. | .lam .. | .any => true

def valTy (G : Types) (h : Array Interp.Cell) (n : Nat) (tl : TL) (v : Interp.Val) : Bool :=
  valTyAt G h n tl.ty tl.lay v

def callLets (c : Code) : List (Var × TL × Bool × Lean.Name × List Operand) := c.collect fun
  | .let x t ct e _ =>
    (match e with
     | .call g ys | .prim g ys => [(x, t, ct, g, ys)]
     | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => [])
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => []

def castCheck (P : Program) : Interp.Casts :=
  let G := Types.ofProgram P
  let vars : HashMap Lean.Name (HashMap Var TL) := P.decls.foldl (fun m d => m.insert d.name d.tlMap) {}
  let ds : HashMap Lean.Name Decl := P.declMap
  let sites : HashMap Lean.Name (HashMap Var (List LTy)) := P.decls.foldl (fun m d =>
    let tys := vars.getD d.name {}
    m.insert d.name ((callLets d.body).foldl (fun s c =>
      match ds[c.2.2.2.1]? with
      | some dg => s.insert c.1 (G.targs false dg.tvars (dg.params.map (·.2.ty)) dg.ret.ty (c.2.2.2.2.map fun a => a.cast.or (tys[a.var]?.map (·.ty))) (if c.2.2.1 then .any else c.2.1.ty))
      | none => s) {})) {}
  { ok := fun f x t h v =>
      match (vars[f]?).bind (·[x]?) with
      | some tl => valTyAt G h (2 * h.size + 64) t tl.lay v
      | none => false
    site := fun f x => ((sites[f]?).bind (·[x]?)).getD [] }

end Hpl.Place
