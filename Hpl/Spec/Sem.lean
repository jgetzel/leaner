module

public import Lean.Compiler.LCNF.Basic
public import Hpl.Sem.Interp

public section

namespace Hpl.Sem
open Lean Compiler.LCNF
open Hpl.Interp (M Val Obj Cell St OV Run Prim RawPrim Err bug refuse tick tagOf getObj alloc boxScalar unboxScalar readScalar
  writeScalar mkNat persist materialize observe freeFrom)

abbrev LDecl := Lean.Compiler.LCNF.Decl .pure
abbrev LCode := Lean.Compiler.LCNF.Code .pure
abbrev LParam := Lean.Compiler.LCNF.Param .pure

inductive Field where
  | object (i : Nat)
  | usize (byte : Nat)
  | scalar (byte : Nat) (t : Ty)
  | none
  deriving Inhabited, Repr

structure Ctor where
  induct : Name
  cidx : Nat
  numParams : Nat
  size : Nat
  usize : Nat
  ssize : Nat
  fields : Array Field
  deriving Inhabited, Repr

inductive Kind where
  | scalar (t : Ty)
  | trivial (fieldIdx : Nat)
  | object
  deriving Inhabited, Repr

structure Sig where
  params : List (Option Ty)
  ret : Ty
  deriving Inhabited, Repr

structure Facts where
  body : Name → Option LDecl
  sig : Name → Option Sig
  ctor : Name → Option Ctor
  ctors : Name → List Name
  kind : Name → Kind
  rep : Lean.Expr → Ty
  consts : List Name

structure Cx where
  facts : Facts
  prims : Std.HashMap Name Prim := {}
  raw : Std.HashMap Name RawPrim := {}
  heap0 : Array Cell := #[]
  consts0 : Std.HashMap Name Val := {}
  lazyConsts : Bool := false
  plant : Bool := false

structure Env where
  vars : Std.HashMap FVarId (Val × Ty) := {}
  jps : Std.HashMap FVarId (Array LParam × LCode) := {}

def Env.bind (env : Env) (x : FVarId) (v : Val) (t : Ty) : Env := { env with vars := env.vars.insert x (v, t) }

def look (env : Env) (x : FVarId) : M (Val × Ty) := do
  let some p := env.vars[x]? | bug s!"unbound variable {x.name}"
  return p

def arg (env : Env) : Arg .pure → M (Val × Ty)
  | .fvar x => look env x
  | _ => return (.box 0, .obj)

def coerce (v : Val) (hv want : Ty) : M Val :=
  if hv.isScalar && !want.isScalar then boxScalar hv v
  else if !hv.isScalar && want.isScalar then unboxScalar want v
  else return v

def lit (plant : Bool) : LitValue → M (Val × Ty)
  | .nat n => return (← mkNat (if plant then n + 1 else n), .obj)
  | .str s => return (← alloc (.str s), .obj)
  | .uint8 v => return (.int v.toUInt64, .u8)
  | .uint16 v => return (.int v.toUInt64, .u16)
  | .uint32 v => return (.int v.toUInt64, .u32)
  | .uint64 v => return (.int v, .u64)
  | .usize v => return (.int v, .usize)

def field (v : Val) (f : Field) : M (Val × Ty) := do
  match f with
  | .none => return (.box 0, .obj)
  | .object i =>
    let .ctor _ objs _ ← getObj v | bug "projection of a value that is not a constructor cell"
    let some x := objs[i]? | bug s!"object field {i} of a cell with {objs.size}"
    return (x, .obj)
  | .usize b =>
    let .ctor _ _ data ← getObj v | bug "projection of a value that is not a constructor cell"
    return (← readScalar data b .usize, .usize)
  | .scalar b t =>
    let .ctor _ _ data ← getObj v | bug "projection of a value that is not a constructor cell"
    return (← readScalar data b t, t)

def mkCtor (c : Ctor) (fs : List (Val × Ty)) : M Val := do
  if c.size == 0 && c.usize == 0 && c.ssize == 0 then return .box c.cidx
  let mut objs := Array.replicate c.size (Val.box 0)
  let mut data := ByteArray.mk (Array.replicate (c.usize * 8 + c.ssize) 0)
  for (f, (v, t)) in c.fields.toList.zip fs do
    match f with
    | .object i => objs := objs.set! i (← coerce v t .obj)
    | .usize b => data ← writeScalar data b .usize (← coerce v t .usize)
    | .scalar b ft => data ← writeScalar data b ft (← coerce v t ft)
    | .none => pure ()
  alloc (.ctor c.cidx objs data)

def construct (facts : Facts) (n : Name) (c : Ctor) (args : List (Val × Ty)) : M (Val × Ty) := do
  match facts.kind c.induct with
  | .trivial i => match args[c.numParams + i]? with
    | some a => return a
    | none => bug s!"{n}: the field of a trivial structure is missing"
  | .scalar t => return (.int c.cidx.toUInt64, t)
  | .object =>
    let fs := args.drop c.numParams
    unless fs.length == c.fields.size do bug s!"{n} applied to {fs.length} fields of {c.fields.size}"
    return (← mkCtor c fs, .obj)

def cArgs (s : Sig) (xs : List Val) : List Val :=
  (s.params.zip xs).filterMap fun (p, x) => p.map fun _ => x

def fill : List (Option Ty) → List Val → List Val
  | [], _ => []
  | none :: ps, xs => .box 0 :: fill ps xs
  | some _ :: ps, x :: xs => x :: fill ps xs
  | some _ :: ps, [] => .box 0 :: fill ps []

mutual

def exec (fuel : Nat) (cx : Cx) (ret : Ty) (env : Env) (c : LCode) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  tick
  match c with
  | .let d k =>
    let t := cx.facts.rep d.type
    let (v, h) ← value fuel cx env d.value
    exec fuel cx ret (env.bind d.fvarId (← coerce v h t) t) k
  | .fun .. => refuse "a local function (Lean λ-lifts every one before the mono phase ends)"
  | .jp d k => exec fuel cx ret { env with jps := env.jps.insert d.fvarId (d.params, d.value) } k
  | .jmp j as =>
    let some (ps, body) := env.jps[j]? | bug s!"jump to an unknown join point {j.name}"
    unless ps.size == as.size do bug s!"jump to {j.name} with {as.size} arguments for {ps.size}"
    let mut env' := env
    for (p, a) in ps.toList.zip as.toList do
      let (v, h) ← arg env a
      let t := cx.facts.rep p.type
      env' := env'.bind p.fvarId (← coerce v h t) t
    exec fuel cx ret env' body
  | .cases (.mk typeName _ discr alts) =>
    let (v, h) ← look env discr
    match cx.facts.kind typeName with
    | .trivial i =>
      let [.alt _ ps k] := alts.toList | bug s!"cases on the trivial structure {typeName} with several alternatives"
      let env' := ps.toList.zipIdx.foldl (fun e (p, j) => if j == i then e.bind p.fvarId v h else e.bind p.fvarId (.box 0) .obj) env
      exec fuel cx ret env' k
    | _ =>
      let tag ← tagOf v
      let pick := alts.toList.find? fun
        | .alt ctor _ _ => (cx.facts.ctor ctor).any (·.cidx == tag)
        | .default _ => false
      match pick, alts.toList.find? (· matches .default _) with
      | some (.alt ctor ps k), _ =>
        let some c := cx.facts.ctor ctor | bug s!"{ctor}: no layout"
        unless c.fields.size == ps.size do bug s!"{ctor}: {ps.size} fields bound of {c.fields.size}"
        let mut env' := env
        for (p, f) in ps.toList.zip c.fields.toList do
          let (x, hx) ← field v f
          let t := cx.facts.rep p.type
          env' := env'.bind p.fvarId (← coerce x hx t) t
        exec fuel cx ret env' k
      | _, some (.default k) => exec fuel cx ret env k
      | _, _ => bug s!"cases on {typeName}: no alternative for tag {tag}"
  | .return x =>
    let (v, h) ← look env x
    coerce v h ret
  | .unreach _ => bug "reached unreach"

def value (fuel : Nat) (cx : Cx) (env : Env) (e : LetValue .pure) : M (Val × Ty) := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match e with
  | .lit l => lit cx.plant l
  | .erased => return (.box 0, .obj)
  | .proj typeName i x =>
    let (v, h) ← look env x
    match cx.facts.kind typeName with
    | .trivial j => return if i == j then (v, h) else (.box 0, .obj)
    | _ =>
      let [c] := cx.facts.ctors typeName | bug s!"projection out of {typeName}, which is not a structure"
      let some l := cx.facts.ctor c | bug s!"{c}: no layout"
      let some f := l.fields[i]? | bug s!"projection {i} out of {typeName}"
      field v f
  | .const f _ args =>
    let as ← args.toList.mapM (arg env)
    match cx.facts.sig f with
    | some s => call fuel cx f s as
    | none => match cx.facts.ctor f with
      | some c => construct cx.facts f c as
      | none => refuse s!"`{f}`: neither a function nor a constructor Lean compiled"
  | .fvar x args =>
    let (fv, _) ← look env x
    let as ← args.toList.mapM fun a => do let (v, h) ← arg env a; coerce v h .obj
    return (← apply fuel cx fv as, .obj)

def call (fuel : Nat) (cx : Cx) (f : Name) (s : Sig) (as : List (Val × Ty)) : M (Val × Ty) := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let n := s.params.length
  if as.length < n then
    return (← alloc (.clo f n (← as.toArray.mapM fun (v, h) => coerce v h .obj)), .obj)
  let mut xs := #[]
  for (p, (v, h)) in s.params.zip (as.take n) do
    xs := xs.push (← coerce v h (p.getD .obj))
  let r ← callFn fuel cx f xs.toList
  if as.length == n then return (r, s.ret)
  let rest ← (as.drop n).mapM fun (v, h) => coerce v h .obj
  return (← apply fuel cx (← coerce r s.ret .obj) rest, .obj)

def callFn (fuel : Nat) (cx : Cx) (f : Name) (xs : List Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let some s := cx.facts.sig f | refuse s!"`{f}`: no signature"
  if s.params.isEmpty then
    if let some v := (← get).consts[f]? then return v
    unless cx.lazyConsts do refuse s!"no value for the constant `{f}`"
  let v ← match cx.facts.body f with
    | some { params, value := .code c, .. } =>
      unless params.size == xs.length do bug s!"call of {f} with {xs.length} arguments for {params.size}"
      let env := (params.toList.zip xs).foldl (fun (e : Env) (p, x) => e.bind p.fvarId x (cx.facts.rep p.type)) {}
      exec fuel cx s.ret env c
    | _ =>
      let ys := cArgs s xs
      match cx.prims[f]? with
      | some p => p (fun g as => apply fuel cx g as) ys
      | none => match cx.raw[f]? with
        | some p => p false (fun g as => callFn fuel cx g as) ys
        | none => refuse s!"no meaning for `{f}`: no body and no primitive"
  if s.params.isEmpty then
    persist fuel v
    modify fun st => { st with consts := st.consts.insert f v }
  return v

def apply (fuel : Nat) (cx : Cx) (f : Val) (args : List Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let .clo fn arity fixed ← getObj f | bug "application of a value that is not a closure"
  let all := fixed.toList ++ args
  if all.length < arity then return ← alloc (.clo fn arity all.toArray)
  let r ← callBoxed fuel cx fn (all.take arity)
  if all.length == arity then return r
  apply fuel cx r (all.drop arity)

def callBoxed (fuel : Nat) (cx : Cx) (fn : Name) (args : List Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let some s := cx.facts.sig fn
    | match cx.prims[fn]? with
      | some p => p (fun g as => apply fuel cx g as) args
      | none => refuse s!"closure of `{fn}`: no signature"
  unless s.params.length == args.length do bug s!"closure of {fn}: {args.length} arguments for {s.params.length}"
  let mut xs := #[]
  for (p, a) in s.params.zip args do
    xs := xs.push (← coerce a .obj (p.getD .obj))
  coerce (← callFn fuel cx fn xs.toList) s.ret .obj

end

def runM (cx : Cx) (f : Name) (args : List OV) (fuel : Nat) : M OV := do
  let some s := cx.facts.sig f | refuse s!"`{f}`: no signature"
  let vs ← args.mapM (materialize fuel)
  let r ← callFn fuel cx f (fill s.params vs)
  observe fuel r

def run (cx : Cx) (f : Name) (args : List OV) (steps : Nat := 1000000) (fuel : Nat := 100000000) : Run :=
  match (runM cx f args fuel).run { steps, heap := cx.heap0, consts := cx.consts0 } with
  | .ok (o, st) => { result := .ok o, panics := st.panics, out := st.out, steps := steps - st.steps }
  | .error e => { result := .error e }

def initialise (cx : Cx) (steps : Nat := 1000000) (fuel : Nat := 100000000) : Cx := Id.run do
  let mut st : St := { heap := cx.heap0, consts := cx.consts0 }
  for n in cx.facts.consts do
    if st.consts.contains n then continue
    if let .ok (_, st') := (callFn fuel { cx with lazyConsts := true } n []).run { st with steps } then
      st := { st' with heap := freeFrom st.heap.size st'.heap, panics := #[], out := "" }
  return { cx with heap0 := st.heap, consts0 := st.consts }

def obs (r : Run) : Except Err OV × Nat × String × Nat := (r.result, r.panics.size, r.out, 0)

end Hpl.Sem
