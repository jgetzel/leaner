module

public import Hpl.Back.EmitC.Ctx
import Hpl.Pass.Report
import Hpl.Front.Fresh
import Hpl.Front.PrimSym
import Hpl.Spec.Simd
import Hpl.Pass.Soa
import Hpl.Back.EmitC.Names
import Hpl.Base.RuntimeNames
public import Hpl.Back.C
import Lean.Compiler.ExternAttr
import Hpl.Back.EmitC.ArrOp
import Hpl.Front.IR.Names
open Gear

public section

open Lean

namespace Hpl.EmitC
open Gen

private def cdescFlat (c : Var) : C.Expr :=
  .arrow (.paren (.cast (.ptr (.named "hpl_cdesc")) (pcall .closureGet [vE c, .lit (.dec 0)]))) "flat"

private def patCall? (p : String) (n : Nat) : Option String :=
  let s := String.ofList (p.toList.filter (!·.isWhitespace))
  match s.splitOn "(" with
  | [f, rest] =>
    let want := ",".intercalate ((List.range n).map (s!"#{· + 1}")) ++ ")"
    if CText.isIdent f && rest == want then some f else none
  | _ => none

private inductive Intrinsic where
  | native (sym : String)
  | copy
  | spine (owned : Bool) (mask : List (Nat × List Nat))

private def intrinsic? (passName : Name → Name) (g : Name) : Option Intrinsic := do
  if let some c := Prim.native? g then return .native c
  let f := passName g
  if let some (owned, r) := spineCopy? f then return .spine owned r
  guard (copyPrim f)
  return .copy

private def vectorOp? (ty : α → Option Ty) (f : Name) (xs : List α) (t : Ty) : Option Simd.Info := do
  let si ← Simd.info? f
  guard (si.kind.vecArgs.all (fun i => xs[i]?.any fun x => ty x matches some (.struct ..)) && (!si.kind.vecRes || t matches .struct ..))
  return si

def loweredPrims (p : Program) (d : Decl) : Std.HashSet Var :=
  let tys := d.slotMap (fun t => if t.lay matches .struct .. then some t.lay else none)
  d.body.fold (fun s c => match c with
    | .let x t _ (.prim g xs) _ =>
      if (intrinsic? p.passName g).isSome || (vectorOp? (fun x => tys[x.var]?) g xs t.lay).isSome then s.insert x else s
    | _ => catchall% s) {}

private def primExt (f0 : Name) (e : ExtFn) (xs : List Var) (write : Option Decl.Write := none) : M C.Rhs := do
  let cargs := ExtParam.actualArgs xs e.params
  let incArg (x : Var) : M C.Expr := do
    emit (.call none (.fx .inc) [vE x])
    return vE x
  match intrinsic? (← read).passName f0 with
  | some (.native c) => return crhs c (xs.map vE)
  | some (.spine owned r) =>
    let some x := cargs.getLast? | throw "leaner: internal: `copy` without an argument"
    return crhs "hpl_ensure_spine" ((← if owned then pure (vE x) else incArg x) :: spineMasksE r)
  | some .copy =>
    let some x := cargs.getLast? | throw "leaner: internal: `copy` without an argument"
    return ← ensureE x (← incArg x)
  | none => pure ()
  let as := cargs.map vE
  match e.kind with
  | .standard fn =>
    if e.int then if let some (_, h, _, _) := intExterns.find? (·.1 == fn) then return crhs h as
    let tw := Prim.twinsOf fn
    let write := write.filter fun w => cargs.head? == some w.target
    if let some (i, sfn) := Prim.sElems? fn then
      if let some a := cargs[i]? then
        if ((← read).facts a).selem then
          let u := tw.unchecked && write.isSome
          let call := crhs (if !u then sfn else Rt.uncheckedName fn tw.uncheckedS) as
          if (← read).certify then
            emit (cst "hpl_cert_selems" [vE a, ← certMsg "selems" a " has an element that is not a tagged scalar"])
            if u then emit (cst "hpl_cert_excl" [vE a, ← certMsg "uniq" a])
          return call
    if tw.nocap && write.any (·.spare) then
      if (← read).certify then
        let x := cargs.head!
        emits [cst "hpl_cert_excl" [vE x, ← certMsg "nocap" x], cst "hpl_cert_cap" [vE x, ← certMsg "nocap" x " has no spare capacity"]]
      return crhs (Rt.noCapacityCheckName fn) as
    if tw.unchecked && write.isSome then
      if (← read).certify then emit (cst "hpl_cert_excl" [vE cargs.head!, ← certMsg "uniq" cargs.head!])
      return crhs (Rt.uncheckedName fn) as
    let tail : C.Rhs := if callName fn == fn then .call (.ext (overrideSym fn) f0) as else crhs (callName fn) as
    if let some (.num .nat nop) := Prim.opBySym? fn then if (nop matches .mul | .add) && !e.int then
      if let [x, y] := cargs then
        let ds := (← read).index.defs
        let litOf (z : Var) : Option Nat := match ds[z]? with | some (.lit (.nat n)) => if n < 2^31 && n > 0 then some n else none | _ => none
        let fast (o : Var) (c : Nat) : M C.Rhs :=
          let op : C.BinOp := if nop == .mul then .mul else .add
          let bound : C.BinOp := if nop == .mul then .div else .sub
          condR (.bin .land (.rd .isScalar [vE o]) (.bin .le (.rd .unbox [vE o]) (.bin bound (.var "LEAN_MAX_SMALL_NAT") (.lit (.decU c)))))
            (pure (.pure (.rd .box [.bin op (.rd .unbox [vE o]) (.lit (.decU c))]))) (pure tail)
        match litOf y, litOf x with
        | some c, _ => if (litOf x).isNone then return ← fast x c
        | none, some c => return ← fast y c
        | _, _ => pure ()
    return tail
  | .inline pat =>
    match patCall? pat xs.length with
    | some g => return crhs g (xs.map vE)
    | none => return .pure (.pat pat (xs.map vE))
  | .lean sym => return crhs sym (xs.map vE)
  | .hpl sym ps _ => return crhs sym (← xs.zipIdx.mapM fun (x, i) => match ps[i]? with
    | some t => argFor false t x (vE x)
    | none => pure [vE x]).flatten
  | .const sym ground => return .pure (if ground then .paren (.cast .obj (.paren (.var sym))) else .var sym)
  | .static sym _ _ => return crhs s!"hpl_sg_{sym}" (xs.map vE)
  | .cffi .. => return crhs (ffiHelperName (← read).exts e) as

private def flatCallC (s : FlatSig) (c : Var) (ys : List Var) : M C.Rhs := do
  let (ps, r) := (s.params, s.ret)
  let ts ← ps.mapM ctC
  let fp : C.Expr := .paren (cdescFlat c)
  let cx ← read
  if let some i := flatIo cx.layout cx.adtTab cx.inout cx.split ps r then
    let ts' := ts.mapIdx fun j t => if j == i then C.Ty.ptr t else t
    let io ← bindE (← ctC r) (vE (ys.getD i c))
    let as' : List C.Expr := ys.mapIdx fun j y => if j == i then .addr (.var io) else vE y
    emit (.call none (.c (.paren (.cast (.fnPtr .void (.obj :: ts')) fp))) (vE c :: as'))
    return .pure (.var io)
  return .call (.c (.paren (.cast (.fnPtr (← ctC r) (.obj :: ts)) fp))) (vE c :: ys.map vE)

private def cloTest (t : CloTarget) (k : Nat) (c : Var) : M C.Rhs := do
  match t with
  | .flat f tb entry =>
    let ctx ← read
    let leanHeld := !entry || match (ctx.named tb).head? with
      | some td => (td.params.take k).all (·.2 == .obj)
      | none => false
    if let (true, some fd) := (leanHeld, (ctx.named f).find? (!·.assumes)) then
      let (ps, r) := fd.flatSig
      return .pure (.paren (.bin .eq (cdescFlat c) (.cast (.ptr .void) (.var (← flatSym f ps r)))))
    return .pure (.lit (.dec 0))
  | .sig s =>
    let cx ← read
    return .pure (.paren (.bin .eq (pcall .closureFun [vE c])
      (.index (.var (tableSym (fkey cx.layout cx.adtTab cx.inout cx.split s.params s.ret))) (.bin .band (pcall .closureNumFixed [vE c]) (.lit (.dec closureArityMask))))))
  | .decl g .. | .entry g .. =>
    let own (h : Name) : M (Option C.Expr) := do
      if ((← read).named h).any (·.pap != .lean) then
        let some entry ← papSym? h "" | return some (.lit (.dec 0))
        return some (.paren (.bin .land (.bin .eq (pcall .closureFun [vE c]) (.cast (.ptr .void) (.var entry)))
          (.bin .eq (pcall .closureNumFixed [vE c]) (decE k))))
      return none
    if let some x ← own g then return .pure x
    if let .entry _ b .. := t then
      if ((← read).named b).any (·.refined) then return .pure (.lit (.dec 0))
      if let some x ← own b then return .pure x
    let e := t.ext k
    primExt e.name e [c]

def primC (dst : Var) (f : Name) (xs : List Operand) : M C.Rhs := do
  let c ← read
  let some e := c.exts.find? (·.name == f) | throw s!"leaner: no C entry for `{f}`"
  primExt f e (xs.map (·.var)) (c.cur.writes.at? dst (.prim f xs))

def exclC (o : ExclOp) (xs : List Var) (write : Option Decl.Write) : M C.Rhs := do
  let ps := o.params
  unless xs.length == ps.length do throw s!"leaner: internal: {o.name} with {xs.length} arguments"
  let cargs := ExtParam.actualArgs xs ps
  let sel (a : Var) : M Bool := return ((← read).facts a).selem
  let certs (a : Var) (s : Bool) : M Unit := do
    if (← read).certify then
      if s then emit (cst "hpl_cert_selems" [vE a, ← certMsg "selems" a " has an element that is not a tagged scalar"])
      emit (cst "hpl_cert_excl" [vE a, ← certMsg "hoist" a])
  match o, cargs with
  | .test, [x] => return .pure (pcall .isExclusive [vE x])
  | .ensure true, [a] => return crhs (if ← sel a then "hpl_ensure_exclusive_array_s" else "hpl_ensure_exclusive_array") [vE a]
  | .ensure false, [x] => ensureE x (vE x)
  | .uswap, _ => primExt o.name o.ext xs write
  | .write w, a :: _ =>
    let s ← sel a
    certs a s
    return crhs (Rt.uncheckedName w.sym (s && (Prim.twinsOf w.sym).uncheckedS)) (cargs.map vE)
  | .take op checked, [a, i, x] =>
    unless checked do certs a (← sel a)
    let arr : C.Expr := if checked then .call (.var "hpl_ensure_exclusive_array") [vE a] else vE a
    return crhs (Rt.uncheckedName (ExclW.arr .arr op).sym true) [arr, vE i, vE x]
  | .spare sarr, [a, k] =>
    let (cap, size) : PureFn × PureFn := if sarr then (.sarrayCapacity, .sarraySize) else (.arrayCapacity, .arraySize)
    return .pure (.paren (.bin .ge (.bin .sub (pcall cap [vE a]) (pcall size [vE a])) (vE k)))
  | _, _ => catchall% throw s!"leaner: internal: {(HplOp.excl o).what} with {xs.length} arguments"

def lbC (o : LbOp) (xs : List Var) : M C.Rhs := do
  let r ← read
  match r.slot.isNone && xs.head?.any (fun x => (r.facts x).lbFrame), o with
  | true, .link => return crhs "hpl_lbf_link" (← xs.mapM val)
  | true, .fin => return crhs "hpl_lbf_fin" (← xs.mapM val)
  | false, _ | true, .new | true, .snoc | true, .done | true, .hole => primExt o.ext.name o.ext xs

def dropC (o : DropOp) (xs : List Var) : M C.Rhs := do
  let rc (x : Var) : C.Expr := .call (.var "lean_internal_get_rc") [vE x]
  let zero : C.Expr := .cast .u8 (.lit (.dec 0))
  let free (pool : Bool) (x : Var) (sz : C.Expr) : C.Stmt := if pool then cst "hpl_pool_put" [vE x, sz] else cst "lean_free_small_object" [vE x]
  match o, xs with
  | .excl, [x] => return crhs C.FnMacro.dropExcl.spell [vE x]
  | .get, [x, i] => return .pure (.rd .ctorGet [vE x, vE i])
  | .owned, [x] => return .pure (.paren (.bin .land (.not (.rd .isScalar [vE x])) (.bin .gt (rc x) (.lit (.dec 0)))))
  | .free pool, [x, sz] =>
    emit (free pool x (vE sz))
    return .pure zero
  | .moveout w, x :: ms =>
    let fast := ((List.range w.objs).filter (!w.slots.contains ·)).map (fun j => C.Stmt.call none (.fx .dec) [.rd .ctorGet [vE x, .lit (.dec j)]]) ++
      [free w.pool x (.lit (.dec w.bytes))]
    let slow := if w.spine then [] else ms.map (fun m => C.Stmt.call none (.fx .inc) [vE m]) ++ [.call none (.fx .dec) [vE x]]
    let test : C.Expr := if w.spine then .bin .gt (rc x) (.lit (.dec 0)) else C.FnMacro.dropExcl.call [vE x]
    return .ite test (fast, .pure zero) (slow, .pure zero)
  | _, _ => catchall% throw s!"leaner: internal: {(HplOp.drop o).what} with {xs.length} arguments"

def catC (o : CatOp) (xs : List Var) : M C.Rhs := do
  let a (i : Nat) : M C.Expr := match xs[i]? with
    | some x => pure (vE x)
    | none => throw s!"leaner: internal: {(HplOp.cat o).what} reads argument {i + 1} of {xs.length}"
  let segs ← o.leaves.mapM fun
    | .slice s lo hi r => return C.Expr.call (.var "hpl_seg_slice") [← a s, ← a lo, ← a hi, .lit (.dec (if r then 1 else 0))]
    | .get s i d => return .call (.var "hpl_seg_get") [← a s, ← a i, .cast (.arr .obj) (.braces [← a d])]
    | .elem x => return .cast (.named "hpl_seg") (.braces [.cast (.arr .obj) (.braces [← a x]), .lit (.dec 1), .lit (.dec 0)])
  let cat := crhs "hpl_arr_cat" [← if o.own then a 0 else pure (.var "NULL"), .lit (.dec o.leaves.length), .cast (.arr (.named "hpl_seg")) (.braces segs)]
  match o.rotl with
  | none => return cat
  | some k =>
    emit (.decl .obj "hpl_f" (.call (.var "hpl_arr_rotl") [← a 0, ← a k]))
    return .ite (.var "hpl_f") ([], .pure (.var "hpl_f")) ([], cat)

def Gen.expr (dst : Var) : Hpl.Expr → M C.Rhs
  | .lit l => Gen.lit l
  | .var x => return .pure (vE x)
  | .call f xs => return .call (.fn (← callee f)) (← argsTo f (xs.map (·.var)))
  | .prim f xs => primC dst f xs
  | .op (.late o) xs => primExt o.ext.name o.ext (xs.map (·.var))
  | .op (.fuse o) xs => primExt o.ext.name o.ext (xs.map (·.var))
  | .op (.lb .new) [] => do
    let r ← read
    unless r.slot.isNone && (r.facts dst).lbFrame do return ← lbC .new []
    let hd ← temp .obj
    let p := C.Expr.addr (.var hd)
    return .pure (.cast (cTyC lbTy) (.braces [.cast .obj p, .cast .size p]))
  | .op (.lb o) xs => lbC o (xs.map (·.var))
  | .op (.drop o) xs => dropC o (xs.map (·.var))
  | .op (.cat o) xs => catC o (xs.map (·.var))
  | e@(.op (.excl o) xs) => return ← exclC o (xs.map (·.var)) ((← read).cur.writes.at? dst e)
  | .op (.clo (.test t k)) [c] => cloTest t k c.var
  | .op (.clo (.call s)) (c :: ys) => flatCallC s c.var (ys.map (·.var))
  | .op (.clo o) xs => catchall% primExt o.ext.name o.ext (xs.map (·.var))
  | .proj s x => return .pure (getSlotE s (vE x))
  | .conv c x => do
    let keys := (← read).index.keys
    let kind := c.kind (keys.getD dst .anyTy)
    if kind == .reshape then throw s!"leaner: internal: a reshape of x_{x} from {c.src.show} to {c.dst.show} reached C (Hpl.Realize realizes every reshape)"
    return match c.mode, kind with
    | .copy, .reshape => .pure (vE x)
    | .reuse old, _ => crhs s!"hpl_box_reuse_{scalarSuffix c.held}" [vE old, vE x]
    | .copy, .natSmall => .pure <| .unreachableIf (.not (.rd .isScalar [vE x])) (.cast (cTyC c.held) (.rd .unbox [vE x]))
    | .copy, .natBox => .pure (.rd .box [vE x])
    | .copy, .retag => .pure (vE x)
    | .copy, .unbox => Conv.rhs c.slot .unbox c.held (vE x)
    | .copy, .box | .copy, .rebox => Conv.rhs c.slot .box c.held (vE x)
  | .ctor cidx .. => return .pure (.rd .box [decE cidx])
  | .pap .. => throw "leaner: internal: closure construction outside a let"
  | .reset .. | .reuse .. => throw "leaner: internal: reset/reuse outside a let"
  | .ap f xs =>
    let entry := Rt.ApplyEntry.forArity xs.length
    let args := xs.map (vE ·.var)
    let args := match entry with
      | .fixed _ => args
      | .n | .m => [decE xs.length, .cast (.arr .obj) (.braces args)]
    return crhs entry.leanSym (vE f :: args)
  | .arith op x y => do
    let (a, b) := (vE x, vE y)
    let isInt := (← read).ty x == some .int
    if isInt then
      let w (t : C.Ty) (e : C.Expr) : C.Expr := .cast t e
      let one : C.Expr := .lit (.dec 1)
      return .pure <| match op with
        | .add => .cast .obj (.paren (.bin .sub (.bin .add (w .size a) (w .size b)) one))
        | .sub => .cast .obj (.paren (.bin .add (.bin .sub (w .size a) (w .size b)) one))
        | .mul => .cast .obj (.paren (.bin .add (.paren (.bin .mul (.paren (.bin .shr (w .i64 a) one)) (.paren (.bin .sub (w .i64 b) one)))) one))
        | .lt => .bin .lt (w .i64 a) (w .i64 b) | .le => .bin .le (w .i64 a) (w .i64 b) | _ => .bin .eq a b
    else
      let ix := (← read).index
      let ds := ix.defs
      let keys := ix.keys
      let fresh (p : Var) : Bool := match ds[p]? with | some (.field ..) => true | _ => false
      let small (z : Var) : Option Operand := match ds[z]? with
        | some (.conv c p) => if c.kind (keys.getD z .anyTy) == .natSmall && c.held == .usize then some p else none
        | _ => none
      let words : Option (Var × Var) := match op, small x.var, small y.var with
        | .lt, some p, some q | .le, some p, some q | .eq, some p, some q => if fresh p && fresh q then some (p, q) else none
        | _, _, _ => none
      match words with
      | some (pw, qw) =>
        let c (o : C.BinOp) : C.Expr := .bin o (.cast .size (vE pw)) (.cast .size (vE qw))
        return .pure (match op with | .lt => c .lt | .le => c .le | _ => c .eq)
      | none =>
      let z := C.Expr.lit (.dec 0)
      return .pure <| match op with
        | .add => .bin .add a b | .mul => .bin .mul a b | .sub => .paren (.cond (.bin .ge a b) (.bin .sub a b) z)
        | .subx => .bin .sub a b
        | .lt => .bin .lt a b | .le => .bin .le a b | .eq => .bin .eq a b
        | .div => .paren (.cond (.bin .eq b z) z (.bin .div a b)) | .mod => .paren (.cond (.bin .eq b z) a (.bin .mod a b))
        | .shr => .paren (.cond (.bin .lt b (.tbin .mul (.sizeof "size_t") (.lit (.dec 8)))) (.bin .shr a b) z)
  | .wide op xs =>
    let bin (n : String) : M C.Rhs := match xs with
      | [p, q] => return .pure (pcall (.u128 n) [vE p, vE q])
      | _ => throw s!"leaner: internal: wide {n} of {xs.length} arguments"
    match op, xs with
    | .const n, [] => return .pure (if n < 2 ^ 64 then pcall (.u128 "w") [.raw s!"{n}ULL"] else pcall (.u128 "of") [.raw s!"{n >>> 64}ULL", .raw s!"{n % 2 ^ 64}ULL"])
    | .ofWord, [p] => return .pure (pcall (.u128 "w") [vE p])
    | .toWord t, [p] => return .pure (.paren (.cast (cTyC0 t) (pcall (.u128 "lo") [vE p])))
    | .add, _ => bin "add" | .mul, _ => bin "mul" | .sub, _ => bin "sub" | .div, _ => bin "div" | .mod, _ => bin "mod"
    | .shr, _ => bin "shr" | .shl, _ => bin "shl" | .lt, _ => bin "lt" | .le, _ => bin "le" | .eq, _ => bin "eq"
    | _, _ => throw s!"leaner: internal: wide {reprStr op} of {xs.length} arguments"
  | .natCmp op x y smallRight =>
    let (a, b) := (vE x, vE y)
    let cmp : C.BinOp := match op with | .lt => .lt | .le => .le | _ => .eq
    let ub (z : C.Expr) : C.Expr := .rd .unbox [z]
    let sc (z : C.Expr) : C.Expr := .rd .isScalar [z]
    return .pure <| if smallRight then .paren (.bin .land (sc a) (.bin cmp (ub a) (ub b)))
      else if op == .eq then .paren (.bin .land (sc b) (.bin .eq (ub a) (ub b)))
      else .paren (.bin .lor (.not (sc b)) (.bin cmp (ub a) (ub b)))
  | .field i x => do
    let c ← read
    return .pure (.member (vE x) (member ((c.ty x).getD .obj) i))
  | .op (.arr (.small _) .obj) xs => return .pure (pcall .smallElems (xs.map (vE ·.var)))
  | .op (.arr op e) xs => do
    let as := xs.map (vE ·.var)
    let c ← read
    let t := match ((op.arrayArg.bind (xs[·]?)).map (·.var)).bind c.ty with
      | some fa => if fa.fixed?.isSome then fa else .arr e
      | none => .arr e
    let some env := ArrOp.Env.of? c.layout t | throw s!"leaner: internal: an array operation on {t.show}"
    let target := if env.place matches .fixed _ then none else Report.uncheckedTarget? c.cur dst op e xs
    let u := target.isSome
    let m : List C.Expr := match op, xs with
      | .set!, [a, i, x] | .set, [a, i, x] | .uset, [a, i, x] =>
        if !env.masked then [] else
        let ix := c.index
        let keep := (Soa.unchanged ix.defs e a i x (jas := ix.jpArgs.get)).foldl (fun b k => b + 2 ^ k) 0
        [.compl (.cast .u64 (if keep == 0 then .lit (.dec 0) else .raw s!"0x{CText.hex keep}"))]
      | _, _ => []
    let uidx : Option (Var × C.Expr × C.Expr) := if op != .swap || !env.has (.uswap false) then none else match xs with
      | [a, i, j] =>
        let ix := c.index
        let word (x : Var) : Option C.Expr := match ix.defs[x]? with
          | some (.conv cv w) => if cv.kind (ix.keys.getD x .anyTy) == .natBox then some (vE w) else none
          | _ => none
        match word i, word j with
        | none, none => none
        | wi, wj => some (a, wi.getD (.rd .unbox [vE i]), wj.getD (.rd .unbox [vE j]))
      | _ => none
    let constDef : Option String := match op, xs with
      | .get!, [d, _, _] =>
        if !env.has .getBangP || c.ty d != some e then none
        else match c.index.defs[d.var]? with
          | some (.prim f []) => match (c.exts.find? (·.name == f)).map (·.kind) with
            | some (ExtKind.const sym false) => some sym
            | _ => none
          | _ => none
      | _, _ => none
    let call : Except String C.Rhs := match uidx, constDef, xs with
      | some (a, ui, uj), _, _ => ArrOp.emit env (.uswap u) [vE a, ui, uj]
      | none, some sym, [_, a, i] => ArrOp.emit env .getBangP [.addr (.var sym), vE a, vE i]
      | none, _, _ => ArrOp.emit env (.aop op u) (as ++ m)
    let call ← match call with
      | .ok r => pure r
      | .error err => throw err
    if c.certify then
      if let some y := target then emit (cst "hpl_cert_excl" [vE y, ← certMsg "uniq" y])
    return call
  | .vfield c i x => return .pure <| .member (.member (.member (vE x) "u") s!"c{c}") s!"f{i}"
  | .mk _ | .vmk .. => throw "leaner: internal: struct or sum value outside a binding"

private def binOpOf (s : String) : M C.BinOp := do
  let some o := [C.BinOp.add, .sub, .mul, .div, .mod, .shl, .shr, .lt, .le, .gt, .ge, .eq, .ne, .band, .bor, .bxor, .land, .lor].find? (·.spell == s)
    | throw s!"leaner: internal: no C operator `{s}`"
  return o

def simd? (f : Name) (xs : List Var) (t : Ty) : M (Option C.Rhs) := do
  let c ← read
  let some si := vectorOp? c.ty f xs t | return none
  let vt := si.vt
  let sv := fun i => pcall .s2v [.var vt, vE xs[i]!]
  let R ← ctC t
  let back := fun (e : C.Expr) => some (C.Rhs.pure (pcall .v2s [.var R.spell, .var vt, e]))
  let vec (es : List C.Expr) : C.Expr := .paren (.cast (.named vt) (.braces es))
  let n := si.lanes
  let need := if si.float then n else 4 * n
  let window : M (String × String × C.Expr × C.Expr) := do
    let a ← bindE .obj (vE xs[0]!)
    let sa : C.Expr := .paren (.cast (.ptr (.named "lean_sarray_object")) (.var a))
    let len ← bindE .size (.arrow sa "m_size")
    let i ← bindE .size (vE xs[1]!)
    let data : C.Expr := if si.float then .cast (.ptr .f64) (.arrow sa "m_data") else .arrow sa "m_data"
    return (a, i, .paren (.bin .add data (.var i)), .bin .land (.bin .le (.var i) (.var len)) (.bin .ge (.bin .sub (.var len) (.var i)) (decE need)))
  match si.kind with
  | .bin op => return back (.bin (← binOpOf op) (sv 0) (sv 1))
  | .shift op => return back (.bin (← binOpOf op) (sv 0) (vec (List.replicate n (.bin .band (vE xs[1]!) (.lit (.dec 31))))))
  | .splat => return back (vec (List.replicate n (vE xs[0]!)))
  | .hsum =>
    let w ← bindE (.named vt) (sv 0)
    let step := fun (l : List C.Expr) => (List.range (l.length / 2)).map fun i => C.Expr.paren (.bin .add l[2*i]! l[2*i+1]!)
    let tree := ((List.range (Nat.log2 n)).foldl (fun l _ => step l) ((List.range n).map fun i => C.Expr.index (.var w) (decE i))).headD (.lit (.dec 0))
    return some (.pure tree)
  | .load =>
    let (_, _, p, ok) ← window
    let r ← temp R
    emit (.ite ok (cst "memcpy" [.addr (.var r), p, .sizeof R.spell]) (cst "memset" [.addr (.var r), .lit (.dec 0), .sizeof R.spell]))
    return some (.pure (.var r))
  | .store =>
    let some vt2 := c.ty xs[2]! | throw s!"leaner: internal: no layout for {v xs[2]!}"
    let (a, _, p, ok) ← window
    let w := "_ev"
    emit (.when ok (.block [.when (.not (pcall .isExclusive [.var a])) (.call (some a) (cfn "lean_copy_sarray_nonlinear") [.var a, pcall .sarrayCapacity [.var a]]),
      .decl (cTyC vt2) w (vE xs[2]!), cst "memcpy" [p, .addr (.var w), .sizeof (cTyC vt2).spell]]))
    return some (.pure (.var a))

end Hpl.EmitC
