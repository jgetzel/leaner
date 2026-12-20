module

public import Hpl.Back.EmitC.Ctx
public import Hpl.Back.EmitC.Names
public import Hpl.Back.C
public import Hpl.Front.Import.RtEntry
import Hpl.Front.CodeKit
import Hpl.Pass.Report
import Hpl.Pass.FieldTransfer
import Hpl.Pass.DeclFacts
import Hpl.Pass.VersionBase
import Hpl.Back.EmitC.Expr
import Hpl.Back.EmitC.CType
import Hpl.Back.EmitC.Facts
import Hpl.Front.PrimSym
import Hpl.Back.EmitC.ArrOp
import Hpl.Front.TotalNs
import Hpl.Pass.SlotPlan

public section

open Lean

namespace Hpl.EmitC
open Gen

private def cSig (ctx : Ctx) (keep : Bool) (params : List (Var × Ty)) (ret : Ty) : List C.Ty × C.Ty :=
  let ps := params.flatMap fun (_, t) => match ctx.leaves keep t with
    | some ls => ls.map (cTyC ·.1)
    | none => [cTyC t]
  (ps, cTyC ret)

private def exitEv : M Unit := do
  if let some i := (← read).fnIdx then emit (ProfileOp.fn.stmt [decE i, .lit (.dec 1)])

def slotLeaf (off : Nat) (t : Ty) : C.Expr := .paren (.deref (.cast (.ptr (cTyC0 t)) (.paren (.bin .add (.cast (.ptr .char) (.var "_io")) (decE off)))))

private def slotStore (t : Ty) (e : C.Expr) : M (List C.Stmt) := do
  let c ← read
  let some ls := Slot.placedLeaves c.layout c.adtTab t | throw s!"leaner: internal: the slot of {t.show} has no layout"
  return ls.map fun (off, lt, path) => .set (slotLeaf off lt) ((path.splitOn ".").foldl .member e)

private def slotCall (pl : Decl.SlotPlan) (x : Var) (f : Name) (xs : List Var) : M (Option (List C.Stmt)) := do
  let some (i, tg, s) := pl.pass f xs | return none
  let io : C.Expr := .cast (.ptr (← ctC tg)) (.var "_io")
  let c ← read
  let dg := (c.named f).head?
  let gio := dg.bind (·.io)
  unless gio.isSome && gio == dg.bind (·.params[i]?.map (·.1)) do
    throw s!"leaner: internal: the slot plan of `{c.cur.name}` passes its slot to `{f}`, whose in-out parameter is not its parameter {i} (Hpl/Pass/SlotPlan.lean)"
  let keep := dg.any (·.keepsAbi)
  let ts := (dg.map (·.params.map (·.2))).getD []
  let as := (← xs.zipIdx.mapM fun (a, j) => if j == i then pure [io] else do
    let e ← val a
    match ts[j]? with
    | some t => argFor keep t a e
    | none => pure [e]).flatten
  return some ((← slotStore tg (vE s)) ++ [cst s!"{← callSym f}___io" as, .assign (v x) (.deref io)])

def Gen.uniformUpdates (ps : List (Var × Place.TL)) (edges : List (List Var)) : Bool :=
  let updates (xs : List Var) := (ps.zip xs).map fun ((p, _), x) => p != x
  match edges with
  | [] => false
  | xs :: rest => rest.all (fun ys => updates ys == updates xs)

private def gotoJp (label : String) : M Unit := do
  if (← read).jpLoop == some label then emit .cont else emit (.goto label)

private def joinLabel (j : JoinId) (repeated : Bool) : M String := do
  if !repeated then return s!"jp_{j}"
  modifyGet fun st => (s!"jp_{j}_{st.nextJp}", { st with nextJp := st.nextJp + 1 })

private def tailCall (f : Name) (xs : List Var) : M Unit := do
  let ctx ← read
  if f == ctx.cur.name then
    let ch := (xs.zip ctx.cur.params).filter fun (a, (p, _)) => a != p
    let stores ← ch.mapM fun (_, (p, t)) => if ctx.slot.any (·.x == p) then slotStore t.lay (.var s!"_t{p}") else pure [.assign (v p) (.var s!"_t{p}")]
    emit (.block (ch.map (fun (a, (p, t)) => .decl (cTyC t.lay) s!"_t{p}" (vE a)) ++ stores.flatten))
    if ctx.unroll && ctx.jpLoop.isNone then emit .cont else emit (.goto "_start")
  else
    let mt := (ctx.named f).head?.any fun d =>
      cSig ctx d.keepsAbi d.params d.ret == cSig ctx (ctx.keepsAbi ctx.cur) (Place.lays ctx.cur.params) ctx.cur.ret.lay
    exitEv
    inBlock (emit (.retCall mt (.fn (← callee f)) (← argsTo f xs)))

private def hook (pr : Ctx) (g : Nat) (c : Code) (kind : Report.Finding.Kind) : List C.Stmt × List C.Stmt :=
  let G := decE g
  let n (k : Nat) : C.Expr := .lit (.dec k)
  let P (a b : C.Expr) : C.Stmt := ProfileOp.hit.stmt [G, a, b]
  let PA (a : C.Expr) : C.Stmt := ProfileOp.alloc.stmt [G, a]
  let sc (p : C.Expr) : C.Expr := .rd .isScalar [p]
  let excl (p : C.Expr) : C.Expr := pcall .isExclusive [p]
  let bytes (p : C.Expr) : C.Expr := pcall .byteSize [p]
  let rounded (head : String) (terms : List C.Expr) : C.Expr :=
    .bin .band (.paren (plus (.sizeof head :: terms ++ [n 7]))) (.compl (.cast .size (n 7)))
  let ctorBytes (size usize ssize : Nat) : C.Expr := rounded "lean_ctor_object" (.tbin .mul (.sizeof "void*") (decE size) :: addTerms (scalarSizeE usize ssize))
  let refs (x : Var) (f : C.Expr → C.Stmt) : List C.Stmt := (pr.ty x).map (refStmts pr.adts (vE x) f) |>.getD [f (vE x)]
  let arrLen (el : Ty) (y : Var) : C.Expr := ArrOp.count el.elemPlace (vE y)
  let exclGrow (a : Var) (grow : Option (C.Expr × C.Expr)) : List C.Stmt :=
    let inner := match grow with
      | some (full, cap) => C.Stmt.ite full (P (n 2) cap) (P (n 0) (n 0))
      | none => P (n 0) (n 0)
    [.ite (excl (vE a)) (.block [inner]) (P (n 1) (bytes (vE a)))]
  let inBounds (is : List C.Expr) (sz : C.Expr) : C.Expr :=
    match is.flatMap fun i => [sc i, .bin .lt (.rd .unbox [i]) sz] with
    | [] => n 1
    | e :: es => es.foldl (.bin .land) e
  let extHook (ce : String) (args : List Operand) (x : Var) (t : Place.TL) (xs : List Operand) : List C.Stmt × List C.Stmt :=
    match kind with
    | .uniq =>
      match args with
      | [] => ([], [])
      | a :: _ =>
        let grow : Option (C.Expr × C.Expr) := if Prim.opBySym? ce == some (.arr .arr .push)
          then some (.bin .eq (pcall .arraySize [vE a]) (pcall .arrayCapacity [vE a]), .tbin .mul (pcall .arrayCapacity [vE a]) (.sizeof "void*")) else none
        (exclGrow a grow, [])
    | .bounds =>
      let size (k : Cont) : PureFn := if k == .arr then .arraySize else .sarraySize
      let spec : Option (Nat × List Nat × PureFn) := (Prim.rowBySym? ce).bind fun r => match r.op with
        | .arr k .get! | .arr k .set! | .arr k .swapIfInBounds => do
          pure (← r.cArg? .arr, (← r.cArg? .idx) :: (r.cArg? .idx2).toList, size k)
        | _ => none
      match spec with
      | some (ci, is, sz) =>
        match args[ci]?, is.mapM (args[·]?) with
        | some a, some ixs => ([.ite (inBounds (ixs.map (vE ·.var)) (pcall sz [vE a.var])) (P (n 0) (n 0)) (P (n 1) (n 0))], [])
        | _, _ => ([], [])
      | none => ([], [])
    | .bignum =>
      let big := fun (ty : Option Ty) (e : C.Expr) => if ty == some .int then some (.not (.paren (.bin .band (.cast .size e) (n 1)))) else if ty == some .obj then some (.not (sc e)) else none
      let objs := xs.filterMap fun (a : Operand) => big (pr.ty a) (vE a)
      let pre := match objs with | [] => n 0 | o :: os => os.foldl (.bin .lor) o
      let ps := C.Expr.var s!"_ps{g}"
      ([.decl .int s!"_ps{g}" pre],
       [P (n 0) (n 0), .when (match big (some t.lay) (vE x) with | some r => .bin .lor ps r | none => ps) (P (n 1) (n 0))])
    | .alloc | .reset | .box | .unbox | .conv | .inc | .dec | .free | .call | .leanCall => ([], [])
  match kind, c with
  | .inc, .inc x _ _ => (refs x fun p => .when (.not (sc p)) (P (n 0) (n 0)), [])
  | .inc, .let x _ _ (.conv cv y) _ => match cv.mode, cv.layKind with
    | .copy, .box => (refs y.var fun p => .when (.not (sc p)) (P (n 0) (n 0)), [])
    | _, .unbox => ([], refs x fun p => .when (.not (sc p)) (P (n 0) (n 0)))
    | .reuse _, .box | _, .rebox | _, .natBox | _, .natSmall | _, .retag | _, .reshape => ([], [])
  | .dec, .dec x _ => (refs x fun p => .when (.not (sc p)) (.block [P (n 0) (n 0), .when (excl p) (P (n 1) (bytes p))]), [])
  | .free, .dec x _ => ([.when (.not (sc (vE x))) (P (n 0) (bytes (vE x)))], [])
  | .free, .let _ _ _ (.op (.drop (.free _)) (x :: _)) _ => ([P (n 0) (bytes (vE x))], [])
  | .uniq, .let x _ _ (.op (.cat _) (a :: _)) _ =>
    let po := C.Expr.var s!"hpl_po{g}"
    ([.decl .obj s!"hpl_po{g}" (vE a), .when (.not (excl po)) (.block [ProfileOp.setIn.stmt []])],
     [.ite (.bin .eq (vE x) po) (P (n 0) (n 0)) (ProfileOp.copy.stmt [G, bytes (vE x)])])
  | .alloc, .let x _ _ (.op (.cat _) _) _ => ([], [PA (bytes (vE x))])
  | .alloc, .let _ _ _ (.ctor _ size usize ssize _) _ => ([PA (ctorBytes size usize ssize)], [])
  | .alloc, .let _ _ _ (.pap _ _ _ xs) _ => ([PA (rounded "lean_closure_object" [.tbin .mul (.sizeof "void*") (decE xs.length)])], [])
  | .box, .let _ _ _ (.conv cv y) _ => match cv.mode, cv.layKind with
    | .reuse old, _ => ([.ite (excl (vE old)) (P (n 1) (n 0)) (PA (n 16))], [])
    | .copy, .box => match cv.held with
      | .struct _ r => let h := r.leanHdr; ([PA (ctorBytes h.objs h.usize h.ssize)], [])
      | .arr el => ([PA (.bin .add (.sizeof "lean_array_object") (.tbin .mul (.sizeof "void*") (.paren (arrLen el y))))], [])
      | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f64) | t@(.f32) | t@(.obj) | t@(.int) | t@(.adt _) | t@(.sum _) | t@(.u128) => (if Report.boxAllocs t then [PA (n 16)] else [], [])
    | .copy, .unbox | .copy, .rebox | .copy, .natBox | .copy, .natSmall | .copy, .retag | .copy, .reshape => ([], [])
  | .conv, .let .. =>
    let mark := s!"hpl_mark{g}"
    ([.decl (.named "hpl_prof_mark") mark (.call (.var ProfileOp.start.spell) [])], [ProfileOp.stop.stmt [G, .var mark]])
  | .alloc, .let _ _ _ (.reuse w _ size usize ssize _ _) _ => ([.ite (sc (vE w)) (PA (ctorBytes size usize ssize)) (P (n 1) (n 0))], [])
  | .reset, .let _ _ _ (.reset _ x _) _ => ([.ite (excl (vE x)) (P (n 0) (n 0)) (P (n 1) (n 0))], [])
  | .call, _ | .leanCall, _ =>
    ([.decl .uint s!"hpl_sv{g}" (.var "hpl_last"), ProfileOp.call.stmt [G]], [.assign "hpl_last" (.var s!"hpl_sv{g}")])
  | .alloc, .let x _ _ (.op (.arr ..) _) _ => ([], [PA (bytes (vE x))])
  | .uniq, .let _ _ _ (.op (.arr _ _) (a :: _)) _ =>
    let grow : Option (C.Expr × C.Expr) := match c with
      | .let _ _ _ (.op (.arr .push el) _) _ => ArrOp.grows el.elemPlace (vE a)
      | _ => none
    (exclGrow a grow, [])
  | .bounds, .let _ _ _ (.op (.arr op el) xs) _ =>
    let xs := xs.map (·.var)
    let (a, is) := if op.owned == .get! then (xs[1]?, xs.drop 2 |>.take 1) else (xs[0]?, xs.drop 1 |>.take 1)
    match a with
    | some a => ([.ite (inBounds (is.map vE) (arrLen el a)) (P (n 0) (n 0)) (P (n 1) (n 0))], [])
    | none => ([], [])
  | _, .let x t _ (.prim f xs) _ =>
    match pr.exts.find? (·.name == f) with
    | none => ([], [])
    | some e =>
      let args := match e.kind with
        | .standard _ => ExtParam.actualArgs xs e.params
        | .cffi _ _ _ (.inplace i) _ => (ExtParam.actualArgs xs e.params)[i]?.toList
        | .inline _ | .lean _ | .hpl .. | .const .. | .static .. | .cffi .. => []
      extHook (Report.cEntry e) args x t xs
  | _, .let x t _ (.op (.clo o) xs) _ => extHook (Report.cEntry o.ext) [] x t xs
  | _, .let x t _ (.op o xs) _ => catchall%
    match o.standard?, o.sig? with
    | some ce, some s => extHook ce (ExtParam.actualArgs xs s.params) x t xs
    | _, _ => ([], [])
  | _, .let _ _ _ (.lit _) _ | _, .let _ _ _ (.var _) _ | _, .let _ _ _ (.call ..) _ | _, .let _ _ _ (.ctor ..) _ | _, .let _ _ _ (.proj ..) _ | _, .let _ _ _ (.conv ..) _ | _, .let _ _ _ (.pap ..) _ | _, .let _ _ _ (.ap ..) _ | _, .let _ _ _ (.arith ..) _ | _, .let _ _ _ (.natCmp ..) _ | _, .let _ _ _ (.mk _) _ | _, .let _ _ _ (.field ..) _ | _, .let _ _ _ (.vmk ..) _ | _, .let _ _ _ (.vfield ..) _ | _, .let _ _ _ (.reset ..) _ | _, .let _ _ _ (.reuse ..) _ | _, .let _ _ _ (.wide ..) _ | _, .jp .. | _, .jmp .. | _, .cases .. | _, .ret _ | _, .unreachable | _, .inc .. | _, .dec .. => ([], [])

private def hooks (c : Code) (fused : Bool := false) : M (List C.Stmt × List C.Stmt) := do
  let ctx ← read
  let drain := match c with
    | .let _ _ _ (.call f _) _ => (ctx.drainCalls.lookup f).toList.map fun b => cst "hpl_drain" [decE b]
    | _ => []
  let some (base, kinds) := ctx.prof | return (drain, [])
  let some key := HookKey.of c | return (drain, [])
  let es := kinds.getD key []
  let st ← get
  set { st with site := st.site + es.length }
  let mut pre := drain
  let mut post := []
  for (k, i) in es.zipIdx do
    let (a, b) := if fused && k == .inc then ([], []) else hook ctx (base + st.site + i) c k
    pre := pre ++ a
    post := post ++ b
  return (pre, post)

private def scalarFact (x : Var) : M C.Stmt := do
  if (← read).certify then return cst "hpl_cert_scalar" [vE x, ← certMsg "sscalars" x " is not a tagged scalar"]
  return .unreachableIf (.not (.rd .isScalar [vE x]))

private def sScalar (x : Var) : M Bool := return ((← read).facts x).sscalar && (← read).ty x == some .obj

private def heapCert (x : Var) : M Unit := do
  if (← read).certify then emit (cst "hpl_cert_ptr_tag" [vE x, ← certMsg "heap" x " is a tagged scalar"])

private def decLine (x : Var) : M Unit := do
    if (← read).index.tokens.contains x then
      emit (.when (.not (.rd .isScalar [vE x])) (cst (if (← read).poolGive && ((← read).facts x).pool then "hpl_pool_give" else "lean_free_object") [vE x]))
    else if let some n := knownObjs (← read) false x then
      if (← read).certify then emit (cst "hpl_cert_shape" [vE x, decE n, ← certMsg "shapes" x s!" is not a cell with {n} object fields"])
      emit (cst "lean_dec_ref_known" [vE x, decE n])
    else if let some n := knownObjs (← read) true x then
      if (← read).certify then emit (cst "hpl_cert_shape" [vE x, decE n, ← certMsg "shapes" x s!" is not a cell with {n} object fields"])
      emit (cst "hpl_dec_known" [vE x, decE n])
    else if (← read).cur.releases.isExclusive x && !(← read).deferDec then
      if (← read).certify then emit (cst "hpl_cert_excl" [vE x, ← certMsg "frees" x])
      emit (cst (if ((← read).facts x).selem then "hpl_release_s" else "hpl_release") [vE x])
    else if ((← read).facts x).selem && !(← read).deferDec && (← read).ty x == some .obj then
      emit (cst "hpl_dec_s" [vE x])
    else
      let dd := (← read).deferDec
      let dec (p : C.Expr) : C.Stmt := cst (if dd then "hpl_dec_defer" else "hpl_dec") [p]
      let decA (p : C.Expr) : C.Stmt := cst (if dd then "hpl_dec_defer" else "hpl_dec_ref") [p]
      if neverScalar (← read) x && !dd then (do heapCert x; emit (.call none (.fx .decRef) [vE x]))
      else match (← read).ty x, dd with
        | some .obj, false | some .int, false | some (.adt _), false | none, false => emit (.call none (.fx .dec) [vE x])
        | some (.arr _), false => emit (.call none (.fx .decRef) [vE x])
        | .some t@(.bool), _ | .some t@(.u8), _ | .some t@(.u16), _ | .some t@(.u32), _ | .some t@(.u64), _ | .some t@(.usize), _ | .some t@(.f64), _ | .some t@(.f32), _ | .some t@(.obj), _ | .some t@(.int), _ | .some t@(.struct ..), _ | .some t@(.arr _), _ | .some t@(.adt _), _ | .some t@(.sum _), _ | .some t@(.u128), _ => emits (refStmts (← read).adts (vE x) dec decA t)
        | none, true => emit (dec (vE x))

private structure AppendTail (α : Type) where
  dst : Var
  left : Operand
  right : Operand
  decs : List (Var × Code) := []
  append : Code
  dec : Code
  next : α

private structure Lowered (α : Type) where
  src : Code
  act : α
  dec : Option (Var × α) := none
  append : Option (AppendTail α) := none

private inductive Fusion (α : Type) where
  | appendRange (x : Var) (str lo hi : Operand) (tail : AppendTail α)
  | move (x : Var) (image : ImagePlan.Use) (y : Operand) (dec : Code) (next : α)

private def lower {α : Type} (prims : PrimitiveView) (native deferDec : Bool)
    (node : Code → Code.F (Code × α) → α) (fuse : Code → Fusion α → α) (c : Code) : α :=
  let ranges := native && !deferDec && Rt.Row.utf8Count.decl?.any prims.providers.contains
  let strOp (f : Name) (op : StrOp) := (prims.exts.find? (·.name == f)).any (·.standardOp? == some (.str op))
  let step (src : Code) (fc : Code.F (Lowered α)) : Lowered α :=
    let plain := fun (_ : Unit) => node src (fc.map fun k => (k.src, k.act))
    match fc with
    | .dec y k =>
      { src, act := plain (), dec := some (y, k.act)
        append := k.append.map fun a => { a with decs := (y, src) :: a.decs } }
    | .let x _ _ (.prim f [l, r]) k =>
      let append := k.dec.bind fun (y, next) =>
        if ranges && r.var == y && l.var != y && strOp f .append then
          some ({ dst := x, left := l, right := r, append := src, dec := k.src, next } : AppendTail α)
        else none
      { src, act := plain (), append }
    | .let x _ _ (.prim f [s, lo, hi]) k =>
      let act := match k.append with
        | some a => if a.right.var == x && !a.decs.any (·.1 == x) && strOp f .extract then
            fuse src (.appendRange x s lo hi a) else plain ()
        | none => plain ()
      { src, act }
    | .let x t _ (.conv cv y) k =>
      let act := match k.dec with
        | some (z, next) =>
          match cv.image? t.key y.var (some z) with
          | some image => if image.owns then fuse src (.move x image y k.src next) else plain ()
          | none => plain ()
        | none => plain ()
      { src, act }
    | _ => catchall% { src, act := plain () }
  (Code.para step c).act

private def emitFusion (c : Code) : Fusion (M Unit) → M Unit
  | .appendRange x str lo hi a => do
    let rhs := C.Stmt.call (some (v a.dst)) (cfn "hpl_str_append_range") [vE a.left, vE str, vE lo, vE hi]
    let (pre, post) ← hooks c
    if pre.isEmpty && post.isEmpty then emit rhs else emit (.block (pre ++ [rhs] ++ post))
    for (y, d) in a.decs do
      emits (← hooks d).1
      decLine y
    let lh ← hooks a.append
    let decH ← hooks a.dec
    unless lh.1.isEmpty && decH.1.isEmpty do emit (.assign (v x) (.rd .box [.lit (.dec 0)]))
    emits lh.1
    emits decH.1
    a.next
  | .move x image y dec next => do
    let rhs := C.Stmt.call (some (v x)) (cfn (Conv.entryIn image.slot image.ty image.dir .move)) [vE y]
    let (pre, post) ← hooks c (fused := true)
    emits (← hooks dec).1
    if pre.isEmpty && post.isEmpty then emit rhs else emit (.block (pre ++ [rhs] ++ post))
    if ← sScalar x then emit (← scalarFact x)
    next

def splitLast {α : Type} (alts : List (Nat × α)) (dflt : Option α) : List (Nat × α) × Option α × Option Nat :=
  match dflt, alts.reverse with
  | some d, _ => (alts, some d, none)
  | none, last :: rest => (rest.reverse, some last.2, some last.1)
  | none, [] => ([], none, none)

private def switchArms (tag : C.Expr) (alts : List (Nat × C.Stmt)) (dflt : Option C.Stmt) : C.Stmt :=
  let (cases, last, _) := splitLast alts dflt
  .switch tag (cases.map (fun (n, s) => (some n, s)) ++ [(none, last.getD (.call none (.fx .unreachable) []))])

private def mixedSwitch? (r : Ctx) (x : Operand) (alts : List (Nat × C.Stmt)) : Option C.Stmt := do
  let shapes ← match r.ty x with
    | some .obj => some (r.cur.shapes.filterMap fun
        | (y, .ctor n o u s) => if y == x.var then some (n, o == 0 && u == 0 && s == 0) else none
        | _ => none)
    | some (.adt name) => (r.adts.find? (·.name == name)).map (fun adt =>
        adt.ctors.map fun c => (c.cidx, c.fields.isEmpty))
    | _ => none
  let mut scalar : Std.HashMap Nat Bool := {}
  for (n, b) in shapes do
    guard (scalar.getD n b == b)
    scalar := scalar.insert n b
  guard (alts.all fun (n, _) => scalar.contains n)
  let (imms, cells) := alts.partition fun (n, _) => scalar.getD n false
  guard (!imms.isEmpty && !cells.isEmpty)
  let branch (tag : C.Expr) (arms : List (Nat × C.Stmt)) := match arms with
    | [(_, body)] => body
    | _ => switchArms tag arms none
  return .switch (.rd .isScalar [vE x]) [(some 0, branch (.rd .ptrTag [vE x]) cells),
    (none, branch (.rd .unbox [vE x]) imms)]

private def exclStmts (e : C.Expr) (t : Ty) : M Unit := do
  match t with
  | .struct _ { fields := fs, .. } => for (⟨p, _⟩, i) in fs.attach.zipIdx do exclStmts (.member e s!"f{i}") p.2
  | .arr _ => setTo e .obj (← ensureT (some t) e)
  | .obj => setTo e .obj (crhs "hpl_ensure_flat" [e])
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .int | .adt _ | .sum _ | .u128 => pure ()

private def jobOwn (f : Name) (xs : List Var) : M (List C.Stmt) := do
  let some jd := ((← read).named f).head? | throw s!"leaner: internal: no job `{f}` for the join's driver"
  sub do
    for ((x, t), a) in jd.params.zip xs do
      unless jd.borrowed.contains x do exclStmts (vE a) t

private def joinFork (f : Name) (xs : List Var) (k : String) : M (List C.Stmt) := do
  let some jd := ((← read).named f).head? | throw s!"leaner: internal: no job `{f}` for the join's driver"
  let own ← jobOwn f xs
  let marks := (jd.params.zip xs).filterMap fun ((x, _), a) =>
    if jd.borrowed.contains x && jd.nats.contains x then some (C.Stmt.when (.not (.rd .isScalar [vE a])) (cst "lean_mark_mt" [vE a])) else none
  let z := C.Expr.lit (.dec 0)
  let (vs, vals) ← subR (xs.mapM val)
  return own ++ marks ++ vs ++ [.decl (.named s!"hpl_jb_{k}") "hpl_jb" (.braces ([.cast .size (.var s!"hpl_jr_{k}"), z, z, z] ++ vals)),
    cst "hpl_fork" [.cast .size (.addr (.var "hpl_jb"))]]

private def emitJump {α : Type} (j : JoinId) (xs : List α) (source : α → Var) (value : α → C.Expr) : M Unit := do
  let some target := (← read).joins.find? j | throw s!"leaner: unknown join point {j}"
  let ps := target.params
  unless ps.length == xs.length do throw s!"leaner: jump to join point {j} with wrong arity"
  let targets := ps.map (·.1)
  if xs.any (fun a => targets.contains (source a)) || (← read).slot.isSome then
    emit (.block ((xs.zip ps).map (fun (a, (p, t)) => .decl (cTyC t.lay) s!"_t{p}" (value a)) ++ ps.map fun (p, _) => .assign (v p) (.var s!"_t{p}")))
  else for (a, (p, _)) in xs.zip ps do emit (.assign (v p) (value a))
  gotoJp target.label

private inductive CaseArg where
  | tag (t : Ty)
  | outer (x : Var)
  deriving BEq

private def tagFits (t : Ty) (n : Nat) : Bool :=
  if t == .obj then n < 2 ^ 31 else if t == .bool then n < 2 else
    (scalarTyC t).any fun u => u.bits.any fun bits => n < 2 ^ (if t == .usize then 32 else bits)

private def tagArm (r : Ctx) (n : Nat) (c : Code) : Option (Option JoinId × List CaseArg) :=
  Code.walk (ρ := List (Var × CaseArg)) (fun vs _ fc =>
    let resolve (a : Operand) := (vs.lookup a.var).getD (.outer a.var)
    match fc with
    | .let x t _ e k => do
      let a ← match e with
        | .var y => if r.ty y == some t.lay then some (resolve y) else none
        | .lit l => do
          let (ty, val) ← match l with
            | .int u m => if u.isWord then some (u, m) else none
            | .nat m => some (.obj, m)
            | .bool b => some (.bool, b.toNat)
            | .f64 _ | .f32 _ | .erased | .str _ | .boxed .. | .static _ => none
          guard (ty == t.lay && val == n && tagFits ty n)
          some (.tag ty)
        | _ => catchall% none
      k ((x, a) :: vs)
    | .jmp j xs => some (some j, xs.map resolve)
    | .ret x => some (none, [resolve x])
    | .jp .. | .cases .. | .unreachable | .inc .. | .dec .. => none) [] c

private inductive CasePlan where
  | jump (j : JoinId) (args : List CaseArg)
  | ret (arg : CaseArg)
  | select (label : String) (bindings : List (Var × Expr)) (args : List (Var × Operand × Operand))

private def tagPlan (r : Ctx) (x : Operand) (alts : List (Nat × Code)) : Option CasePlan := do
  let (n, a) :: rest@(_ :: _) := alts | none
  let plan ← tagArm r n a
  guard (plan.2.any (· matches .tag _))
  let len := alts.length
  guard (n < len)
  let t ← r.ty x
  guard ((t matches .obj | .adt _ | .sum _) || tagFits t (len - 1))
  let mut seen : Std.HashSet Nat := {n}
  for (i, b) in rest do
    guard (!seen.contains i && i < len && tagArm r i b == some plan)
    seen := seen.insert i
  match plan with
  | (some j, xs) => return .jump j xs
  | (none, [arg]) => guard r.slot.isNone; return .ret arg
  | (none, _) => none

private def selectLet (r : Ctx) (x : Var) (e : Expr) : Bool :=
  (match r.ty x with
    | some .bool | some .u8 | some .u16 | some .u32 | some .u64 | some .usize | some .f32 | some .f64 => true
    | some .obj | some .int | some (.adt _) | some (.sum _) | some (.struct ..) | some (.arr _) | some .u128 | none => false) &&
  (match e with
    | .var _ | .lit _ => true
    | .prim f _ => r.ty x != some .f32 && r.ty x != some .f64 && Fuse.inTotalNs f && !["div", "mod", "toNat", "ofNat"].any (f.toString.endsWith ·)
    | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false)

private def selectArm (r : Ctx) (c : Code) (n : Nat) : Option (List (Var × Expr) × JoinId × List Operand) :=
  Code.walk (ρ := Nat) (fun n _ fc => match fc, n with
    | .let x _ _ e k, n + 1 => if selectLet r x e then (k n).map fun (ls, j, a) => ((x, e) :: ls, j, a) else none
    | .jmp j xs, _ => some ([], j, xs)
    | .let .., 0 | .jp .., _ | .cases .., _ | .ret _, _ | .unreachable, _ | .inc .., _ | .dec .., _ => none) n c

private def casePlan (r : Ctx) (x : Operand) (alts : List (Nat × Code)) (dflt : Option Code) : Option CasePlan := do
  guard (r.prof.isNone && !r.certify)
  if dflt.isNone && r.fnIdx.isNone then
    if let some plan := tagPlan r x alts then return plan
  guard ((r.unroll || r.jpLoop.isSome) && (r.ty x == some .bool || r.ty x == some .u8) && alts.all (·.1 ≤ 1))
  let arm (n : Nat) : Option Code := (alts.find? (·.1 == n)).map (·.2) <|> dflt
  let (l0, j0, a0) ← selectArm r (← arm 0) 4
  let (l1, j1, a1) ← selectArm r (← arm 1) 4
  let target ← r.joins.find? j0
  let ps := target.params
  guard (j0 == j1 && a0.length == ps.length && a1.length == ps.length)
  let pv := ps.map (·.1)
  guard (!(a0 ++ a1).any (pv.contains ·.var))
  return .select target.label (l0 ++ l1) (pv.zip (a0.zip a1))

private def emitCase (x : Operand) (tag : C.Expr) (plan : CasePlan) : M Unit := do
  let source : CaseArg → Var
    | .outer y => y
    | .tag _ => x.var
  let value : CaseArg → C.Expr
    | .outer y => vE y
    | .tag t => if t == .obj then .rd .unsignedToNat [tag] else .cast (cTyC t) tag
  match plan with
  | .jump j xs => emitJump j xs source value
  | .ret arg =>
    exitEv
    emit (.ret (value arg))
  | .select label bindings args =>
    for (y, e) in bindings do
      inBlock (do into (v y) (← expr y e))
    for (p, u, w) in args do
      emit (.assign (v p) (.cond (pcall .unpred [vE x]) (vE w) (vE u)))
    gotoJp label

private structure ImageCall where
  dst : Var
  src : Var
  borrowed : Bool
  extraRef : Bool

private def imageCall? (r : Ctx) (c : Code) : Option ImageCall := do
  guard (r.cur.made == [(.anonymous, .conv)] && r.cur.ret.key.elem?.isSome)
  let calls := c.collect fun
    | .let x _ _ (.call f xs) _ => [(x, f, xs)]
    | _ => []
  let [(x, f, [a])] := calls | none
  let [sig] := r.named f | none
  let [(p, .obj)] := sig.params | none
  let some (.op (.arr op .obj) [src, i]) := r.index.defs[a.var]? | none
  guard (op == .uget || op == .ugetBor)
  guard (sig.ret == .obj && !sig.assumes && c.any fun
    | .let _ _ _ (.op (.arr .uset .obj) [arr, idx, y]) _ => src.var == arr.var && i.var == idx.var && x == y.var
    | _ => false)
  let extraRef := op == .uget || c.any fun
    | .inc v 1 (.let y _ _ _ _) => v == a.var && x == y
    | _ => false
  return ⟨x, a.var, sig.borrowed.contains p, extraRef⟩

private def imageMap : C.Expr := .addr (.var "hpl_memo")

private def imageCall (site : ImageCall) (call : C.Stmt) : C.Stmt :=
  let x := vE site.src
  let y := vE site.dst
  let sole := if site.extraRef then C.Expr.bin .eq (.call (.var "lean_internal_get_rc") [x]) (decE 2)
    else pcall .isExclusive [x]
  let cached := C.Expr.deref (.var "cached")
  let hit := [C.Stmt.assign (v site.dst) cached, .call none (.fx .inc) [y]] ++
    (if site.borrowed then [] else [.call none (.fx .dec) [x]])
  let miss := [call, .call none (.fx .inc) [y], .set cached y]
  .ite (.bin .lor (.rd .isScalar [x]) sole) call
    (.block [.decl (.ptr .obj) "cached" (.call (.var "hpl_cv_find") [imageMap, x]),
      .ite cached (.block hit) (.block miss)])

private def transferParents (c : Code) : Std.HashSet Var :=
  let scope : Code.Scope (Std.HashMap Var Var) := {
    letK := fun ps x _ e => match e with
      | .proj (.obj _) p => ps.insert x p.var
      | _ => catchall% ps.erase x }
  c.foldScoped .altsFirst scope (fun ps parents node => match node with
    | .inc x n k => match ps[x]? with
      | some y => if k.transferParent? n == some y then parents.insert y else parents
      | none => parents
    | _ => catchall% parents) {} {}

private def builderSlots (r : Ctx) (c : Code) : Std.HashMap Var Slot := Id.run do
  if r.slot.isSome then return {}
  if c.any fun
    | .let _ _ _ (.call f xs) _ => f != r.cur.name && xs.any fun a => (r.facts a.var).lbFrame
    | _ => catchall% false
  then return {}
  let uses := c.fold Code.countStep {}
  return c.fold (fun slots node => match node with
    | .let _ _ false (.op (.lb .link) [b, x, i]) _ =>
      if (r.facts b.var).lbFrame && x.cast.isNone && i.cast.isNone && uses[x.var]? == some 1 then
        match r.index.defs[i.var]? with
        | some (.lit (.int .usize j)) => slots.insert x.var (.obj j)
        | _ => catchall% slots
      else slots
    | _ => catchall% slots) {}

def Gen.code (c : Code) : M Unit := do
  let r ← read
  let memo := imageCall? r c
  let immediate := if r.deferDec then transferParents c else {}
  let transfers := Reuse.fieldTransfers { r.cur with body := c }
  let slots := Thunk.mk fun _ => builderSlots r c
  let store (x : Var) (s : Slot) (y : Operand) : M Unit := do
    if (s matches .obj _) && y.cast.isNone && (r.index.defs[y.var]? matches some (.op (.lb .hole) [])) &&
        slots.get[x]? == some s then return
    emit (setSlotS s (vE x) (vE y))
  let node (c : Code) (fc : Code.F (Code × M Unit)) : M Unit := match fc with
    | .let x t _ e (k0, k) => match e, k0 with
      | .call f xs, .ret y => do
        emits (← hooks c).1
        if let some pl := (← read).slot then
          if x == y.var && f == (← read).cur.name then tailCall f (xs.map (·.var)) else
            inBlock do
              match ← slotCall pl x f (xs.map (·.var)) with
              | some r => emits r
              | none => emit (.call (some (v x)) (.fn (← callee f)) (← argsTo f (xs.map (·.var))))
            exitEv
            emits ((← slotStore pl.ty (vE y)) ++ [.retVoid])
        else if x == y.var then tailCall f (xs.map (·.var)) else
          inBlock (emit (.call (some (v x)) (.fn (← callee f)) (← argsTo f (xs.map (·.var)))))
          exitEv
          inBlock (emit (.ret (← val y)))
      | .ctor cidx size usize ssize fs, _ => do
        emits (← hooks c).1
        if size == 0 && usize == 0 && ssize == 0 then emit (.assign (v x) (.rd .box [decE cidx])) else
          let ac := allocCtor (← read) x
          if ac == "lean_alloc_ctor" then emit (.call (some (v x)) (.fx .allocCtor) [decE cidx, decE size, scalarSizeE usize ssize])
          else emit (.call (some (v x)) (cfn ac) [decE cidx, decE size, scalarSizeE usize ssize])
          for (s, y) in fs do store x s y
        if size == 0 && usize == 0 && ssize == 0 then k else withReader (fun r => { r with ctors := (x, size) :: r.ctors }) k
      | .reset n src mv, _ => do
        emits (← hooks c).1
        let known := (← read).cur.resets.contains x
        if known && (← read).certify then emit (cst "hpl_cert_excl" [vE src, ← certMsg "resets" x s!" (reset of {v src})"])
        let fast : List C.Stmt := (List.range n).filterMap (fun i => if mv.any (·.1 == i) then none else some (.call none (.fx .dec) [.rd .ctorGet [vE src, decE i]]))
          ++ [.assign (v x) (vE src)]
        if known then emit (.block fast) else
          let release := cst "hpl_reset_dec" [vE src]
          let slow : List C.Stmt := match copyShape (← read) x, eagerShape (← read) x with
            | some (tag, size, usize, ssize), _ =>
              [.call (some (v x)) (cfn C.FnMacro.resetCopy.spell) [vE src, decE tag, decE size, scalarSizeE usize ssize], release]
            | none, some (cidx, size, usize, ssize) =>
              [release, .call (some (v x)) (cfn "lean_alloc_ctor") [decE cidx, decE size, scalarSizeE usize ssize]]
            | none, none =>
              [release, .assign (v x) (.rd .box [.lit (.dec 0)])]
          emit (.ite (pcall .likely [pcall .isExclusive [vE src]]) (.block fast) (.block (mv.map (fun (_, y) => cst "lean_inc" [vE y]) ++ slow)))
        k
      | .reuse w cidx size usize ssize setTag fs, _ => do
        emits (← hooks c).1
        let r ← read
        let cell := (eagerShape r w.var).isSome || r.keep && (r.cur.resets.contains w.var || (copyShape r w).isSome)
        let tagSet : List C.Stmt := if setTag then [cst "lean_ctor_set_tag" [vE x, decE cidx]] else []
        if cell then emits (.assign (v x) (vE w) :: tagSet) else
          emit (.ite (.rd .isScalar [vE w]) (.block [.call (some (v x)) (cfn (allocCtor r x)) [decE cidx, decE size, scalarSizeE usize ssize]]) (.block (.assign (v x) (vE w) :: tagSet)))
        let keep := if cell && r.keep then (r.facts w.var).inPlace else []
        for (s, y) in fs do unless keep.contains (s, y.var) do store x s y
        if r.certify then
          for (s, y) in fs do
            if keep.contains (s, y.var) && !(s matches .scalar _ _ (.struct ..)) then
              let some ty := r.ty y.var | throw s!"leaner: internal: no layout for {v y}"
              let ty := cTyC ty
              emit (.block [.decl ty "_hv" (vE y), .decl ty "_hs" (getSlotE s (vE x)),
                .when (pcall .memcmp [.addr (.var "_hv"), .addr (.var "_hs"), .sizeof ty.spell]) (cst "hpl_cert_fail" [← certMsg "inPlace" w.var s!" does not hold {v y} in place"])])
        k
      | .pap g sym arity fs, _ => do
        emits (← hooks c).1
        match ← flatOf g fs.length arity with
        | some (tramp, fsym) =>
          let dn ← globalName
          item (sglobal (.named "hpl_cdesc") dn (descInit fsym (← papSym g sym)))
          emit (.call (some (v x)) (cfn "lean_alloc_closure") [.cast (.ptr .void) (.var tramp), decE (arity + 1), decE (fs.length + 1)])
          emit (cst "lean_closure_set" [vE x, decE 0, addrObj dn])
          for (y, i) in fs.zip (List.range fs.length) do emit (cst "lean_closure_set" [vE x, decE (i + 1), vE y])
        | none =>
          emit (.call (some (v x)) (cfn "lean_alloc_closure") [.cast (.ptr .void) (.var (← papSym g sym)), decE arity, decE fs.length])
          for (y, i) in fs.zip (List.range fs.length) do emit (cst "lean_closure_set" [vE x, decE i, vE y])
        k
      | .lit (.boxed t bits), _ => do
        emits (← hooks c).1
        let (vt, sz, val) : C.Ty × C.Expr × C.Expr := match t with
          | .usize => (.size, .sizeof "size_t", .cast .size (.lit (.u64 bits.toNat)))
          | .bool | .u8 | .u16 | .u32 | .u64 | .f64 | .f32 | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => (.u64, litN 8, .lit (.u64 bits.toNat))
        let init : C.Expr := .braces [hdrE (litN 0) (litN 0) (.bin .add (.sizeof "lean_ctor_object") sz), val]
        let kn ← globalName
        item (sglobal (.agg [.named "lean_object", vt] ["h", "v"]) kn init)
        emit (.assign (v x) (addrObj kn))
        k
      | .lit (.static s), _ => do
        emits (← hooks c).1
        let s ← fixClos s
        let fl ← s.clos.foldlM (init := ({} : Std.HashMap (Name × Nat × Nat) (String × String))) fun m (g, _, n) => do
          let ks := staticHeld g n s
          ks.foldlM (init := m) fun m k => do
            match ← flatOf g k n with
            | some r => return m.insert (g, k, n) r
            | none => return m
        let (defs, e) := ((staticVal ((← globalName) ++ "_") (fun g k n => fl[(g, k, n)]?) s).run' (0, {})).run
        defs.forM item
        emit (.assign (v x) (match s with | .scalar n => boxLitE n | _ => e))
        k
      | _, _ => catchall% do
        let (pre, post) ← hooks c
        let callS (f : Name) (xs : List Var) : M C.Stmt := do
          return .call (some (v x)) (.fn (← callee f)) (← argsTo f xs)
        let (pre0, rhs) ← subR (α := List C.Stmt) (do match e with
          | .mk xs => do
            let as : C.Expr := match t.lay with
              | .struct .. => .braces (xs.zipIdx.map fun (y, i) => .desig (member t.lay i) (vE y.var))
              | _ => .braces (xs.map (vE ·.var))
            pure [.assign (v x) (.cast (← ctC t.lay) (if t.lay.fixed?.isSome then .braces [as] else as))]
          | .vmk c xs => pure [.assign (v x) (.cast (← ctC t.lay) (.braces (.desig "tag" (decE c) :: if xs.isEmpty then [] else [.desig s!"u.c{c}" (.braces (xs.map (vE ·.var)))])))]
          | .prim f xs => match ← simd? f (xs.map (·.var)) t.lay with
            | some r => pure (r.into (some (v x)))
            | none => return (← primC x f xs).into (some (v x))
          | .call f xs => match (← read).drv with
            | some (j0, r0, j1, k) =>
              if f == j0 then joinFork f (xs.map (·.var)) k
              else if f == j1 then do
                let own ← jobOwn f (xs.map (·.var))
                let (es, r) ← subR (expr x e)
                pure (own ++ es ++ r.into (some (v x)) ++ [cst "hpl_join" [.cast .size (.addr (.var "hpl_jb"))], .assign (v r0) (.member (.var "hpl_jb") "r")])
              else pure [← callS f (xs.map (·.var))]
            | none => match ← (← read).slot.bindM (slotCall · x f (xs.map (·.var))) with
              | some r => pure r
              | none => pure [← callS f (xs.map (·.var))]
          | _ => catchall% return (← expr x e).into (some (v x)))
        let rhs := if pre0.any (· matches .decl ..) then [.block (pre0 ++ rhs)] else pre0 ++ rhs
        if let some site := memo.filter (·.dst == x) then
          emit (imageCall site (.block (pre ++ rhs ++ post)))
        else if pre.isEmpty && post.isEmpty then for s in rhs do emit s
        else emit (.block (pre ++ rhs ++ post))
        if ← sScalar x then emit (← scalarFact x)
        k
    | .inc x n (_, k) => do
      emits (← hooks c).1
      if ← sScalar x then
        if (← read).certify then emit (← scalarFact x)
        return ← k
      if let some (p, i) := transfers[x]? then
        emit (.ite (pcall .likely [pcall .isExclusive [vE p]])
          (setSlotS (.obj i) (vE p) (.rd .box [decE 0])) (.call none (.fx .inc) [vE x]))
        return ← k
      let inc (p : C.Expr) : C.Stmt := if n == 1 then cst "lean_inc" [p] else cst "lean_inc_n" [p, decE n]
      let incA (p : C.Expr) : C.Stmt := if n == 1 then cst "lean_inc_ref" [p] else cst "lean_inc_ref_n" [p, decE n]
      let incS (p : C.Expr) : C.Stmt := if n == 1 then .call none (.fx .inc) [p] else .call none (.fx .incN) [p, decE n]
      let incAS (p : C.Expr) : C.Stmt := if n == 1 then .call none (.fx .incRef) [p] else .call none (.fx .incRefN) [p, decE n]
      if neverScalar (← read) x then (do heapCert x; emit (incAS (vE x)))
      else match (← read).ty x with
        | some .obj | some .int | some (.adt _) | none => emit (incS (vE x))
        | some (.arr _) => emit (incAS (vE x))
        | .some t@(.bool) | .some t@(.u8) | .some t@(.u16) | .some t@(.u32) | .some t@(.u64) | .some t@(.usize) | .some t@(.f64) | .some t@(.f32) | .some t@(.struct ..) | .some t@(.sum _) | .some t@(.u128) => emits (refStmts (← read).adts (vE x) inc incA t)
      k
    | .dec x (_, k) => do
      emits (← hooks c).1
      if ← sScalar x then
        if (← read).certify then emit (← scalarFact x)
      else if immediate.contains x then withReader (fun r => { r with deferDec := false }) (decLine x)
      else decLine x
      k
    | .jp j ps _ (b0, body) (_, k) => do
      let r ← read
      let repeated := r.index.repeatedJps.contains j
      let label ← joinLabel j repeated
      let target : JoinTarget := ⟨ps, label⟩
      let joins := r.joins.insert j target
      let loop := r.index.loopJps.contains j && (!repeated || (b0.jumpsTo j && DeclFacts.simpleLoop none b0))
      let b ← sub do
        for (p, _) in ps do if ← sScalar p then emit (← scalarFact p)
        withReader (fun c => { c with joins, jpLoop := if loop then some label else c.jpLoop }) body
      withReader (fun c => { c with joins }) k
      emit (.label label)
      if loop then emit (.loop (uniformUpdates ps (Version.jumps j b0)) [.block b]) else emit (.block b)
    | .jmp j xs => do
      emits (← hooks c).1
      emitJump j xs Operand.var (vE ·.var)
    | .cases x fa fd => do
      let tag ← match (← read).ty x with
        | some .obj => do
          match (← read).cur.shapes.findSome? (fun | (y, .oneCell t sc n) => if y == x.var then some (t, sc, n) else none | _ => none) with
          | some (t, sc, n) =>
            let as := [vE x, decE (if n == 1 then 1 else 0), decE sc, decE t]
            if (← read).certify then value .uint (crhs "hpl_cert_tag1" (as ++ [← certMsg "shapes" x s!" is not the one cell (tag {t}) or the scalar {sc}"]))
            else pure (pcall .tag1 as)
          | none =>
            if (← read).cur.shapes.any (fun e => e.1 == x.var && e.2 matches .noScalar) then
              if (← read).certify then value .uint (crhs "hpl_cert_ptr_tag" [vE x, ← certMsg "shapes" x " is a boxed scalar, but every constructor of its type has fields"])
              else pure (.rd .ptrTag [vE x])
            else pure (.rd .objTag [vE x])
        | some (.adt n) => pure (match ((← read).adts.find? (·.name == n)).map (·.ctors.partition fun c => c.fields.isEmpty) with
          | some (sc, [c]) => pcall .tag1 [vE x, decE (if sc.length == 1 then 1 else 0), decE ((sc.head?.map (·.cidx)).getD 0), decE c.cidx]
          | _ => .rd .objTag [vE x])
        | some (.sum _) => pure (.member (vE x) "tag")
        | some (.struct ..) | some (.arr _) => throw s!"leaner: internal: `cases` on an unboxed value in `{(← read).cur.name}`"
        | _ => do
          let r ← read
          let hinted := if let some (.prim f [_]) := r.index.defs[x.var]? then r.exts.any (fun e => e.name == f && e.unlikely) else false
          pure (if hinted then pcall .expect [vE x, .lit (.dec 0)] else vE x)
      let alts := fa.map fun (n, a, _) => (n, a)
      if let some plan := casePlan (← read) x alts (fd.map (·.1)) then return ← emitCase x tag plan
      let known (tag : Nat) (r : Ctx) : Ctx := match (if r.ty x matches some .obj then r.cur.shapes.findSome? (fun | (y, .ctor c size _ _) => if y == x.var && c == tag then some size else none | _ => none) else none) with
        | some size => if size == 0 then r else { r with ctors := (x.var, size) :: r.ctors }
        | none => r
      let arms ← fa.mapM fun (n, _, f) => do
        return (n, C.Stmt.block (← sub (withReader (known n) f)))
      let dflt ← fd.mapM fun (_, f) => do return C.Stmt.block (← sub f)
      if dflt.isNone then
        if (← read).certify then
          if let [(n, body)] := arms then
            return ← emit (.switch tag [(some n, body), (none, cst "hpl_cert_fail" [← certMsg "cases" x s!" has not constructor {n}"])])
        else if tag matches .rd .objTag _ then
          if let some s := mixedSwitch? (← read) x arms then return ← emit s
      emit (switchArms tag arms dflt)
    | .ret x => do
      if memo.isSome then emit (cst "hpl_cv_drop" [imageMap])
      exitEv
      match (← read).slot with
      | some pl => emits ((← slotStore pl.ty (vE x)) ++ [.retVoid])
      | none => inBlock (emit (.ret (← val x)))
    | .unreachable => emit (.call none (.fx .unreachable) [])
  let body := lower r.toPrimitiveView r.native r.deferDec node emitFusion c
  if memo.isNone then body else inBlock do
    emit (.decl (.named "hpl_cv_map") "hpl_memo" (.braces [decE 0]))
    body

end Hpl.EmitC
