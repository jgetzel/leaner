module

public import Hpl.Back.EmitC.Ctx
import Hpl.Pass.Report
import Hpl.Pass.VersionBase
import Hpl.Back.EmitC.Code
public import Hpl.Back.C
import Gear.Dedup
import Hpl.Front.IR.Names
import Hpl.Pass.SlotPlan
open Gear

public section

open Lean

namespace Hpl.EmitC
open CText (f64Lit f32Lit)
open Gen

private def localScope : M C.Scope := return if (← read).split then .hidden else .static

private def linkOf (d : Decl) (fast : Bool) : M C.Link := do
  let scope ← if fast || d.internal && ((← read).exports.lookup d.name).isNone then localScope else pure .leanExport
  return { scope, inl := if d.cinline && scope == .static then .always else .plain, attrs := if d.ccold then [.noinline, .cold] else [] }

def Gen.head (d : Decl) (fast : Bool := false) : M C.Fn := do
  let rs := fast && (← read).restrict
  let params ← cParams d fun p =>
    let t := cTyC p.tl.lay
    if rs && p.assumed && p.acomps.isNone then C.Ty.restrict t else t
  let link ← linkOf d fast
  if let some (_, _, _, k) := (← read).drv then
    return { link := { scope := ← localScope }, ret := cTyC d.ret.lay, sym := s!"hpl_par_{k}", params, locals := [], body := [] }
  return { link, ret := cTyC d.ret.lay, sym := s!"{← sym d.name}{if fast then "___hpl_u" else ""}", params, locals := [], body := [] }

def Gen.header (d : Decl) (fast : Bool := false) : M String := return (← head d fast).head

private def Gen.fnItem (f : C.Fn) : M Unit := item (.fn f)

mutual
private def substE (m : Std.HashMap String C.Expr) : C.Expr → C.Expr
  | .var x => m.getD x (.var x)
  | .lit l => .lit l
  | .sizeof t => .sizeof t
  | .paren e => .paren (substE m e)
  | .cast t e => .cast t (substE m e)
  | .bin o a b => .bin o (substE m a) (substE m b)
  | .tbin o a b => .tbin o (substE m a) (substE m b)
  | .not e => .not (substE m e)
  | .cond c a b => .cond (substE m c) (substE m a) (substE m b)
  | .rd f as => .rd f (substEs m as)
  | .unreachableIf c e => .unreachableIf (substE m c) (substE m e)
  | .raw t => .raw t
  | .call f as => .call (substE m f) (substEs m as)
  | .str s => .str s
  | .member e f => .member (substE m e) f
  | .arrow e f => .arrow (substE m e) f
  | .index a i => .index (substE m a) (substE m i)
  | .addr e => .addr (substE m e)
  | .deref e => .deref (substE m e)
  | .compl e => .compl (substE m e)
  | .braces es => .braces (substEs m es)
  | .desig f e => .desig f (substE m e)
  | .pat p as => .pat p (substEs m as)
  | .neg e => .neg (substE m e)
private def substEs (m : Std.HashMap String C.Expr) : List C.Expr → List C.Expr
  | [] => []
  | e :: es => substE m e :: substEs m es
end

private def substC (m : Std.HashMap String C.Expr) : C.Callee → C.Callee
  | .c f => .c (substE m f)
  | c@(.fn _) | c@(.ext ..) | c@(.fx _) => c

private partial def substS (m : Std.HashMap String C.Expr) (tys : Std.HashMap String C.Ty) : C.Stmt → M (List C.Stmt)
  | .assign x e => return [match m[x]? with | some l => .set l (substE m e) | none => .assign x (substE m e)]
  | .decl t x e => return [.decl t x (substE m e)]
  | .call (some x) f as => match m[x]?, tys[x]? with
    | some l, some t => do
      let y ← temp t
      return [.call (some y) (substC m f) (substEs m as), .set l (.var y)]
    | some _, none => throw s!"leaner: internal: no C type for the slot variable {x}"
    | none, _ => return [.call (some x) (substC m f) (substEs m as)]
  | .call none f as => return [.call none (substC m f) (substEs m as)]
  | .block ss => return [.block (← substL m tys ss)]
  | .loop u ss => return [.loop u (← substL m tys ss)]
  | .switch e arms => return [.switch (substE m e) (← arms.mapM fun (n, s) => return (n, ← one m tys s))]
  | .ret e => return [.ret (substE m e)]
  | .retCall mt f as => return [.retCall mt (substC m f) (substEs m as)]
  | .unreachableIf c => return [.unreachableIf (substE m c)]
  | .expr e => return [.expr (substE m e)]
  | .set l e => return [.set (substE m l) (substE m e)]
  | .when c t => return [.when (substE m c) (← one m tys t)]
  | .ite c t e => return [.ite (substE m c) (← one m tys t) (← one m tys e)]
  | .staticAssert e msg => return [.staticAssert (substE m e) msg]
  | .forLoop i c st b => return [.forLoop (← substL m tys i) (substE m c) (← substL m tys st) (← one m tys b)]
  | s@(.label _) | s@(.goto _) | s@.retVoid | s@.cont | s@.brk => return [s]
where
  one (m : Std.HashMap String C.Expr) (tys : Std.HashMap String C.Ty) (s : C.Stmt) : M C.Stmt := do
    match ← substS m tys s with
    | [s] => return s
    | ss => return .block ss
  substL (m : Std.HashMap String C.Expr) (tys : Std.HashMap String C.Ty) (ss : List C.Stmt) : M (List C.Stmt) :=
    return (← ss.mapM (substS m tys)).flatten

def Ctx.ioParam (c : Ctx) : Option Var :=
  if c.inout && !c.split then c.input.facts.io else none

def ioParams (d : Decl) (x : Var) (nm : String) : String :=
  ", ".intercalate (d.params.map fun (y, t) => if y == x then s!"{cTyIn t.lay}* {nm}" else s!"{cTyIn t.lay} {v y}")

private def certEntry (d : Decl) : M Unit := do
  if !(← read).certify then return
  for p in d.formals do
    unless p.assumed do continue
    let x := p.x
    match p.acomps, p.tl.lay with
    | some cs, .struct _ { fields := fs, .. } =>
      for ((_, ft), i) in fs.zipIdx do
        if cs.getD i false && ft.isObj then emit (cst "hpl_cert_excl" [.member (vE x) s!"f{i}", ← certMsg "acomps" x s!" field {i}"])
    | some cs, _ =>
      emit (cst "hpl_cert_excl" [vE x, ← certMsg "assumed" x " (the cell of a component)"])
      for (c, i) in cs.zipIdx do
        if c then emit (cst "hpl_cert_excl" [.rd .ctorGet [vE x, decE i], ← certMsg "acomps" x s!" component {i}"])
    | none, .struct .. | none, .sum _ => pure ()
    | none, .bool | none, .u8 | none, .u16 | none, .u32 | none, .u64 | none, .usize | none, .f64 | none, .f32 | none, .obj | none, .int | none, .arr _ | none, .adt _ | none, .u128 => emit (cst "hpl_cert_excl" [vE x, ← certMsg "assumed" x])

private def staticLit : Lit → Option C.Expr
  | .bool b => some (.lit (.dec (if b then 1 else 0)))
  | .int .u64 n => some (.lit (.u64 n))
  | .int .usize n => some (.paren (.cast .size (.lit (.u64 n))))
  | .int .bool n | .int .u8 n => some (.paren (.cast .u8 (.lit (.decU n))))
  | .int .u16 n => some (.paren (.cast .u16 (.lit (.decU n))))
  | .int .u32 n => some (.paren (.cast .u32 (.lit (.decU n))))
  | .f64 bits => (f64Lit bits).map .raw
  | .f32 bits => (f32Lit bits).map .raw
  | .int .. => catchall% none
  | .nat _ | .erased | .str _ | .boxed .. | .static _ => none

def litBody? : Code → Option Lit
  | .let x _ _ (.lit l) (.ret y) => if y.var == x && y.cast.isNone then some l else none
  | _ => none

def globalStatic (d : Decl) : Bool :=
  d.global == some .init || (d.global == some .value && (d.baked.isSome || (litBody? d.body >>= staticLit).isSome))

private def globalDef (h : C.Fn) (init : Option C.Expr) : M Unit := do
  item (.global { scope := (← linkOf (← read).cur false).scope } h.ret h.sym init)

private def bakedEntry (f : Name) : M String := do
  unless ((← read).named f).any (·.internal) do throw s!"leaner: internal: missing baked closure adapter for `{f}`"
  let entry ← papSym f ""
  if entry.isEmpty then throw s!"leaner: internal: no baked closure entry for `{f}`"
  return entry

private def globalItems (d : Decl) (h : C.Fn) : M Unit := do
  if d.global == some .init then return ← globalDef h none
  if let some b := d.baked then
    let pfx := s!"hpl_g_{CText.hex16 (hash d.name.toString)}_"
    item bakedAssert
    (← bakedItems pfx b.objs bakedEntry).forM item
    return ← globalDef h (some (bakedRefE pfx b.root))
  globalDef h (litBody? d.body >>= staticLit)

def boxedFunction (name : Name) (h : C.Fn) (bs : String) (formals : List (Ty × Bool)) (voids : List Nat)
    (result : Ty) : Except String C.Fn := do
  let n := formals.length + voids.length
  unless h.params.length == formals.length do
    throw s!"leaner: internal: the Lean ABI entry of `{name}` has {h.params.length} C parameters for {formals.length} parameters (EmitC boxedEntryItem)"
  let big := n > maxClosureArgs
  let slot (i : Nat) : C.Expr := if big then .index (.var "a") (decE i) else .var s!"a{i}"
  let ps := (List.range n).filter (!voids.contains ·)
  let mut args : List C.Expr := []
  let mut decs : List C.Stmt := voids.map fun i => cst "lean_dec" [slot i]
  for (((t, borrowed), i), (ct, _)) in (formals.zip ps).zip h.params do
    if t.isScalar then
      args := args ++ [.cast ct (.call (.var (unboxOp t)) [slot i])]
      decs := decs ++ [cst "lean_dec" [slot i]]
    else if ct == .obj then
      args := args ++ [slot i]
      if borrowed then decs := decs ++ [cst "lean_dec" [slot i]]
    else throw s!"leaner: internal: parameter {i} of `{name}`'s Lean ABI entry is neither an object nor a scalar (EmitC boxedEntryItem)"
  if !result.isScalar && h.ret != .obj then
    throw s!"leaner: internal: `{name}`'s Lean ABI entry returns neither an object nor a scalar (EmitC boxedEntryItem)"
  let ret : C.Expr := if result.isScalar then .call (.var (boxOp result)) [.var "r"] else .var "r"
  let params : List (C.Ty × String) := if big then [(.ptr .obj, "a")] else (List.range n).map fun i => (.obj, s!"a{i}")
  return { link := { scope := h.link.scope }, ret := .obj, sym := bs, params, locals := [(h.ret, "r")],
           body := [.call (some "r") (cfn h.sym) args] ++ decs ++ [.ret ret] }

private def boxedEntryItem (d : Decl) (bs : String) : M Unit := do
  let h := { (← head d) with link := ← linkOf d false }
  match boxedFunction d.name h bs (d.formals.map (fun p => (p.tl.lay, p.borrowed))) d.voids d.ret.lay with
  | .ok f => fnItem f
  | .error why => throw why

def Gen.decl : M Unit := do
  let c0 ← read
  let d := c0.cur
  let fa := c0.input.facts
  let fast := d.hasAssumptions
  let h ← head d fast
  modify fun st => { st with gpre := h.sym, gk := 0 }
  if globalStatic d then return ← globalItems d h
  if let (some b, true) := (d.baked, Report.bakedRead d) then
    let pfx := s!"hpl_once_{CText.hex16 (hash d.name.toString)}_"
    item bakedAssert
    (← bakedItems pfx b.objs bakedEntry).forM item
    fnItem { h with link := h.link.inlined, body := [.ret (match b.objs.isEmpty, b.root with | true, .box n => boxLitE n | _, r => bakedRefE pfx r)] }
    return
  if fa.emptyArr then
    let n ← sym d.name
    item (sglobal (.agg [.named "lean_object", .size, .size] ["h", "size", "cap"]) s!"{n}___k" (.braces [hdrE (.var "LeanArray") (litN 0) (litN 0), litN 0, litN 0]))
    fnItem { h with link := h.link.inlined, body := [.ret (addrObj s!"{n}___k")] }
    return
  let sn ← sym d.name
  let io := c0.ioParam
  if io.isSome && !fast && !(d.internal && ((← read).exports.lookup d.name).isNone) then
    throw s!"leaner: internal: emitfacts gave `{d.name}` an in-out parameter, but it is exported (Hpl/Pass/DeclFacts.lean ioParam)"
  let plan := if !c0.slotOn || c0.fnIdx.isSome || c0.drain.isSome || c0.prof.isSome then none else io.bind fun _ => fa.slot
  let fn := sn ++ (if fast then "___hpl_u" else "")
  if let some pl := plan then
    let x := pl.x
    let tn ← ct pl.ty
    let byval := Std.HashSet.ofList (((Place.lays (d.params ++ Code.binders d.body)).filter (·.2 matches .struct .. | .sum _)).map (·.1))
    let some lvs := Slot.placedLeaves c0.layout c0.adtTab pl.ty | throw s!"leaner: internal: the slot plan of `{d.name}` has no layout"
    let bound := pl.bind.mergeSort (·.1 ≤ ·.1)
    let aliases : Std.HashMap String C.Expr := bound.foldl (fun m (y, k) => match lvs[k]? with
      | some (off, t, _) => m.insert (v y) (slotLeaf off t)
      | none => m) {}
    let lays := (x, pl.ty) :: Place.lays (Code.binders d.body)
    let tys : Std.HashMap String C.Ty := lays.foldl (fun m (y, t) => m.insert (v y) (cTyC t)) {}
    let asg := fa.body.assigned
    let (fl, flS) ← unflat d (· == x)
    let byv := d.params.filter fun (y, t) => y != x && asg.contains y && (t.lay matches .struct .. | .sum _) && !fl.any (·.2 == v y)
    let ioPs ← ioParams d x "_io"
    let fwdIo ← fwd d fun y => if y == x then .addr (vE y) else vE y
    let (body, temps) ← withTemps do
      let b ← sub do
        if fast then certEntry d
        withReader (fun c => { c with byval, slot := some pl }) (code d.body)
      (← b.mapM (substS aliases tys)).flatten |> pure
    let asserts := lvs.map fun (off, _, path) => C.Stmt.staticAssert (.bin .eq (pcall .offsetof [.var tn, .var path]) (decE off)) "hpl: slot layout"
    fnItem { link := { scope := .static }, ret := .void, sym := s!"{fn}___io", params := ioPs,
             locals := fl ++ (lays.filter fun (y, _) => (pl.bind.lookup y).isNone).map (fun (y, t) => (cTyC t, v y)) ++ temps,
             body := asserts ++ flS ++ byv.map (fun (y, t) => .decl (cTyC t.lay) s!"_p{y}" (vE y)) ++
               [.block (byv.map (fun (y, t) => .decl (cTyC t.lay) (v y) (.var s!"_p{y}")) ++ [.label "_start", .assign (v x) (.deref (.var "_io"))] ++ body)] }
    fnItem { h with link := h.link.inlined, body := [cst s!"{fn}___io" fwdIo, .ret (vE x)] }
  else
    let plain := !d.once && d.global.isNone && io.isNone && !fast && (← read).drv.isNone
    let asg := fa.body.assigned
    let (fl, flS) ← unflat d
    let byv := d.params.filter fun (y, t) => asg.contains y && (t.lay matches .struct .. | .sum _) && !fl.any (·.2 == v y)
    let ((pre, inner), temps) ← withTemps do
     let pre ← sub do
      if let some i := (← read).fnIdx then emit (ProfileOp.fn.stmt [decE i, decE 0])
      if let some b := (← read).drain then emit (cst "hpl_drain" [decE b])
      if fast then certEntry d
     let inner ← sub do
      for (x, t) in byv do emit (.decl (cTyC t.lay) (v x) (.var s!"_p{x}"))
      let lbf := (d.params.find? (·.2.facts.lbFrame)).map (·.1)
      if let some b := lbf then
        let hd : C.Expr := .addr (.var "hpl_hd")
        emits [.decl .obj "hpl_hd" (.member (vE b) "f0"), .set (.member (vE b) "f0") (.cast .obj hd),
          .when (.not (.member (vE b) "f1")) (.set (.member (vE b) "f1") (.cast .size hd))]
      emit (.label "_start")
      let loop := fa.body.loop
      let byval := Std.HashSet.ofList (((Place.lays (d.params ++ Code.binders d.body)).filter (·.2 matches .struct .. | .sum _)).map (·.1))
      let b ← sub (withReader (fun c => { c with unroll := loop, byval, lbFrame := lbf.isSome }) (code d.body))
      if loop then
        let edges := (Version.selfTail d.name d.body).map (·.map Operand.var)
        emit (.loop (uniformUpdates d.params edges) b)
      else for s in b do emit s
     return (pre, inner)
    let pre := flS ++ pre ++ byv.map fun (x, t) => .decl (cTyC t.lay) s!"_p{x}" (vE x)
    let f : C.Fn := { h with locals := fl ++ (Place.lays (Code.binders d.body)).map (fun (x, t) => (cTyC t, v x)) ++ temps, body := pre ++ [.block inner] }
    let ls ← localScope
    let f := if d.once then { f with sym := f.sym.replace sn (sn ++ "___once") }
      else if d.global.isSome then { f with sym := sn ++ "___init", link := { scope := ls } } else if io.isSome then { f with link := f.link.inlined, sym := fn ++ "___v" } else f
    let pv ← linkOf d false
    fnItem (if plain then { f with link := pv } else f)
    if d.global.isSome then globalDef h none
    if let some x := io then
      let some t := (d.params.lookup x) | throw s!"leaner: internal: no in-out parameter {v x}"
      let pv ← ioParams d x
      fnItem { link := { scope := .static }, ret := .void, sym := s!"{fn}___io", params := pv, locals := [(cTyC t.lay, "_r")],
               body := [.call (some "_r") (cfn s!"{fn}___v") (← fwd d fun y => if y == x then .deref (vE y) else vE y), .set (.deref (vE x)) (.var "_r")] }
      fnItem { h with link := h.link.inlined, body := [cst s!"{fn}___io" (← fwd d fun y => if y == x then .addr (vE y) else vE y), .ret (vE x)] }
  if let some bs := (← read).boxed.lookup d.name then boxedEntryItem d bs
  if argsEntry d && (← read).declaresPlain d.name then
    let n ← sym d.name
    fnItem { link := { scope := ← localScope }, ret := .obj, sym := s!"{n}___args", params := [(.ptr .obj, "a")], locals := [],
             body := [.retCall false (cfn n) ((List.range d.formals.length).map fun i => .index (.var "a") (decE i))] }
  if d.once then
    let n ← sym d.name
    let c : C.Expr := .addr (.var s!"{n}___c")
    let r : C.Expr := .var "r"
    let h0 ← head d
    if d.ret.lay.isScalar then
      let t := cTyC d.ret.lay
      let i : C.Expr := .addr (.var s!"{n}___i")
      let f : C.Expr := .var "f"
      item (.global { scope := .static } t s!"{n}___c" none)
      item (.global { scope := .static } .u8 s!"{n}___i" none)
      let body : List C.Stmt := [.call (some "f") (cfn "__atomic_load_n") [i, .var "__ATOMIC_ACQUIRE"],
        .when f (.block [cst "__atomic_load" [c, .addr r, .var "__ATOMIC_RELAXED"], .ret r]),
        .call (some "r") (cfn s!"{n}___once") [],
        cst "__atomic_store" [c, .addr r, .var "__ATOMIC_RELAXED"],
        cst "__atomic_store_n" [i, decE 1, .var "__ATOMIC_RELEASE"], .ret r]
      fnItem { h0 with locals := [(t, "r"), (.u8, "f")], body }
    else
      item (.global { scope := .static } .obj s!"{n}___c" none)
      let body : List C.Stmt := [.call (some "r") (cfn "__atomic_load_n") [c, .var "__ATOMIC_ACQUIRE"], .when r (.ret r), .call (some "r") (cfn s!"{n}___once") [],
        .when (.not (.rd .isScalar [r])) (if d.ret.lay == .obj then cst "lean_mark_persistent" [r] else .set (.arrow r "m_rc") (decE 0)),
        cst "__atomic_store_n" [c, r, .var "__ATOMIC_RELEASE"], .ret r]
      fnItem { h0 with locals := [(.obj, "r")], body }
  if fast && (!d.internal || d.entry || ((← read).exports.lookup d.name).isSome) then
    let (fl, flS) ← unflat d
    let (body, temps) ← withTemps <| sub do
      emits flS
      for formal in d.formals do
        unless formal.assumed do continue
        let x := formal.x
        let cs := formal.acomps.getD []
        match formal.tl.lay with
        | .struct _ { fields := fs, .. } =>
          for ((_, ft), i) in fs.zipIdx do
            if cs.getD i false && ft.isObj then setTo (.member (vE x) s!"f{i}") .obj (← ensureT ft (.member (vE x) s!"f{i}"))
        | t =>
          let sp := t.spine (← read).adts ((formal.mode.filter (·.unique) |>.bind (·.spine.head?)).getD [])
          into (v x) (← if sp.isEmpty then ensureE x (vE x) else pure (crhs "hpl_ensure_spine" (vE x :: spineMasksE sp)))
          let adts : List AdtInfo := (← read).adts
          let fts : List (Slot × Ty) := match t with
            | .adt n => (((adts.find? (·.name == n)).bind (·.ctors.head?)).map (·.cellSlots)).getD []
            | _ => []
          for (c, i) in cs.zipIdx do
            if c then
              let (ss, e) ← subR (do value .obj (← ensureT ((fts.find? (·.1 == .obj i)).map (·.2)) (.rd .ctorGet [vE x, decE i])))
              emit (.when (pcall .hasComp [vE x, decE i]) (.block (ss ++ [cst "lean_ctor_set" [vE x, decE i, e]])))
      emit (.retCall false (cfn s!"{← sym d.name}___hpl_u") (← argsFor ((← read).keepsAbi d) (d.formals.map (·.tl.lay)) (d.formals.map (·.x))))
    let h0 ← head d
    fnItem { h0 with locals := fl ++ temps, body }

def externProtos (imported : Name → Bool) (p : Program) (unref : Name → Name := id) (aggRegs : Nat := 2) (regBytes : Nat := 8) (layout : Gear.Layout.Data := .lp64) : List (List C.Item) :=
  let adts := p.adtMap
  let proto (r : C.Ty) (s : String) (ts : List C.Ty) : C.Item := .proto { scope := .plain } r s (ts.map (·, ""))
  let groups := p.exts.filter (fun e => imported (unref e.name) || !p.declMap.contains e.name) |>.filterMap fun e =>
    match e.kind with
    | .standard fn =>
      let ts := (e.params.filter (!·.erased)).map (cTyC0 ·.ty)
      let as := (List.range ts.length).map (s!"a{·}")
      if libmFns.contains fn then
        let body : List C.Stmt := as.map (fun a => C.Stmt.expr (.raw s!"__asm__(\"\" : \"+g\"({a}))")) ++ [.ret (.call (.var fn) (as.map .var))]
        let link : C.Link := { scope := .static, inl := .hint }
        let params := ts.zip as
        some [proto (cTyC0 e.ret) fn ts, .fn { link, ret := cTyC0 e.ret, sym := callName fn, params, locals := [], body }]
      else some [proto (cTyC0 e.ret) (overrideSym fn) ts]
    | .lean sym => some [proto (cTyC0 e.ret) sym (e.params.map (cTyC0 ·.ty))]
    | .hpl sym ps r =>
      some [proto (cTyC r) sym (ps.flatMap fun t => match regLeaves layout adts aggRegs regBytes t with | some ls => ls.map (cTyC ·.1) | none => [cTyC t])]
    | .const sym _ => some [.global { scope := .extern } (cTyC0 e.ret) sym none]
    | .inline _ | .static .. | .cffi .. => none
  ((groups.map fun is => (String.join (is.map (·.print)), is)).mergeSort (·.1 ≤ ·.1)).map (·.2)

def staticArrays (p : Program) : List (List C.Item) :=
  let one := p.exts.foldl (init := (([] : List String), ([] : List ExtFn))) fun (seen, es) e => match e.kind with
    | .static sym .. => if seen.contains sym then (seen, es) else (sym :: seen, es ++ [e])
    | _ => (seen, es)
  let call (f : String) (as : List C.Expr) : C.Expr := .call (.var f) as
  one.2.filterMap fun e => match e.kind with
    | .static sym t vals =>
      let ct := cTyC0 t
      let elemC (v : Nat) : C.Expr := match t with
        | .f64 => .raw ((f64Lit v.toUInt64).getD "0")
        | .f32 => .raw ((f32Lit v.toUInt32).getD "0")
        | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => .paren (.cast ct (.lit (.u64 v)))
      let st := s!"hpl_st_{sym}"
      let i : C.Expr := .var "i"
      let body : List C.Stmt := [.when (.bin .land (call "lean_is_scalar" [i]) (.bin .lt (call "lean_unbox" [i]) (litN vals.size))) (.ret (.index (.var st) (call "lean_unbox" [i]))),
        .decl .obj "r" (call "lean_array_get_panic" [call (boxOp t) [.var "d"]]), .decl ct "v" (call (unboxOp t) [.var "r"]),
        cst "hpl_dec" [.var "r"], .ret (.var "v")]
      let params : List (C.Ty × String) := [(ct, "d"), (.named "b_lean_obj_arg", "i")]
      let link : C.Link := { scope := .static, inl := .hint }
      let tab : C.Item := .global { scope := .static } (.arrN (.const ct) vals.size) st (some (.braces (vals.toList.map elemC)))
      some [tab, .fn { link, ret := ct, sym := s!"hpl_sg_{sym}", params, locals := [], body }]
    | _ => none

def papProtos (b : Backend) : List C.Item :=
  let p := b.prog
  ((b.decls.flatMap (·.paps.toList)).filter (fun (g, _) => !(p.decl? g).any fun d => papEntry d != .lean)).map (·.2) |> dedup |>.map fun (s, n) =>
    .proto { scope := .leanExport } .obj s (if n > maxClosureArgs then [(.ptr .obj, "")] else List.replicate n (.obj, ""))

end Hpl.EmitC
