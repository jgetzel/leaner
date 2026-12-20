module

public import Hpl.Spec.C
public import Hpl.Back.C
import Hpl.Front.Fresh
import Hpl.Front.Boundary
import Hpl.Back.EmitC.CType
import Hpl.Back.EmitC.Names
import Gear.Dedup
import Hpl.Back.EmitC.ArrOp
open Gear

public section

open Lean

namespace Hpl.EmitC
open Gen

private def vr (x : String) : C.Expr := .var x
private def nm (k : Nat) : C.Expr := decE k
private def cl (f : String) (as : List C.Expr) : C.Expr := .call (.var f) as
private def callS (f : String) (as : List C.Expr) : C.Stmt := cst f as
private def nt (s : String) : C.Ty := .named s
private def decS (e : C.Expr) : C.Stmt := .call none (.fx .dec) [e]
private def plainL : C.Link := { scope := .plain }
private def fnI (l : C.Link) (ret : C.Ty) (sym : String) (ps : List (C.Ty × String)) (body : List C.Stmt) : C.Item :=
  .fn { link := l, ret, sym, params := ps, locals := [], body }
private def line (i : C.Item) : String := String.ofList i.print.toList.dropLast
private def cq (c : Bool) (t : C.Ty) : C.Ty := if c then .const t else t

private def cParam (n : String) (i : Nat) : String := if plainC n then n else s!"a{i}"

def cFnTy (sig : String) : String := s!"hpl_fn_{CText.hex (hash (cFnKey sig)).toNat}"

private def cFnDef (sig : String) : List C.Top :=
  let (r, ps) := (cFnSplit sig).getD ("void", [])
  [C.Top.guarded (.fnTy (cFnTy sig)) [.typedef (.fnPtr (nt r) (if ps.isEmpty then [.void] else ps.map (nt ·.1))) (cFnTy sig)]]

def cffiProto (e : ExtFn) : Except String (List C.Top × String) := do
  let .cffi sym _ args ret noLen := e.kind | throw s!"leaner: internal: `{e.name}` is not @[c_ffi]"
  unless CText.isIdent sym && !cKeywords.contains sym do
    throw s!"leaner: @[c_ffi {sym}] `{e.name}`: `{sym}` is not a C identifier"
  let ps : List (C.Ty × String) := args.zipIdx.flatMap fun (a, i) => match a with
    | .val n t sg => [(nt (cValTy t sg), cParam n i)]
    | .arr n _ _ c | .sarr n _ c => if noLen.contains i then [(.ptr (cq c .void), cParam n i)] else match a with
      | .arr _ t sg _ => [(.ptr (cq c (nt (cValTy t sg))), cParam n i), (.size, s!"{cParam n i}_len")]
      | _ => [(.ptr (cq c (nt (cTy (match a with | .sarr _ t _ => t | _ => .u8)))), cParam n i), (.size, s!"{cParam n i}_len")]
    | .ref n .. => [(.ptr (.const .void), cParam n i)]
    | .out n .. => [(.ptr .void, cParam n i)]
    | .str n => [(.ptr (.const .char), cParam n i)]
    | .cell .. | .ring .. => []
    | .fn n sig => [(nt (cFnTy sig), cParam n i)]
    | .unit _ => []
  let r : C.Ty := match ret.fnSig?, ret.cval? with | some sig, _ => nt (cFnTy sig) | _, some (t, sg) => nt (cValTy t sg) | _, none => .void
  let proto : C.Item := .proto plainL r sym ps
  let tok := s!"hpl_sig_{sym}_{CText.hex (hash (line proto)).toNat}"
  return ([C.Top.guarded (.ffi sym) ([.ifs [(.not (.defined (.knob .noProtos)), [.item proto])] [], .asmProto plainL r s!"hpl_cf_{sym}" ps sym] ++
    tokTops s!"hpl_ref_sig_{sym}" tok)], tok)

private def cbBuf (cb : Callback) : Option (Nat × CArg) :=
  cb.args.zipIdx.find? (·.1 matches .arr .. | .sarr ..) |>.map fun (a, i) => (i, a)

private def cbPorts (cb : Callback) : List (CArg × Nat) := cb.args.zipIdx.filter (·.1 matches .cell .. | .ring ..)

private def cbHasObj (cb : Callback) : Bool := cb.state.isSome || (cbBuf cb).isSome || !(cbPorts cb).isEmpty

private def cbT (cb : Callback) : C.Ty := nt s!"hpl_cb_{cb.sym}"

private def cbPortMems (cb : Callback) : List (C.Ty × String) := (cbPorts cb).flatMap fun (a, _) => match a with
  | .cell n t sg => [(.atomic (nt (cValTy t sg)), s!"p_{n}")]
  | .ring n t sg cap => [(.agg [.atomic .u32, .atomic .u32, .arrN (nt (cValTy t sg)) (.num (cap + 1))] ["head", "tail", "el"], s!"p_{n}"), (.ptr .void, s!"p_{n}_arr")]
  | .val .. | .arr .. | .sarr .. | .unit _ | .ref .. | .out .. | .str _ | .fn .. => []

private def cbPortFns (cb : Callback) (body : Bool) : List C.Item := (cbPorts cb).filterMap fun (a, _) =>
  let lib := cb.lib.isSome
  let ps (p : C.Ty × String) : List (C.Ty × String) := if lib then [p] else [(.ptr (cbT cb), "cb"), p]
  let get (fallback : Option C.Expr) : List C.Stmt := if !lib then [] else
    [.decl (.ptr (cbT cb)) "cb" (cl "__atomic_load_n" [.addr (vr s!"hpl_cbs_{cb.sym}"), vr "__ATOMIC_ACQUIRE"]),
     .when (.not (vr "cb")) (match fallback with | some e => .ret e | none => .retVoid)]
  let mk (r : C.Ty) (x : String) (p : C.Ty × String) (b : List C.Stmt) : C.Item :=
    if body then fnI plainL r x (ps p) b else .proto plainL r x (ps p)
  let pn (n : String) : C.Expr := .arrow (vr "cb") s!"p_{n}"
  match a with
  | .cell n t sg => some (mk .void s!"{cb.sym}_set_{n}" (nt (cValTy t sg), "v")
      (get none ++ [callS "atomic_store_explicit" [.addr (pn n), vr "v", vr "memory_order_release"]]))
  | .ring n t sg cap => some (mk .u8 s!"{cb.sym}_push_{n}" (nt (cValTy t sg), "e") (get (some (nm 0)) ++
      [.decl .u32 "t" (cl "atomic_load_explicit" [.addr (.member (pn n) "tail"), vr "memory_order_relaxed"]),
       .decl .u32 "u" (.cond (.bin .eq (vr "t") (nm cap)) (nm 0) (.bin .add (vr "t") (nm 1))),
       .when (.bin .eq (vr "u") (cl "atomic_load_explicit" [.addr (.member (pn n) "head"), vr "memory_order_acquire"])) (.ret (nm 0)),
       .set (.index (.member (pn n) "el") (vr "t")) (vr "e"),
       callS "atomic_store_explicit" [.addr (.member (pn n) "tail"), vr "u", vr "memory_order_release"],
       .ret (nm 1)]))
  | .val .. | .arr .. | .sarr .. | .unit _ | .ref .. | .out .. | .str _ | .fn .. => none

private def cbPortsPre (cb : Callback) : List C.Stmt := (cbPorts cb).flatMap fun (a, i) =>
  let pn (n : String) : C.Expr := .arrow (vr "hpl_c") s!"p_{n}"
  match a with
  | .cell n t sg => [.decl (nt (cValTy t sg)) s!"hpl_p{i}" (cl "atomic_load_explicit" [.addr (pn n), vr "memory_order_acquire"])]
  | .ring n t sg cap =>
    let arr : C.Expr := .cast .obj (.arrow (vr "hpl_c") s!"p_{n}_arr")
    let el := nt (cValTy t sg)
    [.block [.decl .u32 "h" (cl "atomic_load_explicit" [.addr (.member (pn n) "head"), vr "memory_order_relaxed"]),
      .decl .u32 "t" (cl "atomic_load_explicit" [.addr (.member (pn n) "tail"), vr "memory_order_acquire"]),
      .decl (.ptr el) "d" (.cast (.ptr el) (cl "lean_sarray_cptr" [arr])),
      .decl .size "k" (nm 0),
      .forLoop [] (.bin .ne (vr "h") (vr "t")) [] (.block [
        .set (.index (vr "d") (vr "k")) (.index (.member (pn n) "el") (vr "h")),
        .assign "k" (.bin .add (vr "k") (nm 1)),
        .assign "h" (.cond (.bin .eq (vr "h") (nm cap)) (nm 0) (.bin .add (vr "h") (nm 1)))]),
      .set (.arrow (cl "lean_to_sarray" [arr]) "m_size") (vr "k"),
      callS "atomic_store_explicit" [.addr (.member (pn n) "head"), vr "h", vr "memory_order_release"]]]
  | .val .. | .arr .. | .sarr .. | .unit _ | .ref .. | .out .. | .str _ | .fn .. => []

private def cbElem : CArg → String
  | .arr _ t sg _ => cValTy t sg
  | .sarr _ t _ => cTy t
  | .val .. | .unit _ | .ref .. | .out .. | .str _ | .cell .. | .ring .. | .fn .. => "void"

private def cbParams (cb : Callback) (defn := false) : List (C.Ty × String) :=
  if let some l := cb.lib then l.params.zipIdx.map fun ((t, n), i) => (nt t, if defn then s!"hpl_l{i}" else n) else
  (if cbHasObj cb then [(.ptr .void, "hpl_cb")] else []) ++ cb.args.zipIdx.flatMap fun (a, i) => match a with
    | .val n t sg => [(nt (cValTy t sg), cParam n i)]
    | .arr n .. | .sarr n .. => [(.ptr (nt (cbElem a)), cParam n i), (.size, s!"{cParam n i}_len")]
    | _ => catchall% []

private def cbRet (cb : Callback) : C.Ty :=
  if cb.lib.isSome then .void else if (cbBuf cb).isSome then .int else match cb.ret with | .val t sg => nt (cValTy t sg) | _ => .void

private def libSig (l : CbLib) : String := s!"void({", ".intercalate (l.params.map fun (t, n) => s!"{t} {n}")})"

def cbProto (cb : Callback) : Except String (List C.Top × String) := do
  let sym := cb.sym
  unless plainC sym do throw s!"leaner: @[c_callback {sym}] `{cb.fn}`: `{sym}` cannot be a C function name (not an identifier, a C keyword, or lean_/hpl_)"
  let st := cb.state.map fun (t, sg) => cValTy t sg
  if let (some l, some (_, a)) := (cb.lib, cbBuf cb) then
    let (t, n) := l.params.getD l.buf ("", "")
    unless t == "void*" || t == s!"{cbElem a}*" do
      throw s!"leaner: @[c_callback {sym}] `{cb.fn}`: the buffer `{t} {n}` must be `void*` or `{cbElem a}*` (the Lean array's elements)"
  let obj : List C.Top := if !cbHasObj cb then [] else
    let mems := (st.map fun s => (nt s, "state")).toList ++ (if (cbBuf cb).isSome then [(.ptr .void, "buf")] else []) ++ cbPortMems cb
    let newPs : List (C.Ty × String) := (st.map fun s => (nt s, "state")).toList ++ (cbBuf cb).toList.filterMap fun (i, a) => match a with
      | .arr n .. | .sarr n .. => some (.size, s!"{cParam n i}_cap")
      | .val .. | .unit _ | .ref .. | .out .. | .str _ | .cell .. | .ring .. | .fn .. => none
    let sdef := C.Top.structDef s!"hpl_cb_{sym}" (mems.map (·.1)) (mems.map (·.2))
    let ports := (cbPortFns cb false).map .item
    if let some l := cb.lib then
      cFnDef (libSig l) ++ [sdef, .ext (.ptr (cbT cb)) s!"hpl_cbs_{sym}", .item (.proto plainL .u8 s!"{sym}_new" newPs),
        .item (.proto plainL .void s!"{sym}_free" []), .item (.proto plainL (nt (cFnTy (libSig l))) s!"{sym}_fn" [])] ++ ports
    else
      [sdef, .item (.proto plainL (.ptr (cbT cb)) s!"{sym}_new" newPs), .item (.proto plainL .void s!"{sym}_free" [(.ptr (cbT cb), "cb")])] ++ ports
  let proto : C.Item := .proto plainL (cbRet cb) sym (cbParams cb)
  let tok := s!"hpl_sig_{sym}_{CText.hex (hash (String.join (obj.map (·.print)) ++ line proto)).toNat}"
  return ([C.Top.guarded (.cb sym) ((if (cbPorts cb).isEmpty then [] else [.include "stdatomic.h"]) ++ obj ++ [.item proto] ++
    tokTops s!"hpl_ref_sig_{sym}" tok)], tok)

private def cbCall (cb : Callback) (lean : Nat → Bool) (bor : List Bool) : List (C.Expr × Option Ty) × List C.Stmt × List C.Stmt := Id.run do
  let mut out : List (C.Expr × Option Ty) := []
  let mut pre : List C.Stmt := []
  let mut post : List C.Stmt := []
  let mut vis := (cb.state.map fun (t, _) => (CArg.val "state" t false, true)).toList ++ cb.args.map (·, false)
  let toLean (k : Nat) (t : Ty) : Option Ty := if lean k then some (Boundary.Site.callback.lay t) |>.filter (· != t) else none
  for (p, k) in cb.lps.zipIdx do
    let b := bor.getD k false
    if p.erased then out := out ++ [(cl "lean_box" [nm 0], some .obj)]; continue
    let (a, isSt) :: rest := vis | out := out ++ [(cl "lean_box" [nm 0], none)]; continue
    vis := rest
    let bk := s!"hpl_b{k}"
    match a with
    | .val n t _ =>
      let x : C.Expr := if isSt then .arrow (vr "hpl_c") "state" else vr (cParam n (cb.args.idxOf a))
      if let some lt := toLean k t then
        let (ss, e) := Conv.image .box .copy t x
        pre := pre ++ ss ++ [.decl .obj bk e]
        if b then post := post ++ [decS (vr bk)]
        out := out ++ [(vr bk, some lt)]
      else out := out ++ [(x, some t)]
    | .arr _ et _ _ =>
      if let some lt := toLean k (.arr et) then
        let (ss, e) := Conv.image .box .copy (.arr et) (vr "hpl_a")
        pre := pre ++ ss ++ [.decl .obj "hpl_la" e]
        post := post ++ (if b then [decS (vr "hpl_la")] else []) ++ [decS (vr "hpl_a")]
        out := out ++ [(vr "hpl_la", some lt)]
      else
        if b then post := post ++ [decS (vr "hpl_a")]
        out := out ++ [(vr "hpl_a", some (.arr et))]
    | .sarr .. =>
      if b then post := post ++ [decS (vr "hpl_a")]
      out := out ++ [(vr "hpl_a", some .obj)]
    | .cell _ t _ => out := out ++ [(vr s!"hpl_p{cb.args.idxOf a}", some t)]
    | .ring n et _ _ =>
      let x : C.Expr := .cast .obj (.arrow (vr "hpl_c") s!"p_{n}_arr")
      if let some lt := toLean k (.arr et) then
        let (ss, e) := Conv.image .box .copy (.arr et) x
        pre := pre ++ ss ++ [.decl .obj bk e]
        if b then post := post ++ [decS (vr bk)]
        out := out ++ [(vr bk, some lt)]
      else
        if !b then pre := pre ++ [.call none (.fx .inc) [x]]
        out := out ++ [(x, some (.arr et))]
    | .unit _ | .ref .. | .out .. | .str _ | .fn .. => out := out ++ [(cl "lean_box" [nm 0], some .obj)]
  return (out, pre, post)

private def unboxForeign (t : Ty) (src : C.Expr) (dst : String) : List C.Stmt := Id.run do
  if let .struct _ r := t then
    unless r.params.isEmpty do
      return .decl (cTyC t) dst (.braces [nm 0]) :: (ImagePlan.foreignMembers r).flatMap fun f =>
        Conv.leanGet f .copy src (.member (vr dst) (member t f.native))
  let (ss, e) := Conv.image .unbox .copy t src
  return ss ++ [.decl (cTyC t) dst e]

private def cbBody (cb : Callback) (call : C.Expr) (rt : Ty) (pre post : List C.Stmt) (fresh : Bool := false) : List C.Stmt :=
  let c := vr "hpl_c"
  let obj : List C.Stmt := if cb.lib.isSome then [.decl (.ptr (cbT cb)) "hpl_c" (cl "__atomic_load_n" [.addr (vr s!"hpl_cbs_{cb.sym}"), vr "__ATOMIC_ACQUIRE"])]
    else if cbHasObj cb then [.decl (.ptr (cbT cb)) "hpl_c" (.cast (.ptr (cbT cb)) (vr "hpl_cb"))] else []
  let lr := Boundary.Site.callback.lay cb.rty
  let conv := rt == lr && lr != cb.rty
  let callR : List C.Stmt := if conv then
      [.decl .obj "hpl_lr" call] ++ unboxForeign cb.rty (vr "hpl_lr") "hpl_r" ++ [decS (vr "hpl_lr")]
    else [.decl (cTyC rt) "hpl_r" call]
  let st : List C.Stmt := if cb.state.isSome then [.set (.arrow c "state") (.member (vr "hpl_r") (member cb.rty 0))] else []
  let rest : C.Expr := if cb.state.isSome then .member (vr "hpl_r") (member cb.rty 1) else vr "hpl_r"
  match cbBuf cb with
  | some (i, a) =>
    let n := match a with | .arr n .. | .sarr n .. => cParam n i | .val .. | .unit _ | .ref .. | .out .. | .str _ | .cell .. | .ring .. | .fn .. => "?"
    let el := cbElem a
    let nE := vr n
    let lenE := vr s!"{n}_len"
    let bytes (k : C.Expr) : C.Expr := .bin .mul k (.sizeof el)
    let o := vr "hpl_o"
    let m := vr "hpl_m"
    let keep : List C.Stmt := if !conv && !fresh then [] else
      [.when (.bin .lt (cl "lean_sarray_capacity" [o]) (vr "hpl_cap")) (.block [
        .decl .obj "hpl_n" (cl "lean_alloc_sarray" [.sizeof el, m, vr "hpl_cap"]),
        callS "memcpy" [cl "lean_sarray_cptr" [vr "hpl_n"], cl "lean_sarray_cptr" [o], bytes m],
        decS o, .assign "hpl_o" (vr "hpl_n")])]
    let (pro, refuse, done) : List C.Stmt × C.Stmt × List C.Stmt := match cb.lib with
      | some l =>
        let zero : List C.Stmt := [callS "memset" [nE, nm 0, bytes lenE], .retVoid]
        ([.decl (.ptr (nt el)) n (.cast (.ptr (nt el)) (vr s!"hpl_l{l.buf}")),
          .decl .size s!"{n}_len" (.bin .mul (.cast .size (vr s!"hpl_l{l.count}")) (nm l.factor)),
          .when (.not c) (.block zero)],
         .block zero,
         [.when (.bin .lt m lenE) (callS "memset" [.bin .add nE m, nm 0, bytes (.paren (.bin .sub lenE m))])])
      | none => ([], .ret (nm 1), [.ret (.cond (.bin .eq m lenE) (nm 0) (nm 2))])
    obj ++ pro ++
      [.decl .obj "hpl_a" (.cast .obj (.arrow c "buf")), .decl .size "hpl_cap" (cl "lean_sarray_capacity" [vr "hpl_a"]),
       .when (.bin .gt lenE (vr "hpl_cap")) refuse,
       .set (.arrow (cl "lean_to_sarray" [vr "hpl_a"]) "m_size") lenE,
       callS "memcpy" [cl "lean_sarray_cptr" [vr "hpl_a"], nE, bytes lenE]] ++
      cbPortsPre cb ++ pre ++ callR ++ post ++ st ++
      [.decl .obj "hpl_o" rest, .decl .size "hpl_m" (cl "lean_sarray_size" [o])] ++ keep ++
      [.set (.arrow c "buf") o, callS "memcpy" [nE, cl "lean_sarray_cptr" [o], bytes (.paren (.cond (.bin .lt m lenE) m lenE))]] ++ done
  | none =>
    let ret : List C.Stmt := match cb.ret with
      | .val .. => [.ret rest]
      | _ => if rt.holds && !cb.state.isSome then [decS (vr "hpl_r")] else []
    obj ++ cbPortsPre cb ++ pre ++ callR ++ post ++ st ++ ret

private def sameC : Ty → Ty → Bool
  | .struct _ { fields := fs, .. }, .struct _ { fields := gs, .. } => fs.length == gs.length && (fs.zip gs).all fun pa => sameC pa.1.2 pa.2.2
  | .arr a, .arr b => sameC a b
  | a, b => catchall% a == b

def cbTramp (lay : Gear.Layout.Data) (decls : List Decl) (symOf : Name → Except String String) (cb : Callback) (exports : List (Name × String) := []) : Except String C.Item := do
  let bad {α} (m : String) : Except String α := throw s!"leaner: @[c_callback {cb.sym}] `{cb.fn}`: {m}"
  let w := (decls.find? fun d => d.madeAs .hpl == some cb.fn && d.internal).orElse fun _ => decls.find? (·.name == cb.fn)
  let some w := w | bad "not compiled by hpl (internal error: it is a root)"
  let (as, pre, post) := cbCall cb (fun k => (w.formals[k]?.map (·.tl.lay)) == some .obj) (w.formals.map (·.borrowed))
  unless as.length == w.params.length do bad s!"hpl's code for it has {w.params.length} parameters, its Lean ABI {as.length}; report it"
  for ((_, t?), (_, t, i)) in as.zip (w.params.zipIdx.map fun ((x, t), i) => (x, t.lay, i)) do
    unless t? == some t do bad s!"hpl compiled parameter {i} as {t.show}, C passes {(t?.map (·.show)).getD "?"}; report it"
  unless sameC w.ret.lay cb.rty || w.ret.lay == Boundary.Site.callback.lay cb.rty do bad s!"hpl compiled the result as {w.ret.lay.show}, C takes {cb.rty.show}; report it"
  if w.nonblocking && (!pre.isEmpty || w.ret.lay == .obj && cb.rty != .obj) then
    bad "it is `@[nonblocking]`, but hpl's code for it takes an argument or returns its result in Lean's layout, so the C entry would allocate; pass and return values whose layout hpl decides (records, arrays of records), or remove `@[nonblocking]`"
  let wsym ← if let some s := exports.lookup w.name then pure s else if w.internal then pure ("hpl_" ++ (← symOf cb.fn)) else symOf cb.fn
  if w.formals.any (fun p => p.assumed && p.borrowed) then bad "a `unique` parameter of hpl's code for it is borrowed; report it"
  let entry := (exports.lookup w.name).isSome
  let as := if entry then as else (as.zip w.formals).map fun ((a, t), p) =>
    let ensured := cl (ArrOp.ensureSym lay p.tl.lay) [a]
    (match p.acomps with
     | some cmps => cmps.zipIdx.foldl (fun s (c, i) => if c then cl "hpl_ensure_comp" [s, nm i] else s) ensured
     | none => if p.assumed then ensured else a, t)
  let wsym := if !w.hasAssumptions || entry then wsym else wsym ++ "___hpl_u"
  return fnI plainL (cbRet cb) cb.sym (cbParams cb (defn := true)) (cbBody cb (cl wsym (as.map (·.1))) w.ret.lay pre post (fresh := !w.nonblocking))

def cbImpl (lsym : String) (cb : Callback) : List C.Item :=
  let st := cb.state.map fun (t, sg) => cValTy t sg
  let buf := cbBuf cb
  let elSz : C.Expr := match buf with | some (_, a) => .sizeof (cbElem a) | none => nm 1
  let newPs : List (C.Ty × String) := (st.map fun s => (nt s, "state")).toList ++ (buf.map fun _ => (C.Ty.size, "cap")).toList
  let c := vr "c"
  let cbP : C.Ty := .ptr (cbT cb)
  let rings (f : String → String → Nat → C.Stmt) : List C.Stmt := (cbPorts cb).filterMap fun
    | (.ring n t sg cap, _) => some (f n (cValTy t sg) cap)
    | _ => none
  let fill : List C.Stmt := (if st.isSome then [.set (.arrow c "state") (vr "state")] else []) ++
    (if buf.isSome then [.set (.arrow c "buf") (cl "lean_alloc_sarray" [elSz, nm 0, vr "cap"])] else []) ++
    rings fun n el cap => .set (.arrow c s!"p_{n}_arr") (cl "lean_alloc_sarray" [.sizeof el, nm 0, nm cap])
  let drop : List C.Stmt := (if buf.isSome then [decS (.cast .obj (.arrow c "buf"))] else []) ++
    rings fun n _ _ => decS (.cast .obj (.arrow c s!"p_{n}_arr"))
  let alloc : C.Stmt := .decl cbP "c" (.cast cbP (cl "calloc" [nm 1, .sizeof "*c"]))
  let mk : List C.Item := if !cbHasObj cb then [] else if let some l := cb.lib then
    let cbs := vr s!"hpl_cbs_{cb.sym}"
    [.global plainL cbP s!"hpl_cbs_{cb.sym}" none,
     fnI plainL .u8 s!"{cb.sym}_new" newPs ([.when (cl "__atomic_load_n" [.addr cbs, vr "__ATOMIC_ACQUIRE"]) (.ret (nm 0)), alloc, .when (.not c) (.ret (nm 0))] ++
       fill ++ [callS "__atomic_store_n" [.addr cbs, c, vr "__ATOMIC_RELEASE"], .ret (nm 1)]),
     fnI plainL .void s!"{cb.sym}_free" [] ([.decl cbP "c" (cl "__atomic_exchange_n" [.addr cbs, .cast cbP (nm 0), vr "__ATOMIC_ACQ_REL"]), .when (.not c) .retVoid] ++
       drop ++ [callS "free" [c]]),
     fnI plainL (nt (cFnTy (libSig l))) s!"{cb.sym}_fn" [] [.ret (.addr (vr cb.sym))]] ++ cbPortFns cb true
  else
    [fnI plainL cbP s!"{cb.sym}_new" newPs ([alloc, .when (.not c) (.ret (nm 0))] ++ fill ++ [.ret c]),
     fnI plainL .void s!"{cb.sym}_free" [(cbP, "c")] ([.when (.not c) .retVoid] ++ drop ++ [callS "free" [c]])] ++ cbPortFns cb true
  let (as, pre, post) := cbCall cb (fun _ => true) (cb.lps.map (·.borrow))
  mk ++ [fnI { scope := .plain, attrs := [.weak] } (cbRet cb) cb.sym (cbParams cb (defn := true)) (cbBody cb (cl lsym (as.map (·.1))) cb.lret pre post)]

def cbTys (cb : Callback) : List Ty :=
  (cb.state.map (·.1)).toList ++ (cb.args.filterMap fun | .val _ t _ | .cell _ t _ => some t | .arr _ t _ _ | .ring _ t _ _ => some (.arr t) | .sarr .. | .unit _ | .ref .. | .out .. | .str _ | .fn .. => none) ++ [cb.rty]

def cInterop (lay : Gear.Layout.Data) (cs : List Ty) (ffis : List ExtFn) (cbs : List Callback := []) : Except String (List C.Top) := do
  if cs.isEmpty && ffis.isEmpty && cbs.isEmpty then return []
  let ss ← (← cOrder cs).mapM fun (t, a) => cStructDef lay t a
  let fs ← ffis.mapM cffiProto
  let mut protos : Std.HashMap String (Name × String) := {}
  for (e, _, tok) in (ffis.zip fs).mergeSort (fun a b => a.1.name.lt b.1.name) do
    let .cffi sym .. := e.kind | throw s!"leaner: internal: `{e.name}` is not @[c_ffi]"
    if let some (name, prev) := protos[sym]? then
      if prev != tok then
        throw s!"leaner: @[c_ffi {sym}]: `{name}` and `{e.name}` give the C function `{sym}` two prototypes; make their C parameters and results equal (CRef, COut and UnsafePtr parameters are all void*, whatever they point at)"
    else
      protos := protos.insert sym (e.name, tok)
  let vty (a : CArg) : Option String := match a with | .val _ t sg => some (cValTy t sg) | .fn _ sig => some (cFnTy sig) | _ => catchall% none
  for cb in cbs do
    let some l := cb.lib | continue
    let st := cb.state.map fun (t, sg) => cValTy t sg
    let sig := libSig l
    let want : List (String × List String × String × String) :=
      [(s!"{cb.sym}_new", st.toList ++ ["size_t"], "uint8_t", s!"({(cb.state.map fun _ => "state : S) (").getD ""}cap : USize) : IO Bool"),
       (s!"{cb.sym}_free", [], "void", "(u : Unit) : IO Unit"),
       (s!"{cb.sym}_fn", [], cFnTy sig, s!"(u : Unit) : IO (Leaner.CFn \"{cFnKey sig}\")")]
    for e in ffis do
      let .cffi fsym _ args ret _ := e.kind | continue
      let some (_, ps, r, lean) := want.find? (·.1 == fsym) | continue
      let got := args.filterMap fun a => if a matches .unit _ then none else some (vty a)
      let gr := match ret.fnSig?, ret.cval? with | some g, _ => cFnTy g | _, some (t, sg) => cValTy t sg | _, none => "void"
      unless got == ps.map some && gr == r do
        throw s!"leaner: @[c_ffi {fsym}] `{e.name}`: hpl defines `{fsym}` for @[c_callback {cb.sym}] as `{r} {fsym}({if ps.isEmpty then "void" else ", ".intercalate ps})`; declare it `{lean}`{if st.isSome then " with S the state's type" else ""}"
  let bs ← cbs.mapM (cbProto)
  let sigs := dedup (ffis.foldl (fun acc e => match e.kind with
    | .cffi _ _ args ret _ => acc ++ (args.filterMap fun | .fn _ g => some g | _ => none) ++ ret.fnSig?.toList
    | _ => acc) [])
  let fnDefs := ((dedup (sigs.map cFnKey)).filterMap fun k => sigs.find? (cFnKey · == k) |>.map cFnDef).flatten
  let label : List C.Top := if ffis.isEmpty then [] else
    [.ifs [(.not (.defined (.fnMacro .sym)), [
      .fnMacro .stringify (.stringify "p"), .fnMacro .expand (.expr (C.FnMacro.stringify.call [.var "p"])),
      .fnMacro .sym (.concat [C.FnMacro.expand.call [.var "__USER_LABEL_PREFIX__"], .var "s"])])] []]
  return [.include "stddef.h", .include "stdint.h"] ++ label ++ ss.flatten ++ fnDefs ++ (fs.map (·.1)).eraseDups.flatten ++ (bs.map (·.1)).flatten

def cffiHelper (ffis : List ExtFn) (e : ExtFn) : Option C.Item :=
  match e.kind with
  | .cffi sym _ args ret noLen =>
    let hty (a : CArg) : C.Ty := match a with | .val _ t _ | .ref _ t _ | .out _ t _ => cTyC t | .fn .. => .size | .arr .. | .sarr .. | .unit _ | .str _ | .cell .. | .ring .. => .obj
    let ai (i : Nat) : C.Expr := vr s!"a{i}"
    let ps := args.zipIdx.map fun (a, i) => (hty a, s!"a{i}")
    let cargs : List C.Expr := args.zipIdx.flatMap fun (a, i) => match a with
      | .val .. => [ai i]
      | .arr _ _ _ c | .sarr _ _ c => if noLen.contains i then [.cast (.ptr (cq c .void)) (cl "lean_sarray_cptr" [ai i])] else match a with
        | .arr _ t sg _ => [.cast (.ptr (cq c (nt (cValTy t sg)))) (cl "lean_sarray_cptr" [ai i]), cl "lean_sarray_size" [ai i]]
        | _ => [.cast (.ptr (cq c (nt (cTy (match a with | .sarr _ t _ => t | _ => .u8))))) (cl "lean_sarray_cptr" [ai i]), cl "lean_sarray_size" [ai i]]
      | .ref .. => [.cast (.ptr (.const .void)) (.addr (ai i))]
      | .out .. => [.cast (.ptr .void) (.addr (ai i))]
      | .str _ => [cl "lean_string_cstr" [ai i]]
      | .fn _ sig => [.cast (nt (cFnTy sig)) (ai i)]
      | .unit _ | .cell .. | .ring .. => []
    let tgt : Option CArg := args[match ret with | .inplace i => i | _ => 0]?
    let pre : List C.Stmt := match ret, tgt with
      | .inplace i, some (.arr _ t _ _) => [.assign s!"a{i}" (cl s!"{tyName (.arr t)}_excl" [ai i])]
      | .inplace i, some (.sarr ..) => [.assign s!"a{i}" (cl "lean_sarray_ensure_exclusive" [ai i])]
      | .unit, _ | .val .., _ | .inplace _, .none | .inplace _, .some (.val ..) | .inplace _, .some (.unit _) | .inplace _, .some (.ref ..) | .inplace _, .some (.out ..) | .inplace _, .some (.str _) | .inplace _, .some (.cell ..) | .inplace _, .some (.ring ..) | .inplace _, .some (.fn ..) | .io _, _ | .outs .., _ | .fn _, _ => []
    let callE : C.Expr := if ret.fnSig?.isSome then .cast .size (cl s!"hpl_cf_{sym}" cargs) else cl s!"hpl_cf_{sym}" cargs
    let eps := e.params.filter (!·.erased)
    let decs : List C.Stmt := (args.zip eps).zipIdx.filterMap fun ((a, p), i) => match a with
      | .arr .. | .sarr .. | .str _ => if p.borrow || ret == .inplace i then none else some (decS (ai i))
      | .val .. | .unit _ | .ref .. | .out .. | .cell .. | .ring .. | .fn .. => none
    let io := ret matches .io _
    let core := match ret with | .io r => r | r => r
    let comps : List (Ty × String) := match core with
      | .val t _ => [(t, "r")]
      | .fn _ => [(.usize, "r")]
      | .outs r os => (r.map fun (t, _) => (t, "r")).toList ++ os.map fun (i, t, _) => (t, s!"a{i}")
      | .unit | .inplace _ | .io _ => []
    let callS' : C.Stmt := match core.cval? with | some (t, _) => .decl (cTyC t) "r" callE | none => .expr callE
    let (rt, (rpre, res)) : C.Ty × List C.Stmt × C.Expr := match core, comps with
      | .inplace i, _ => (.obj, [], ai i)
      | _, [] => (.obj, [], cl "lean_box" [nm 0])
      | _, [(t, v)] => if io then (.obj, Conv.image .box .copy t (vr v)) else (cTyC t, [], vr v)
      | _, c :: cs =>
        let l := (c :: cs).getLast!
        (.obj, (c :: cs).dropLast.foldr (fun (t, v) (ss, acc) => let (s2, b) := Conv.image .box .copy t (vr v); (s2 ++ ss, cl "hpl_ffi_pair" [b, acc])) (Conv.image .box .copy l.1 (vr l.2)))
    let res := if io then cl "lean_io_result_mk_ok" [res] else res
    some (fnI { scope := .static, inl := .hint } rt (ffiHelperName ffis e) ps (pre ++ [callS'] ++ decs ++ rpre ++ [.ret res]))
  | _ => none

def cffiGlue (ffis : List ExtFn) (e : ExtFn) : Option C.Item :=
  match e.kind with
  | .cffi _ glue args ret _ =>
    let ps := e.params.filter (!·.erased)
    let xi (i : Nat) : C.Expr := vr s!"x{i}"
    let lps := ps.zipIdx.map fun (p, i) => (cTyC0 p.ty, s!"x{i}")
    let conv : List C.Stmt := (args.zip ps).zipIdx.flatMap fun ((a, p), i) => match a with
      | .val _ t@(.struct ..) _ | .ref _ t@(.struct ..) _ | .out _ t@(.struct ..) _ =>
        unboxForeign t (xi i) s!"a{i}" ++ (if p.borrow then [] else [decS (xi i)])
      | .val _ t _ | .ref _ t _ | .out _ t _ => [.decl (cTyC0 t) s!"a{i}" (xi i)]
      | .fn .. => [.decl .size s!"a{i}" (xi i)]
      | .arr _ t _ _ => unboxForeign (.arr t) (xi i) s!"a{i}" ++ (if p.borrow then [] else [decS (xi i)])
      | .sarr .. | .str _ | .unit _ => [.decl .obj s!"a{i}" (xi i)]
      | .cell .. | .ring .. => []
    let call := cl (ffiHelperName ffis e) (args.zipIdx.map fun (_, i) => vr s!"a{i}")
    let decs : List C.Stmt := (args.zip ps).zipIdx.filterMap fun ((a, p), i) => match a with
      | .arr .. => if p.borrow then some (decS (vr s!"a{i}")) else none
      | _ => none
    let tgt : Option CArg := args[match ret with | .inplace i => i | _ => 0]?
    let body : List C.Stmt := match ret, tgt with
      | .inplace _, some (.arr _ t _ _) =>
        [.decl .obj "r" call] ++ decs ++ [.decl .obj "o" (cl (Conv.entry (.arr t) .box .copy) [vr "r"]), decS (vr "r"), .ret (vr "o")]
      | _, _ => match ret.single? with
        | some t@(.struct ..) => [.decl (cTyC t) "r" call] ++ decs ++ [.ret (cl (Conv.entry t .box .copy) [vr "r"])]
        | some t => [.decl (cTyC t) "r" call] ++ decs ++ [.ret (vr "r")]
        | none => [.decl .obj "r" call] ++ decs ++ [.ret (vr "r")]
    some (fnI { scope := .leanExport } (cTyC0 e.ret) glue lps (conv ++ body))
  | _ => none

def cffiTys (e : ExtFn) : List Ty :=
  match e.kind with
  | .cffi _ _ args ret _ =>
    let rec rts : CRet → List Ty
      | .val t _ => [t]
      | .io r => rts r
      | .outs r os => (r.map (·.1)).toList ++ os.map (·.2.1)
      | .unit | .inplace _ | .fn _ => []
    (args.filterMap fun | .val _ t _ | .ref _ t _ | .out _ t _ => some t | .arr _ t _ _ => some (.arr t) | .sarr .. | .unit _ | .str _ | .cell .. | .ring .. | .fn .. => none) ++ rts ret
  | _ => []

end Hpl.EmitC
