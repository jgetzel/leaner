module

public import Hpl.Spec.C
import Hpl.Base.Bignum
import Hpl.Front.PrimSym
public import Hpl.Back.C
import Hpl.Back.CCodec
import Hpl.Back.RtGlue
import Gear.Cache
import Hpl.Pass.Report
import Hpl.Pass.ParCand
import Hpl.Front.Fresh
import Hpl.Front.CodeKit
import Hpl.Front.Par
import Hpl.Pass.DeclFacts
public import Hpl.Back.EmitC.View
public import Hpl.Back.EmitC.Chunks
import Hpl.Back.EmitC.Decl
import Hpl.Back.EmitC.Interop
import Hpl.Back.EmitC.CType
import Hpl.Back.EmitC.Facts
import Hpl.Back.EmitC.Prelude
import Hpl.Back.EmitC.Names
import Hpl.Back.EmitC.ArrOp
open Gear

public section

open Lean

namespace Hpl.EmitC
open Gen

private def cIdent (n : Name) : Option String :=
  if n.hasMacroScopes || n.isInternal || n.isAnonymous then none else
  let t := CText.asIdent n.toString
  if t.isEmpty || t.front.isDigit then none else some t

private def debugNames (d : Decl) : List (String × String) :=
  let ps := d.params.map (·.1)
  let cand := d.names.filterMap fun (x, n) => (cIdent n).map fun t =>
    (x, if ps.contains x && !cKeywords.contains t && !(t.startsWith "x_" || CText.isLeanSym t) then t else s!"{t}_{x}")
  let used := cand.map (·.2) ++ d.params.map (fun (x, _) => v x)
  cand.filterMap fun (x, t) => if (used.filter (· == t)).length == 1 then some (v x, t) else none

private def debugged (csym : String) (d : Decl) (pos : String) (o : C.DeclOut) : C.DeclOut :=
  let σ := Std.HashMap.ofList (debugNames d)
  let src := match pos.splitOn ":" with
    | [f, l] => l.toNat?.map (f, ·)
    | _ => none
  let lined (i : C.Item) : C.Item := match i.alpha σ with
    | .fn f => .fn { f with src }
    | i => i
  { o with items := o.items.map lined, debug := some (csym, pos) }

private def jobTy (tys : List C.Ty) (xs : List Var) (r : C.Ty) : C.Ty :=
  .agg ([.size, .size, .size, .size] ++ tys ++ [r]) (["run", "state", "prev", "next"] ++ xs.map (s!"a{·}") ++ ["r"])

private def jobRun (job run f : String) (xs : List Var) : C.Item :=
  let jt : C.Ty := .named job
  let body : List C.Stmt := [.decl (.ptr jt) "p" (.cast (.ptr jt) (.var "j")), .set (.arrow (.var "p") "r") (.call (.var f) (xs.map fun x => .arrow (.var "p") s!"a{x}"))]
  .fn { link := { scope := .static }, ret := .void, sym := run, params := [(.size, "j")], locals := [], body }

private def parDriver (p : Program) : M (List C.Top) := do
  let d := (← read).cur
  let fail {α} (why : String) : M α := throw s!"leaner: cannot compile the parallel call of `{d.name}`: {why}"
  let (xa, xl, xh) ← match (← read).input.facts.par with
    | some (.drv a l h) => pure (a, l, h)
    | some (.refused why) => fail why
    | none => fail "it is not a parallel call (internal)"
  let lay (x : Var) : Ty := ((d.params.lookup x).map (·.lay)).getD .obj
  let some a := d.params.lookup xa | fail "missing parallel array parameter"
  unless (← read).callees.contains Rt.Group.par.key do
    fail s!"the fork/join scheduler ({Rt.Group.par.ns}) is not in the program: hpl's own build has no HplRt, or -Z disable=rtlib"
  let f ← callSym d.name
  let k ← sym d.name
  let tys ← d.params.mapM fun (_, t) => ctC t.lay
  let job := s!"hpl_job_{k}"
  let jt : C.Ty := .named job
  let run := s!"hpl_run_{k}"
  let vr := C.Expr.var
  let call (g : String) (as : List C.Expr) : C.Expr := .call (.var g) as
  let vx (x : Var) : C.Expr := .var (v x)
  let xs := d.params.map fun (x, _) => vx x
  let toSz (x : Var) : C.Expr := if lay x == .obj then call "lean_unbox" [vx x] else vx x
  let ofSz (e : C.Expr) (x : Var) : C.Expr := if lay x == .obj then call "lean_box" [e] else e
  let width := if Par.kind? d == some .rows then d.formals[d.formals.length - 3]?.map (·.x) else none
  let scal : List C.Stmt := match (([xl, xh] ++ width.toList).filter (lay · == .obj)).map fun x => call "lean_is_scalar" [vx x] with
    | [] => []
    | c :: cs => [.when (.not (.paren (cs.foldl (.bin .land) c))) (.ret (call f xs))]
  let others := d.formals.filter fun p => p.tl.lay.isObj && p.x != xa && p.x != xl && p.x != xh
  let marks := others.filter (·.tl.facts.nat) |>.map fun p => C.Stmt.when (.not (call "lean_is_scalar" [vx p.x])) (.expr (call "lean_mark_mt" [vx p.x]))
  let incs := others.filter (!·.borrowed) |>.map fun p => C.Stmt.expr (call "lean_inc_n" [vx p.x, .bin .sub (vr "T") (litN 1)])
  let jobArgs := d.params.map fun (x, _) => if x == xl then ofSz (vr "at") x else if x == xh then ofSz (vr "e") x else vx x
  let tLoop (init c : C.Expr) (step : C.BinOp) (body : C.Stmt) : C.Stmt :=
    .forLoop [.decl .size "t" init] c [.assign "t" (.bin step (vr "t") (litN 1))] body
  let js (e : C.Expr) : C.Expr := .index (vr "js") e
  let ref (e : C.Expr) : C.Expr := .cast .size (.addr (js e))
  let hl := C.Expr.paren (.bin .sub (vr "h") (vr "l"))
  let work := ParCand.iterationQuarterNs p d
  let target := ParCand.chunkQuarterNs
  let grain := match width with
    | none => litN ((target + work - 1) / work)
    | some w =>
      let units := C.Expr.paren (.bin .add (litN work) (.bin .mul (litN 2) (toSz w)))
      C.Expr.cond (.bin .ge (toSz w) (litN target)) (litN 1) (.bin .add (litN 1) (.bin .div (litN (target - 1)) units))
  let body : List C.Stmt := scal ++ [
    .decl .size "l" (toSz xl), .decl .size "h" (toSz xh),
    .when (.bin .le (vr "h") (vr "l")) (.ret (call f xs)),
    .decl .size "grain" grain,
    .when (.bin .lt hl (.bin .mul (litN 2) (vr "grain"))) (.ret (call f xs)),
    .decl .size "T" (call "hpl_par_threads" []),
    .when (.bin .lt (vr "T") (litN 2)) (.ret (call f xs)),
    .decl .size "chunks" (.bin .div hl (vr "grain")),
    .when (.bin .gt (vr "T") (vr "chunks")) (.assign "T" (vr "chunks")),
    .when (.bin .gt (vr "T") (litN 64)) (.assign "T" (litN 64)),
    .assign (v xa) (call (ArrOp.ensureSym (← read).layout a.lay) [vx xa])] ++ marks ++ incs ++ [
    .decl .size "q" (.bin .div hl (vr "T")), .decl .size "rm" (.bin .mod hl (vr "T")), .decl .size "at" (vr "l"),
    tLoop (litN 0) (.bin .lt (vr "t") (vr "T")) .add (.block [
      .decl .size "e" (.bin .add (.bin .add (vr "at") (vr "q")) (.paren (.bin .lt (vr "t") (vr "rm")))),
      .set (js (vr "t")) (.cast jt (.braces ([.cast .size (vr run), litN 0, litN 0, litN 0] ++ jobArgs ++ [litN 0]))),
      .assign "at" (vr "e")]),
    tLoop (litN 1) (.bin .lt (vr "t") (vr "T")) .add (.expr (call Rt.Row.parFork.name [ref (vr "t")])),
    .expr (call run [ref (litN 0)]),
    tLoop (.bin .sub (vr "T") (litN 1)) (.bin .ge (vr "t") (litN 1)) .sub (.expr (call Rt.Row.parJoin.name [ref (vr "t")])),
    tLoop (litN 0) (.bin .lt (vr "t") (vr "T")) .add
      (.when (.bin .ne (.member (js (vr "t")) "r") (vx xa)) (.expr (call "lean_internal_panic" [.str "hpl: a parallel chunk did not update its array in place"]))),
    .ret (vx xa)]
  let params : List (C.Ty × String) := (tys.zip d.params).map fun (t, (x, _)) => (t, v x)
  let ret ← ctC d.ret.lay
  return [.typedef (jobTy tys (d.params.map (·.1)) .obj) job, .item (jobRun job run f (d.params.map (·.1))),
    .item (.fn { link := { scope := .static }, ret, sym := s!"hpl_par_{k}", params, locals := [(.arrN jt 64, "js")], body })]

private def joinItems : M (List C.Top) := do
  let d := (← read).cur
  let fail {α} (why : String) : M α := throw s!"leaner: cannot compile the join `{d.name}`: {why}"
  unless (← read).callees.contains Rt.Group.par.key do
    fail s!"the fork/join scheduler ({Rt.Group.par.ns}) is not in the program: hpl's own build has no HplRt, or -Z disable=rtlib"
  let some (.drv j0 r0 j1 _ _) := (← read).input.facts.join | fail "it calls no jobs (internal)"
  let some jd := ((← read).named j0).head? | fail s!"no job `{j0}` (internal)"
  let k ← sym d.name
  let tys ← jd.params.mapM fun (_, t) => ctC t
  let f ← callSym j0
  let hd ← withReader (fun c => { c with drv := some (j0, r0, j1, k) }) (head d)
  let job := s!"hpl_jb_{k}"
  return [.typedef (jobTy tys (jd.params.map (·.1)) (← ctC jd.ret)) job, .item (jobRun job s!"hpl_jr_{k}" f (jd.params.map (·.1))),
    .item (.proto hd.link hd.ret hd.sym hd.params)]

private def itemsOf (n : Name) (st : St) : Except String (List C.Item) := do
  unless st.out.isEmpty do
    throw s!"leaner: internal: the C of `{n}` left {st.out.size} statement(s) outside a function (EmitC St.out)"
  return st.items.toList

structure FnCache where
  file : ByteArray := .empty
  ident : String := ""
  check : Bool := false

def fnOuter (ident : String) (s : Shared) : ByteArray := Codec.encode ("EmitC.View.6", ident, s)

def cacheEntries (c : FnCache) (outer : ByteArray) : Array (ByteArray × ByteArray) :=
  match Cache.hit? outer c.file with
  | some s => (Cache.items s).filterMap Cache.unpair
  | none => #[]

private def bnWrappers (p : Program) (syms : List (Name × String)) (sfx : String) : Except String (List C.Item) := do
  let mut out := #[]
  for (c, ret, ps, n) in Prim.bignum do
    let some d := p.decl? n | throw s!"leaner: internal: -Z bignum=lean: no `{n}` in the program (Hpl.Import.bnLib)"
    if d.formals.length != ps.length then
      throw s!"leaner: internal: -Z bignum=lean: `{n}` has {d.formals.length} parameters, lean.h's {c} {ps.length}"
    let xs := (List.range ps.length).map (s!"x{·}")
    let mut pre : Array C.Stmt := #[]
    let mut post : Array C.Stmt := #[]
    let mut args : Array C.Expr := #[]
    for (q, ct, x) in d.formals.zip (ps.zip xs) do
      let owns := q.tl.lay.isObj && !q.borrowed
      if ct == "char const*" then
        pre := pre.push (.decl .obj s!"s{x}" (.call (.var "lean_mk_string") [.var x]))
        if !owns then post := post.push (cst "hpl_dec" [.var s!"s{x}"])
        args := args.push (.var s!"s{x}")
      else if ct == "lean_obj_arg" then
        if !owns then post := post.push (cst "hpl_dec" [.var x])
        args := args.push (.var x)
      else
        if owns then pre := pre.push (cst "lean_inc" [.var x])
        args := args.push (.var x)
    let some s := syms.lookup n | throw s!"leaner: internal: -Z bignum=lean: no symbol for `{n}`"
    let rt : C.Ty := .named ret
    let params : List (C.Ty × String) := (ps.zip xs).map fun (t, x) => (C.Ty.named t, x)
    let body : List C.Stmt := pre.toList ++ [.decl rt "r" (.call (.var s) args.toList)] ++ post.toList ++ [.ret (.var "r")]
    out := out.push (.fn { link := { scope := .plain, attrs := [.noinline, .cold] }, ret := rt, sym := s!"hpl_bn_{c}_{sfx}", params, locals := [], body })
  return out.toList

private def joinBody (ctx : Ctx) : Except String St := do
  let d := ctx.cur
  let fa := ctx.input.facts
  let fail (why : String) : Except String St := .error s!"leaner: cannot compile the join `{d.name}`: {why}"
  match fa.join with
  | some (.drv j0 r0 j1 body bf) =>
    let facts := { fa with body := bf, join := none, io := none, slot := none }
    let formals := d.formals.map fun p => { p with assumed := false, acomps := none }
    let input ← DeclInput.of { d with body, formals, facts := some facts }
    let run : M Unit := do
      let k ← sym d.name
      withReader (fun c => { c with input, drv := some (j0, r0, j1, k), par := [], eager := false, slotOn := false, inout := false }) decl
    match run.run ctx |>.run {} with
    | .ok (_, st) => return st
    | .error e => fail (e.dropPrefix "leaner: ").toString
  | some (.refused e) => fail e
  | none => fail "it calls no jobs (internal)"

private def declProtos (hc : Ctx) : Except String (List C.Item) := do
  let d := hc.cur
  let exports := hc.exports
  let run {α} (m : M α) : Except String α := return (← m.run hc |>.run {}).1
  let proto (f : C.Fn) : C.Item := .proto f.link f.ret f.sym f.params
  let mut out := []
  if d.global.isSome then
    let h ← run (head d)
    out := out ++ [.global { scope := .extern } h.ret h.sym none]
    if !globalStatic d then out := out ++ [.proto { scope := if hc.split then .hidden else .static } h.ret s!"{h.sym}___init" []]
    return out
  if hc.declaresPlain d.name then out := out ++ [proto (← run (head d))]
  if let some bs := hc.boxed.lookup d.name then
    let n := d.formals.length + d.voids.length
    let scope : C.Scope := if d.internal && (exports.lookup d.name).isNone then (if hc.split then .hidden else .static) else .leanExport
    out := out ++ [.proto { scope } .obj bs (if n > maxClosureArgs then [(.ptr .obj, "")] else List.replicate n (.obj, ""))]
  if d.hasAssumptions then out := out ++ [proto (← run (head d true))]
  if argsEntry d && hc.declaresPlain d.name then
    let n ← run (sym d.name)
    out := out ++ [.proto { scope := if hc.split then .hidden else .static } .obj s!"{n}___args" [(.ptr .obj, "")]]
  if let some x := hc.ioParam then
    let n ← run (callSym d.name)
    out := out ++ [.proto { scope := .static } .void s!"{n}___io" (← run (Gen.ioParams d x "_io"))]
  return out

private structure Prepared extends Shared where
  adtTab : Std.HashMap Ty.Key AdtInfo

private def viewOut (s : Prepared) (w : View) : Except String C.DeclOut := do
  let d := w.input.decl
  let fa := w.input.facts
  let symTab := Std.HashMap.ofList w.syms
  let symOf (n : Name) : Except String String :=
    (symTab.get? n).getD (.error s!"leaner: internal: `{n}` is outside the view of `{d.name}` (EmitC.View)")
  let dc : DeclCtx := {
    input := w.input
    prof := w.prof.map fun p => (p.base, Std.HashMap.ofList p.sites)
    fnIdx := w.fnIdx, par := w.par, eager := w.eager, deferDec := w.deferDec, drain := w.drain, drainCalls := w.drainCalls }
  let ctx : Ctx := { s, dc, w.toPrimitiveView with
    symOf, split := s.split && !fa.objEntry, callees := Std.HashMap.ofList w.sigs
    exports := w.exports, boxed := w.boxed, passName := fun f => (w.passAs.lookup f).getD f }
  let (_, st) ← match decl.run ctx |>.run {} with
    | .ok r => pure r
    | .error e => throw s!"leaner: cannot compile `{d.name}`: {(e.dropPrefix "leaner: ").toString}"
  let out : C.DeclOut := { name := d.name, items := ← itemsOf d.name st, sites := st.site }
  if fa.objEntry then
    let (h, _) ← (head d).run ctx |>.run {}
    return { out with protos := [.proto h.link h.ret h.sym h.params], objEntry := true }
  let out ← match w.pos with
    | some pos => pure (debugged (← symOf d.name) d pos out)
    | none => pure out
  let out := { out with protos := ← declProtos ctx }
  if !w.join then return out
  match joinBody ctx with
  | .ok st => return { out with join := ← itemsOf d.name st }
  | .error e => return { out with refused := some e }

private def keepAbiOf (p : Program) : List Name :=
  p.callbacks.map (·.fn) ++ Prim.bignum.map (·.2.2.2) ++ Rt.abiRoots

private def dropPool? (p : Program) : Option Bool :=
  p.decls.findSome? fun d => d.body.find? fun
    | .let _ _ _ (.op (.drop (.free b)) _) _ => some b
    | .let _ _ _ (.op (.drop (.moveout w)) _) _ => some w.pool
    | _ => catchall% none

def sharedOf (p : Program) (opts : EmitOpts) (prof : Bool) (sp : Bool) : Shared :=
  { opts with keep := opts.keep && !prof, adts := p.adts, split := sp, poolGive := dropPool? p == some true, keepAbi := keepAbiOf p }

def entryCopyCheck (p : Program) (exports : List (Name × String)) : Except String Unit :=
  let components := p.paramComponents
  p.decls.forM fun d => do
    let wrapped := d.hasAssumptions && (!d.internal || (exports.lookup d.name).isSome || p.callbacks.any fun cb => cb.fn == d.name || (d.madeAs .hpl == some cb.fn))
    if wrapped then
      for q in d.formals do
        if q.assumed then
          let (x, t) := q.binder
          if t.lay.isObj && !t.copies then
            throw s!"leaner: internal error: the entry of `{d.name}` makes its parameter {x} exclusive, but the run time cannot copy values of its type {reprStr t.ty}"
          for (c, i) in (q.acomps.getD []).zipIdx do
            if c && !(components.get t).copiesAt i then
              throw s!"leaner: internal error: the entry of `{d.name}` makes component {i} of its parameter {x} exclusive, but the run time cannot copy values of its type {reprStr ((components.get t).compTys i)}"

private inductive DrainSite where
  | adapter | entry | variant
  deriving BEq

private structure Deferred where
  owner : String
  budget : Nat
  site : DrainSite

private def deferredEntries (decls : List Decl) (defer : List (String × Nat)) : Std.HashMap Name Deferred := Id.run do
  if defer.isEmpty then return {}
  let wrapped : NameSet := decls.foldl (fun s d => match d.madeAs .hpl with | some n => s.insert n | none => s) {}
  let mut entries : Std.HashMap Name Deferred := {}
  for d in decls do
    let owner? := defer.find? fun (n, _) => d.deferredBy n
    let some (owner, budget) := owner? | continue
    let site : DrainSite :=
      if d.name.toString == owner then (if wrapped.contains d.name then .adapter else .entry)
      else if (d.madeAs .hpl).any (·.toString == owner) then .entry
      else .variant
    entries := entries.insert d.name { owner, budget, site }
  return entries

private def drainCalls (entries : Std.HashMap Name Deferred) (d : Decl) : List (Name × Nat) :=
  if entries.isEmpty then [] else
  let charged := (entries[d.name]?.filter (·.site != .adapter)).map (·.owner)
  (d.body.callees.filterMap fun f => do
    let target ← entries[f]?
    guard (target.site == .variant && charged != some target.owner)
    return (f, target.budget)).eraseDups

private structure UnitInputs extends Prepared, PrimitiveView where
  backend : Backend
  callees : Callees
  par : List Name
  findings : Array (Decl × Bool × Array Report.Finding)

private def UnitInputs.of (backend : Backend) (ein : EmitIn) : Except String UnitInputs := do
  let p := backend.prog
  entryCopyCheck p ein.exports
  let shared := sharedOf p ein.opts ein.prof.isSome ein.sp
  let decls := backend.decls.map (·.input)
  let callees := calleeIndex shared decls
  return { shared, PrimitiveView.of callees.contains p.exts with
           adtTab := p.adtMap, backend, callees
           par := if ein.opts.parallel then DeclFacts.parCallees (decls.map fun i => (i.decl.name, i.facts)) ein.prof.isNone else []
           findings := if ein.prof.isSome then Report.findings p else #[] }

private def emitDecls (u : UnitInputs) (symOf : Name → Except String String) (ein : EmitIn) (fnCache : Option FnCache) :
    Except String (Array C.DeclOut × Array (ByteArray × ByteArray) × Nat × ByteArray × Nat) := do
  let p := u.backend.prog
  let { opts, prof, trace, dbg, defer, exports, boxed, .. } := ein
  let fc := if prof.isSome || trace.isSome then none else fnCache
  let outer := fnOuter ((fc.map (·.ident)).getD "") u.toShared
  let fileItems : Array (ByteArray × ByteArray) := match fc with
    | some c => cacheEntries c outer
    | none => #[]
  let tabFn : Std.HashMap UInt64 (ByteArray × ByteArray) := fileItems.foldl (fun m e => m.insert (hash e.1) e) {}
  let mut entries : Array (ByteArray × ByteArray) := #[]
  let mut hits := 0
  let mut base := 0
  let mut nf := 0
  let mut outs : Array C.DeclOut := #[]
  let papped := u.backend.decls.foldl (init := ({} : NameSet)) fun ns r =>
    let ns := r.paps.foldl (fun ns (f, _, _) => ns.insert f) ns
    r.input.decl.bakedClosures.foldl (fun ns (f, _, _) => ns.insert f) ns
  let boxed ← u.backend.decls.foldlM (init := boxed) fun bs r => do
    let input := r.input
    let d := input.decl
    unless papped.contains d.name && papEntry d == .boxed do return bs
    let c : Ctx := { u with input, symOf, exports }
    let (s, _) ← ((sym d.name).run c).run {}
    return bs ++ [(d.name, s ++ "___boxed")]
  let deferred := deferredEntries p.decls defer
  let idx := ViewIndex.of u.callees p symOf exports u.par boxed
  for (refs, i) in u.backend.decls.zipIdx do
    let input := refs.input
    let d := input.decl
    let traced := (trace.map (·.contains d.name.toString)).getD false
    let owner := deferred[d.name]?
    let w := View.of idx refs (prof.isNone && opts.eagerReuse) owner.isSome
      ((owner.filter (·.site == .entry)).map (·.budget)) (dbg.map fun ps => (ps.lookup d.name).getD "?") (drainCalls deferred d)
    let w := { w with prof := prof.map (fun _ => Profile.of base u.findings[i]!.2.2), fnIdx := if traced then some nf else none }
    let out ← match fc.filter (fun _ => !input.facts.objEntry) with
      | none => viewOut u.toPrepared w
      | some c =>
        let vb := Codec.encode w
        let kept : Option C.DeclOut := ((tabFn.get? (hash vb)).filter (·.1 == vb)).bind fun (_, b) => (Codec.decode b).filter (·.name == d.name)
        let o ← match kept with
          | some o => pure o
          | none => viewOut u.toPrepared w
        let bytes := Codec.encode o
        if kept.isSome then
          hits := hits + 1
          if c.check then
            unless bytes == Codec.encode (← viewOut u.toPrepared w) do
              throw s!"leaner: internal: -T pass-cache-check: the cached C of `{d.name}` differs from fresh emission (EmitC.View)"
        entries := entries.push (vb, bytes)
        pure o
    outs := outs.push out
    if input.facts.objEntry then continue
    if prof.isSome then
      if traced then nf := nf + 1
      base := base + u.findings[i]!.2.2.size
  return (outs, entries, hits, outer, fileItems.size)

def Backend.declOuts (b : Backend) (symOf : Name → Except String String) (ein : EmitIn) (fnCache : Option FnCache := none) :
    Except String (Array C.DeclOut × Array (ByteArray × ByteArray) × Nat × ByteArray × Nat) := do
  emitDecls (← UnitInputs.of b ein) symOf ein fnCache

def declOuts (symOf : Name → Except String String) (p : Program) (ein : EmitIn) (fnCache : Option FnCache := none) :
    Except String (Array C.DeclOut × Array (ByteArray × ByteArray) × Nat × ByteArray × Nat) := do
  (← Backend.of p).declOuts symOf ein fnCache

private def events : Report.Finding.Kind → List (String × Nat)
  | .alloc | .box => [("alloc", 2), ("reuse", 0)]
  | .reset => [("unique", 0), ("shared", 0)]
  | .conv => [("conv", 0)]
  | .inc => [("inc", 0)]
  | .dec => [("dec", 0), ("free", 0)]
  | .free => [("free", 0)]
  | .uniq => [("unique", 0), ("share-copy", 1), ("grow", 1)]
  | .bounds => [("in-bounds", 0), ("out-of-bounds", 0)]
  | .bignum => [("exec", 0), ("slow", 1)]
  | .call | .leanCall => [("call", 0)]
  | .unbox => []

def Backend.emitUnit (b : Backend) (symOf : Name → Except String String) (imported : Name → Bool) (ein : EmitIn)
    (fnCache : Option FnCache := none) (modSfx : String := "") (unref : Name → Name := id) (bignum : Bool := false) (bnGmp : Bool := false) :
    Except String (C.CUnit × Array (ByteArray × ByteArray) × Nat × ByteArray × Nat) := do
  let p := b.prog
  let { opts, prof, trace, sp, defer, exports, .. } := ein
  let ffis := p.exts.filter (·.kind matches .cffi ..)
  let tab := p.decls.foldl (fun tab d => (declTys d).foldl addTy tab) (TyTab.ofAdts p.adts)
  let tab := ffis.foldl (fun tab e => (cffiTys e).foldl addTy tab) tab
  let tab := p.exts.foldl (fun tab e => match e.kind with | .hpl _ ps r => (r :: ps).foldl addTy tab | _ => tab) tab
  let tab := p.flats.foldl (fun tab s => (s.ret :: .obj :: s.params).foldl addTy tab) tab
  let tab := (p.callbacks.foldl (fun tab cb => (cbTys cb).foldl addTy tab) tab).arr
  checkKeys tab
  let dropC := match dropPool? p with | some pool => dropPrelude pool | none => []
  let has (g : Rt.Group) : Bool := p.declMap.contains g.key
  let present := p.declMap.contains
  let fixed : List C.Top := preludeTops ++ RtGlue.preludes has ++
    (if opts.certify then certPrelude else []) ++ (if defer.isEmpty then [] else deferPrelude) ++
    dropC ++ (if ffis.isEmpty then [] else [.define (.knob .noProtos)])
  let interop ← cInterop opts.layout p.cstructs ffis p.callbacks
  let ffi := ffis.filterMap (cffiHelper ffis)
  let shares := Ty.Shares.of p.adts
  let shaped := Ty.leanShaped p.adtMap
  let tyDefs := tab.toList.map (typeProto opts.layout p.adtMap shares shaped) ++ tab.toList.map (typeDef opts.layout p.adtMap shares shaped)
  let tramps ← p.callbacks.mapM (cbTramp opts.layout p.decls symOf (exports := exports))
  if let some f := (C.Item.fns ((tyDefs.flatten ++ interop).flatMap (·.items)) ++ C.Item.fns (ffi ++ tramps)).find? (!·.parses) then
    throw s!"leaner: internal: the C of {f.sym} does not parse as written (EmitC.emitUnit)"
  let mut types : Array C.Top := #[]
  for is in externProtos imported p unref opts.aggRegs opts.regBytes opts.layout ++ (papProtos b).map ([·]) ++ staticArrays p do
    for i in is do types := types.push (.item i)
  let fsigs := p.flats.map (fun s => (s.params, s.ret)) ++
    (p.decls.filterMap fun d => if d.flatOf?.isSome then some (flatSigOfDecl d) else none)
  let adtTab := p.adtMap
  for (ps, r) in fsigs.eraseDups do for i in flatItems (fkey opts.layout adtTab opts.inout sp ps r) ps do types := types.push (.item i)
  let u ← UnitInputs.of b ein
  let (outs, entries, hits, outer, nItems) ← emitDecls u symOf ein fnCache
  for o in outs do
    if let some e := o.refused then throw e
  let mut base := 0
  let mut rows : Array C.Expr := #[]
  let mut names : Array C.Expr := #[]
  let mut tcells : Array C.Expr := #[]
  let mut tflags : Array Nat := #[]
  let mut fcells : Array C.Expr := #[]
  let tcell (f : String) (fn pos kind ev : String) : C.Expr :=
    let j := (Json.mkObj [("record", "trace"), ("site", f), ("fn", fn), ("pos", pos), ("kind", kind), ("event", ev)]).compress
    .str (String.ofList (j.toList.drop 1 |>.dropLast))
  if let some pos := prof then
    for ((d, i), o) in (p.decls.zip (List.range p.decls.length)).zip outs.toList do
      if o.objEntry then continue
      let fs := u.findings[i]!.2.2
      unless o.sites == fs.size do throw s!"leaner: internal error: profile sites of `{d.name}` differ from the report's numbering ({o.sites} emitted, {fs.size} reported)"
      let name := d.name.toString
      let dpos := (pos.lookup d.name).getD "?"
      if trace.any (·.contains name) then
        fcells := fcells.push (tcell name name dpos "fn" "enter")
        fcells := fcells.push (tcell name name dpos "fn" "exit")
      let file := ":".intercalate (dpos.splitOn ":").dropLast
      for f in fs do
        let spos := Report.sitePos file dpos f
        let evs := events f.tag
        if trace.isSome then
          for e in [:3] do
            let (ev, fl) := evs[e]?.getD ("", 0)
            tflags := tflags.push fl
            tcells := tcells.push (if fl == 0 then litN 0 else tcell f.site name spos f.kind ev)
        let cells : List C.Expr := (List.range 3).map fun e => match (evs[e]? : Option (String × Nat)) with
          | none => litN 0
          | some (ev, _) =>
            let j := (Json.mkObj [("record", "profile"), ("site", f.site), ("fn", name), ("pos", spos),
              ("kind", f.kind), ("event", ev)]).compress
            .str (String.ofList j.toList.dropLast ++ ",\"count\":")
        rows := rows.push (.braces cells)
        names := names.push (.str s!"\"fn\":\"{name}\",\"pos\":\"{spos}\",\"site\":\"outside-hpl@{f.site}\"")
      base := base + fs.size
  for n in trace.getD [] do
    unless p.decls.any (·.name.toString == n) do
      throw s!"leaner: --trace-fn {n}: not a compiled function; give a name from --decl or its callees (have: {", ".intercalate (p.decls.map (·.name.toString))})"
  for (n, _) in defer do
    unless p.decls.any (·.name.toString == n) do
      throw s!"leaner: --defer-free {n}: not a compiled function; give a name from --decl or its callees (have: {", ".intercalate (p.decls.map (·.name.toString))})"
  let tr := trace.map fun _ =>
    let cells := (tcells ++ fcells).push (tcell "outside-hpl" "-" "-" "outside-hpl" "alloc")
    let flags := (tflags ++ Array.replicate fcells.size 1).push 2
    (fcells.size / 2, cells.toList, flags.toList)
  if prof.isSome then
    let (pre, post) := profPrelude base tr
    let cell : C.Ty := .const (.ptr (.const .char))
    types := types ++ pre.toArray ++ #[
      .item (.global { scope := .static } (.arrN (.arrN cell 3) (.num (base + 1))) "hpl_pt" (some (.braces (rows.toList ++ [.braces [litN 0]])))),
      .item (.global { scope := .static } (.arrN cell (.num (base + 1))) "hpl_pnm" (some (.braces (names.toList ++ [.str "\"fn\":\"-\",\"pos\":\"-\",\"site\":\"outside-hpl@start\""])))),
      ] ++ post.toArray
  let inputs := b.decls.map (·.input)
  let index := NameIndex.build (fun i : DeclInput => i.decl.name) inputs
  let lookup (n : Name) := index.unique[n]?
  let ctxAt (input : DeclInput) : Ctx := { u with input, symOf, exports }
  let globals ← inputs.filterMapM fun input => do
    let d := input.decl
    if d.global.isNone then return none
    let (h, _) ← (head d).run (ctxAt input) |>.run {}
    return some ({ name := d.name, sym := h.sym, ty := h.ret, init := if globalStatic d then none else some s!"{h.sym}___init" } : C.Global)
  let mut glue : Array (Option Name × List C.Top) := #[]
  let rowSym (n : Name) : M String := do
    if ((← read).named n).any (·.assumes) then
      throw s!"leaner: internal: the runtime function {n} assumes facts of its parameters that its C callers do not establish (EmitC.emitUnit)"
    else sym n
  for b in Rt.blocks do
    if b.place == Rt.Place.obj then continue
    let owner := if b.place == Rt.Place.keyed then lookup b.key else (b.key :: b.groups.flatMap Rt.Group.decls).findSome? lookup
    match owner with
    | none =>
      let h := Id.run (RtGlue.glue (fun _ => pure "") (fun _ => false) sp b)
      unless h.isEmpty do glue := glue.push (none, h)
    | some d =>
      let (h, _) ← (RtGlue.glue rowSym present sp b).run (ctxAt d) |>.run {}
      glue := glue.push (if b.place == .keyed then some b.key else none, h)
  for f in u.par.eraseDups do
    let some d := lookup f | continue
    let some k := Par.kind? d.decl | continue
    let hc := ctxAt d
    let (h, _) ← (if k == .join then joinItems else parDriver p).run hc |>.run {}
    glue := glue.push (none, h)
  let bn ← if !bignum then pure [] else do
    let mut syms : List (Name × String) := []
    for (_, _, _, n) in Prim.bignum do
      if let some input := lookup n then
        let d := input.decl
        let hc := ctxAt input
        let (s, _) ← (sym n).run hc |>.run {}
        syms := (n, s) :: syms
        if d.internal && !d.hasAssumptions && (exports.lookup d.name).isNone then
          let (h, _) ← (head d).run hc |>.run {}
          glue := glue.push (none, [.item (.proto h.link h.ret h.sym h.params)])
    pure (← bnWrappers p syms modSfx)
  let objs ← if !has .obj then pure none else do
    let some d := lookup Rt.Group.obj.key | pure none
    let h ← (Rt.blocks.filter (·.place == Rt.Place.obj)).foldlM (init := []) fun s b => do
      let (h, _) ← (RtGlue.glue rowSym present sp b).run (ctxAt d) |>.run {}
      pure (s ++ h)
    pure (some h)
  let glueTops : List C.Top := glue.toList.flatMap (·.2) ++ objs.getD [] ++ types.toList ++ bn.map C.Top.item
  let glueFns : List C.Fn := C.Item.fns (glueTops.flatMap (·.items))
  if let some f := glueFns.find? (!·.parses) then
    throw s!"leaner: internal: the C of {f.sym} does not parse as written (EmitC.emitUnit)"
  let u : C.CUnit := { head := preludeHead ++ [.item closureAssert] ++ fixed ++ interop, tyDefs, ffi := ffi.map .item, types := types.toList, decls := outs, glue := glue.toList, objs, globals, tail := (tramps ++ bn).map .item ++ (if bnGmp then [.legacy Bignum.gmpTypes Bignum.gmpTypeSyms Bignum.gmpTypeRefs Bignum.gmpTypeGlob, gmpBinary, .legacy Bignum.gmpOps Bignum.gmpOpSyms Bignum.gmpOpRefs Bignum.gmpOpGlob] else []) }
  if let some s := u.primLeak then throw s!"leaner: internal: the runtime function {s} is reachable from the declarations the C model judges (EmitC.emitUnit)"
  return (if sp then splitInline p u else u, entries, hits, outer, nItems)

def emitUnit (symOf : Name → Except String String) (imported : Name → Bool) (p : Program) (ein : EmitIn)
    (fnCache : Option FnCache := none) (modSfx : String := "") (unref : Name → Name := id) (bignum : Bool := false) (bnGmp : Bool := false) :
    Except String (C.CUnit × Array (ByteArray × ByteArray) × Nat × ByteArray × Nat) := do
  (← Backend.of p).emitUnit symOf imported ein fnCache modSfx unref bignum bnGmp

def chunkPlan (p : Program) (exports : List (Name × String)) (u : C.CUnit) (split : Nat) (auto : Nat × Bool) (modSfx : String) : Except String Chunk.Plan := do
  let p ← p.checked
  let fns := chunkFns u
  let k := if split > 0 then split else Chunk.nextPow2 ((fns.foldl (fun a f => a + (tops f.2).utf8ByteSize) 0 + auto.1 - 1) / auto.1)
  let budget := if split > 0 || auto.2 then 0 else auto.1
  let copies := p.libraryCopies
  let copy (n : Name) : Bool := copies.contains n && (exports.lookup n).isNone
  Chunk.plan k budget u (fns.map fun (n, b) => (n, copy n, b)) (if modSfx.isEmpty then "" else "___hpl_in_" ++ modSfx)

def Backend.cItems (b : Backend) (symOf : Name → Except String String) (e : EmitIn) : Except String (List C.Item) := do
  let (outs, _) ← b.declOuts symOf e
  return outs.toList.flatMap (·.all)

def cItems (symOf : Name → Except String String) (p : Program) (e : EmitIn) : Except String (List C.Item) := do
  (← Backend.of p).cItems symOf e

def headerTops (lay : Gear.Layout.Data) (src guard : String) (cs : List Ty) (ffis : List ExtFn) (cbs : List Callback := []) (lsym : Name → String := toString) : Except String (List C.Top) := do
  let tab := ffis.foldl (fun tab e => (cffiTys e).foldl addTy tab) (TyTab.ofAdts [])
  let tab := (cbs.foldl (fun tab cb => (cbTys cb).foldl addTy tab) tab).arr
  checkKeys tab
  let ctoks ← cs.filterMapM fun t => t.cAbi?.mapM (structTok lay t)
  let toks := ctoks ++ ((← ffis.mapM cffiProto).map (·.2)).eraseDups ++ (← cbs.mapM cbProto).map (·.2)
  let helpers := ffis.flatMap fun e => (cffiHelper ffis e).toList ++ (cffiGlue ffis e).toList
  let callbacks := cbs.flatMap fun cb =>
    let sym := lsym cb.fn
    C.Item.proto { scope := .leanExport } (cTyC0 cb.lret) sym (cb.lps.map fun p => (cTyC0 p.ty, "")) :: cbImpl sym cb
  let impl := preludeHead ++ preludeTops ++ tab.toList.flatMap (typeProto lay {} {} {}) ++ tab.toList.flatMap (typeDef lay {} {} {}) ++ (helpers ++ callbacks).map C.Top.item
  let tok (t : String) : C.Top := .item (.global { scope := .plain, attrs := [.weak] } (.const .char) t (some (.lit (.dec 0))))
  return [.comment s!"generated by hpl --c-header from {src}", C.Top.guarded (.header guard) (← cInterop lay cs ffis cbs),
    .ifs [(.and (.defined (.knob .ffiImpl)) (.not (.defined (.guard (.impl guard)))), .define (.guard (.impl guard)) :: toks.map tok ++ impl)] []]

def cHeader (lay : Gear.Layout.Data) (src guard : String) (cs : List Ty) (ffis : List ExtFn) (cbs : List Callback := []) (lsym : Name → String := toString) : Except String String :=
  tops <$> headerTops lay src guard cs ffis cbs lsym

end Hpl.EmitC
