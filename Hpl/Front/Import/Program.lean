module

public import Hpl.Front.MapLoop
public import Hpl.Front.AbiLayout
public import Hpl.Base.Io
public import Hpl.Base.Fail
public import Hpl.Front.Import.Ty
public import Hpl.Front.Import.Monad
public import Hpl.Front.Import.RtStore
public import Hpl.Front.Import.Clone
import Hpl.Front.Import.Code
import Hpl.Front.Import.Lty
import Hpl.Front.Import.Layout
import Hpl.Front.Import.Rt
import Gear.Fix
import Gear.Fresh
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.InitAttr
import Lean.Compiler.ClosedTermCache
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Import

abbrev LayoutS := StateT (Layout.State × Layout.Facts) CoreM

def arrayLayout (i : Layout.Inputs) (e : Lean.Expr) : LayoutS (Option Ty) := do
  let (l, f) ← get
  let (r, l, f) ← Layout.of i l f (mkApp (.const ``Array []) e)
  set (l, f)
  return r

structure Refined where
  decls : Array Hpl.Decl
  exts : Std.HashMap Name ExtFn
  tables : ImportTables
  inp : ImportIn
  base : Std.HashMap Name Name
  out : Std.HashMap Name (Array Lean.Expr × Lean.Expr)

def refineProgram (sel : Abi.Selection) (callbacks : List Callback) (inp : ImportIn) (t : ImportTables) (monos : Array (Compiler.LCNF.Decl .pure)) (decls : Array Hpl.Decl)
    (roots : Array Name) (exts : Std.HashMap Name ExtFn) (types : MapLoop.Keys := {}) : CoreM Refined := do
  let mut t := t
  let shaped := MapLoop.loopNames monos
  let ((monos, extra, inPlace, outs), (l, f)) ← (MapLoop.retype (fun e => (·.any (· matches .arr _)) <$> arrayLayout inp.cx.layout e)
    (fun e => (·.any fun | .arr e => e.isObj | _ => false) <$> arrayLayout inp.cx.layout e) monos (Fresh.pick inp.hpl)).run (t.layout, t.facts)
  t := { t with layout := l, facts := f }
  let inp := { inp with outs }
  let types := MapLoop.withOutputKeys outs types
  let sel ← planInterfaces inp.cx sel {} decls.toList exts callbacks true false
  let (imps, (l, f)) ← (sel.shapes.toList.filterMapM fun (g, ps, r) => do
    let some d ← monoDecl? g | return none
    if d.params.size != ps.size then return none
    let declaredParams := d.params.map (·.type)
    let declaredRet := resultType d.params.size d.type
    if !sel.refinedSharesWorker g && (ps != declaredParams || r != declaredRet) then return some (g, ps, r)
    let some e := exts[g]? | return none
    let (l, f) ← get
    let (offer, l, f) ← compatibleRecord? inp.cx sel {} l f e true
    set (l, f)
    return if offer.isSome then some (g, declaredParams, declaredRet) else none : LayoutS (List _)).run (t.layout, t.facts)
  t := { t with layout := l, facts := f }
  let mut imps := imps
  let mut shared := {}
  for d in monos ++ extra do
    let keys ← sharedKeys d (types.getD d.name {})
    unless keys.isEmpty do shared := shared.insert d.name keys
  let templates ← shapeTemplates (monos ++ extra)
  let mut shapes := {}
  let mut rets := {}
  repeat
    (shapes, rets) ← Shape.infer (monos ++ extra) roots (.ofList imps) (shared := shared) (templates := templates)
    let names : NameSet := imps.foldl (·.insert ·.1) {}
    let mut bad : NameSet := {}
    for d in monos ++ extra do
      let .code c := d.value | continue
      for (g, args) in callsOf names c #[] do
        let some (_, ps, _) := imps.find? (·.1 == g) | continue
        let ok := ps.size == args.size && (args.zip ps).all fun (a, p) => match a with
          | .fvar fv => Shape.instOf p (((shapes.getD d.name {})[fv]?).getD Compiler.LCNF.anyExpr)
          | _ => true
        unless ok do bad := bad.insert g
    if bad.isEmpty then break
    imps := imps.filter (!bad.contains ·.1)
  let imported : NameSet := imps.foldl (·.insert ·.1) {}
  let madeOf (g : Name) : List (Name × Made) := match outs[g]? with
    | some b => [(b, .mapLoop)]
    | none => []
  let refined (d : Compiler.LCNF.Decl .pure) (name : Name) (rename : Name → Name) (papRename : Name → Name := id) :=
    importDeclWith inp.cx d (shapes.getD d.name {}) rets[d.name]? rename name papRename (types.getD d.name {}) (shared.getD d.name {})
      (made := if name == d.name then madeOf d.name else (d.name, .refined) :: madeOf d.name) (mapLoop := shaped.contains d.name || outs.contains d.name)
  let ((out, exts, refinedBase, refinedOut), tables) ← runTables inp t fun _ => do
    let mut cloned : NameSet := {}
    for (d, orig) in monos.zip decls do
      if roots.contains d.name then continue
      let (r, cs, _) ← refined d d.name id
      if !r.sameWants orig || r.ret.want != orig.ret.want || inPlace.contains d.name || cs.any (MapLoop.isOut outs) then cloned := cloned.insert d.name
    let mut grew := true
    while grew do
      grew := false
      for d in monos do
        if roots.contains d.name || cloned.contains d.name then continue
        if let .code c := d.value then
          if (constRefs c {}).any fun g => cloned.contains g || imported.contains g then cloned := cloned.insert d.name; grew := true
    let declared (d : Compiler.LCNF.Decl .pure) : Bool :=
      !inPlace.contains d.name &&
      d.params.all (fun p => ((shapes.getD d.name {})[p.fvarId]?).all (·.consumeMData == p.type.consumeMData)) &&
      (rets[d.name]?).all (·.consumeMData == (resultType d.params.size d.type).consumeMData)
    let whole : NameSet := monos.foldl (fun s d => if cloned.contains d.name && declared d then s.insert d.name else s) {}
    cloned := whole.foldl (fun s g => s.erase g) cloned
    let taken := inp.hpl
    let rOf (g : Name) : Name := Fresh.pick taken (Made.refined.name g)
    let refinedBase : Std.HashMap Name Name := (cloned.toList ++ imported.toList).foldl (fun m g => m.insert (rOf g) g) {}
    let rn (g : Name) : Name := if cloned.contains g || imported.contains g then rOf g else g
    let byName : Std.HashMap Name (Compiler.LCNF.Decl .pure) := monos.foldl (fun m d => m.insert d.name d) {}
    let cloneShape (g : Compiler.LCNF.Decl .pure) (p : Compiler.LCNF.Param .pure) : Lean.Expr :=
      ((shapes.getD g.name {})[p.fvarId]?).getD p.type
    let mut bases : Std.HashMap Name (Array Lean.Expr) := {}
    for g in monos do
      if cloned.contains g.name then bases := bases.insert g.name (← Shape.rootParams g)
    let mut badPaps : Std.HashMap Name NameSet := {}
    for d in monos do
      let .code c := d.value | continue
      for (g, args) in callsOf cloned c #[] do
        let some gd := byName[g]? | continue
        if args.size >= gd.params.size then continue
        let base := bases.getD g #[]
        let ok := (gd.params.zipIdx).all fun (p, i) => match args[i]? with
          | some (.fvar fv) => Shape.instOf (cloneShape gd p) (((shapes.getD d.name {})[fv]?).getD Compiler.LCNF.anyExpr)
          | some _ => true
          | none => (base[i]?).any (Shape.instOf (cloneShape gd p))
        unless ok do badPaps := badPaps.insert d.name ((badPaps.getD d.name {}).insert g)
    let papRn (d : Compiler.LCNF.Decl .pure) (g : Name) : Name :=
      if cloned.contains g && !(badPaps.getD d.name {}).contains g then rOf g else g
    let refinedOut : Std.HashMap Name Abi.Shapes := monos.foldl (init := {}) fun m d =>
      if whole.contains d.name then
        m.insert d.name (d.params.map (·.type), resultType d.params.size d.type)
      else if cloned.contains d.name then
        m.insert d.name (d.params.map fun p => ((shapes.getD d.name {})[p.fvarId]?).getD Compiler.LCNF.anyExpr, rets[d.name]?.getD Compiler.LCNF.anyExpr)
      else m
    let mut exts := exts
    let mut out := #[]
    for (d, orig) in monos.zip decls do
      if roots.contains d.name || whole.contains d.name then
        let (r, _, es) ← refined d d.name rn (papRn d)
        out := out.push r
        exts ← MonadExcept.ofExcept (mergeExts r.name exts es)
      else out := out.push orig
      if cloned.contains d.name then
        let (r, _, es) ← refined d (rn d.name) rn (papRn d)
        out := out.push r
        exts ← MonadExcept.ofExcept (mergeExts r.name exts es)
    for d in extra do
      let (r, _, es) ← refined d d.name rn
      out := out.push r
      exts ← MonadExcept.ofExcept (mergeExts r.name exts es)
    return (out, exts, refinedBase, refinedOut)
  return { decls := out, exts, inp, tables, base := refinedBase, out := refinedOut }

def importStart (cfg : Hpl.Options.FrontCfg) (subst : Subst) : CoreM (List Ty × ImportIn × ImportTables × MapLoop.Keys) := do
  let inp := ImportIn.ofEnv cfg (← getEnv) subst
  let cstructs ← cStructs inp.cx.layout
  let _ ← cFfis inp {}
  let monos ← localMonos
  let locals ← monos.filterMapM fun d => localMono? subst d.name
  return (cstructs, inp, { layout := { memo := some {} } }, ← MapLoop.keyTypes (← MapLoop.reachable locals monoDecl?))

def typeRows (i : Layout.Inputs) (t : ImportTables) (rt : RtStore.Tables) (out : Array Hpl.Decl) (exts : List ExtFn) :
    CoreM (List TypeRow × Hpl.Layout.SumDecisions × ImportTables) := do
  let places := t.lty.linst
  let ks := sortedKeys (exts.foldl extKeys (out.foldl declKeys (places.fold (fun s k _ => s.insert k) {})))
  let (reps, facts) ← Layout.repAll i t.facts ks
  let mut sums := #[]
  let mut rows := #[]
  for (k, r) in reps do
    let row := (rt.rows[k]?).getD r
    if let (some (some a), some (some b)) := (r.rep, row.rep) then
      unless a == b do
        throwError "leaner: internal: the runtime library's layout of `{k.render}` ({b.show}) differs from the program's ({a.show}) (Hpl/Front/Import/Program.lean)"
    if let some d := row.sum? then sums := sums.push (k, d)
    rows := rows.push { key := k, rep := row.rep, place := places[k]? : TypeRow }
  return (rows.toList, sums, { t with facts })

structure Imported where
  sums : Hpl.Layout.SumDecisions
  program : Program
  inp : ImportIn
  tables : ImportTables
  rt : RtStore.Tables
  ffi : List (String × Name)
  clone : CloneOut
  refinedBase : Std.HashMap Name Name
  refinedOut : Std.HashMap Name (Array Lean.Expr × Lean.Expr)

private def importFinish (io : Hpl.Io.Ctx) (sel : Abi.Selection) (callbacks : List Callback) (ffi : List (String × Name))
    (cstructs : List Ty) (rf : Refined) (globals : Array Hpl.Decl) : CoreM Imported := do
  let inp := rf.inp
  let t := rf.tables
  let out := rf.decls ++ globals
  let exts' := rf.exts
  let rt : RtStore.Tables := {}
  let (out, exts', t, rt) ← addUncaught io inp t rt out exts'
  let (out, exts', t) ← addFfiExports inp t ffi out exts'
  let sel ← planInterfaces inp.cx sel rf.base out.toList exts' callbacks false false
  let (out, exts', t, clone) ← cloneLib sel rf.base inp t out exts'
  let (out, exts', t, rt) ← bnLib io inp t rt out exts'
  let (out, exts', t, rt) ← objLib io inp t rt out exts'
  let (out, exts', t, rt) ← rtLib io inp t rt out exts'
  let (out, exts', t, rt) ← roomLib io inp t rt out exts'
  let (out, exts', t) ← dataConsts inp t out exts'
  let ldata := ldataList t.lty.ldata.values
  let exts := exts'.toArray.toList.map (·.2)
  let (types, sums, t) ← typeRows inp.cx.layout t rt out exts
  let drops := (t.drops.fold (fun a _ d => a.push d) #[]).qsort (·.key.render < ·.key.render) |>.toList
  let keyData ← keyDataOf (drops.map (·.key) ++ types.map (·.key))
  let casts := (out.toList.map (·.name) ++ exts'.toArray.toList.map (·.1)).filter (unsafeOrigin (← getEnv))
  let generated := (out.toList.map (·.name)).filter (isAuxRecursor (← getEnv) ∘ Prim.base)
  let raw : ProgramData := { decls := out.toList, entry? := entryOf out, exts, adts := t.layout.adts.toList.map (·.2), cstructs, callbacks, unboxed := ← unboxedNames cstructs, drops, ldata, types, keyData, casts, generated }
  let program ← match Program.ofData raw with
    | .ok p => pure p
    | .error why => throwError "leaner: {why}"
  return { program, sums, inp, tables := t, rt, ffi, clone, refinedBase := rf.base, refinedOut := rf.out }

def csimpDead (subst : Subst) (names : Array Name) : CoreM (Std.HashSet Name) := do
  let act := subst.csimpCopies.toList.filter fun (h, _) => subst.csimpActive h
  if act.isEmpty then return {}
  let actS : Std.HashSet Name := act.foldl (·.insert ·.1) {}
  let mut refs : Std.HashMap Name (Std.HashSet Name) := {}
  for n in names do
    let some d ← (if actS.contains n then getMonoDecl? n else localMono? subst n) | continue
    let .code c := d.value | continue
    for m in constRefs c {} do
      if m != n then refs := refs.insert m ((refs.getD m {}).insert n)
    if actS.contains n then
      if let some c2 := subst.csimpCopies[n]? then
        if let some d2 ← localMono? subst n then
          if let .code c := d2.value then
            for m in constRefs c {} do
              if m != n && m != c2 then refs := refs.insert m ((refs.getD m {}).insert c2)
  let ex : Std.HashSet Name := names.foldl (fun s n => if !actS.contains n && !(refs.getD n {}).isEmpty then s.insert n else s) {}
  let round (ex : Std.HashSet Name) : Fix.Step (Std.HashSet Name) :=
    let ex' := ex.fold (fun s n => if (refs.getD n {}).toList.all fun r => actS.contains r || ex.contains r then s.insert n else s) {}
    if ex'.size == ex.size then .stop ex else .next ex'
  return (Fix.iterate round (names.size + 1) ex).settled.1

def globalOf (env : Environment) (d : Compiler.LCNF.Decl .pure) : Option Hpl.Decl.Global :=
  if !d.params.isEmpty || isClosedTermName env d.name then none
  else if hasInitAttr env d.name then some .init
  else if d.value matches .code .. then some .value
  else none

def importModule (io : Hpl.Io.Ctx) (cfg : Hpl.Options.FrontCfg) (subst : Subst := {}) (sel : Abi.Selection := {}) (ffi : List (String × Name) := []) : CoreM (Except (Array (Name × Fail)) Imported) := do
  let names := ((← getLocalImpureDecls).filter fun (n : Name) => (match n with | .str _ s => !s.startsWith "_boxed" | _ => true) && !(n.eraseMacroScopes.components.any fun c => match c with | .str _ s => s.startsWith "_boxed_const" | _ => false))
    |>.qsort fun (a b : Name) => a.toString < b.toString
  let names := names.filter subst.csimpImported
  let dead ← csimpDead subst names
  let names := names.filter (!dead.contains ·)
  let (cstructs, inp, t0, types) ← importStart cfg subst
  let locals ← names.mapM (localMono? subst)
  let env ← getEnv
  let ((decls, monos, globals, exts, refused), t) ← runTables inp t0 fun cx => do
    let mut decls := #[]
    let mut monos := #[]
    let mut globals := #[]
    let mut exts : Std.HashMap Name ExtFn := {}
    let mut refused : Array (Name × Err) := #[]
    for n in names, local? in locals do
      let some d := local? | refused := refused.push (n, .fail (.cannot (toString n) "it has no mono-phase LCNF")); continue
      let g := globalOf env d
      unless g.isSome || (!d.params.isEmpty && d.value matches .code ..) do continue
      let d := if g == some .init then { d with value := .code (.unreach d.type) } else d
      try
        let (decl, _, es) ← importDeclWith cx d (types := types.getD d.name {})
        if let some g := g then
          globals := globals.push { decl with global := some g, internal := false }
        else
          decls := decls.push decl
          monos := monos.push d
        exts ← MonadExcept.ofExcept (mergeExts n exts es)
      catch e =>
        refused := refused.push (n, e)
    return (decls, monos, globals, exts, refused)
  unless refused.isEmpty do
    return .error (← refused.mapM fun (n, err) => do
      let e ← err.exception
      let f ← match Hpl.Fail.of? e with
        | some f => pure f
        | none => do pure (.cannot (toString n) ((← e.toMessageData.toString).replace "\n" " "))
      return (n, f))
  let compiled : NameSet := globals.foldl (·.insert ·.name) (monos.foldl (·.insert ·.name) {})
  let cbs := (← cCallbackNames).map (·.1)
  let mut leanRefs : NameSet := {}
  for n in names do
    if compiled.contains n then continue
    if let some d ← getMonoDecl? n then
      if let .code c := d.value then leanRefs := constRefs c leanRefs
  let roots := monos.map (·.name) |>.filter fun n => leanRefs.contains n || n == entryName || cbs.contains n
  let (callbacks, t') ← cCallbacks inp t
  let rf ← refineProgram sel callbacks inp t' monos decls roots exts types
  return .ok (← importFinish io sel callbacks ffi cstructs rf globals)

end Hpl.Import
