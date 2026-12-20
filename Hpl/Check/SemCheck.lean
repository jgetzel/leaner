module

import Hpl.Driver.Driver.Imports
import Hpl.Sem.LeanLib.Kinds
import Hpl.Sem.LeanLib.Guards
import Hpl.Check.Oracle
import Hpl.Check.OracleTables
import Hpl.Check.OracleLcnf
public import Hpl.Base.Frontend
import Hpl.Front.LeanWf
import Hpl.Front.Fresh
import Hpl.Spec.Oracle
import Hpl.Spec.Lib
import Hpl.Spec.Sem
import Lean.Elab.Frontend
public import Lean.Compiler.LCNF.Basic
import Hpl.Front.Import.Code
import Hpl.Base.Options
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.LCNF.PhaseExt
open Gear

public section

namespace Hpl.SemCheck
open Lean Compiler.LCNF Meta Hpl.Interp Hpl.Oracle Hpl.LeanLib

private def repOf (t : Lean.Expr) : CoreM Ty := do
  if t.isConstOf ``lcVoid || t.isConstOf ``lcErased then return .obj
  match ← Import.impure? t with
  | some it => return (Import.ofImpure? it).getD .obj
  | none => return .obj

private def fieldOf (info : CtorInfo) : CtorFieldInfo → Sem.Field
  | .object i _ => .object i
  | .usize i => .usize ((i - info.size) * 8)
  | .scalar _ off t => .scalar (info.usize * 8 + off) ((Import.ofImpure? t).getD .u64)
  | .erased | .void | .spilled .. => .none

private def kindOf (n : Name) : CoreM Sem.Kind := do
  if let some info ← hasTrivialImpureStructure? n then return .trivial info.fieldIdx
  let t ← nameToImpureType n
  match Import.ofImpure? t with
  | some s => return if s.isScalar then .scalar s else .object
  | none => return .object

private def sigOf (f : Name) : CoreM (Option Sem.Sig) := do
  let ofImp (ps : Array (Param .impure)) (t : Lean.Expr) : Sem.Sig :=
    { params := ps.toList.map fun p => Import.ofImpure? p.type, ret := (Import.ofImpure? t).getD .obj }
  if let some d ← getLocalImpureDecl? f then return some (ofImp d.params d.type)
  if let some s ← getImpureSignature? f then return some (ofImp s.params s.type)
  if let some d ← getMonoDecl? f then
    let ps ← d.params.toList.mapM fun p => do
      if p.type.isConstOf ``lcVoid then return none else return some (← repOf p.type)
    return some { params := ps, ret := ← repOf (Import.resultType d.params.size d.type) }
  return none

private structure Found where
  names : Array Name := #[]
  types : Array Lean.Expr := #[]
  tyNames : Array Name := #[]

private def scan (c : Sem.LCode) (acc : Found) : Found :=
  match c with
  | .let d k =>
    let acc := { acc with types := acc.types.push d.type }
    let acc := match d.value with
      | .const f _ _ => { acc with names := acc.names.push f }
      | .proj ty _ _ => { acc with tyNames := acc.tyNames.push ty }
      | _ => acc
    scan k acc
  | .fun d k | .jp d k =>
    scan k (scan d.value { acc with types := acc.types ++ d.params.map (·.type) })
  | .cases (.mk ty _ _ alts) =>
    alts.attach.foldl (fun acc ⟨a, ha⟩ => match a, ha with
      | .alt c ps k, _ => scan k { acc with names := acc.names.push c, types := acc.types ++ ps.map (·.type) }
      | .default k, _ => scan k acc) { acc with tyNames := acc.tyNames.push ty }
  | _ => acc

private def semFacts (roots : List Name) : CoreM (Sem.Facts × Array Name) := do
  let env ← getEnv
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut body : NameMap Sem.LDecl := {}
  let mut sig : NameMap Sem.Sig := {}
  let mut ctor : NameMap Sem.Ctor := {}
  let mut ctors : NameMap (List Name) := {}
  let mut kind : NameMap Sem.Kind := {}
  let mut types : Array Lean.Expr := #[]
  let mut consts : Array Name := #[]
  let mut bodiless : Array Name := #[]
  let mut tySeen : NameSet := {}
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let s? ← sigOf n
    if let some (.ctorInfo cv) := env.find? n then
      if s?.isNone then
        let ⟨info, fs⟩ ← Import.ctorLayout n
        ctor := ctor.insert n { induct := cv.induct, cidx := info.cidx, numParams := cv.numParams, size := info.size,
                                usize := info.usize, ssize := info.ssize, fields := fs.map (fieldOf info) }
        unless tySeen.contains cv.induct do
          tySeen := tySeen.insert cv.induct
          kind := kind.insert cv.induct (← kindOf cv.induct)
          if let some (.inductInfo iv) := env.find? cv.induct then ctors := ctors.insert cv.induct iv.ctors
        continue
    let some s := s? | continue
    sig := sig.insert n s
    if s.params.isEmpty then consts := consts.push n
    match ← getMonoDecl? n with
    | some d =>
      if let .code c := d.value then
        body := body.insert n d
        let f := scan c { types := d.params.map (·.type) }
        types := types ++ f.types
        todo := f.names.toList ++ todo
        for t in f.tyNames do
          unless tySeen.contains t do
            tySeen := tySeen.insert t
            kind := kind.insert t (← kindOf t)
            if let some (.inductInfo iv) := env.find? t then
              ctors := ctors.insert t iv.ctors
              todo := iv.ctors ++ todo
      else bodiless := bodiless.push n
    | none => bodiless := bodiless.push n
  let mut reps : Std.HashMap Lean.Expr Ty := {}
  for t in types do
    unless reps.contains t do reps := reps.insert t (← repOf t)
  return ({ body := body.find?, sig := sig.find?, ctor := ctor.find?, ctors := fun n => (ctors.find? n).getD [],
            kind := fun n => (kind.find? n).getD .object, rep := fun t => reps.getD t .obj, consts := consts.toList }, bodiless)

private def leanKinds (e : ExtFn) (proofs := false) : CoreM (Option (Array K × K)) := do
  let some ci := (← getEnv).find? e.name | return none
  return usableSig e.params.length proofs (← MetaM.run' (LeanLib.sigOf ci.type))

private unsafe def evalObjImpl (env : Environment) (n : Name) : Except String NonScalar := env.evalConst NonScalar {} n

@[implemented_by evalObjImpl] private opaque evalObj (env : Environment) (n : Name) : Except String NonScalar

private def leanPrim (e : ExtFn) (proofs := false) : CoreM (Option (Prim × Bool)) := do
  let env ← getEnv
  let some (ks, rk) ← leanKinds e proofs | return none
  let impl := (Compiler.getImplementedBy? env e.name).getD e.name
  let .ok f := evalObj env impl | return none
  return some (mkLeanPrim e.name f ks rk)

private def covered {α : Type} (unsupported : String) (x : CoreM (Option α)) : CoreM (Except String α) := do
  try
    match ← x with
    | some a => return .ok a
    | none => return .error unsupported
  catch e => return .error (← e.toMessageData.toString)

private def semPrims (inp : Import.ImportIn) (names : Array Name) : CoreM (Std.HashMap Name Prim) := do
  let mut prims : Std.HashMap Name Prim := {}
  for n in names do
    let .ok e ← covered "no impure signature" ((fun r => some r.1) <$> Import.extFn inp {} n) | continue
    if let .ok (p, _) ← covered "not evaluable" (leanPrim e) then prims := prims.insert n p
  return Goals.primsOf prims

private def semRaw : Std.HashMap Name RawPrim := Goals.rawTab

private def ioPrims : List Name := [`IO.getStdout, `_hpl_oracle.putStr, `IO.monoNanosNow, `IO.monoMsNow]

private def genK (k : K) (depth : Nat) : G OV := do
  match k with
  | .erased | .unit => return .box 0
  | .opaque => return .box (← below 5)
  | .sc .char => genChar
  | .sc t => genScalar t.ty
  | .nat => genNat
  | .int => genScalar .int
  | .str => genStr
  | .bytes => return .sarr "UInt8" (← (List.range (← below 5)).mapM fun _ => genScalar .u8)
  | .floats => return .sarr "Float" (← (List.range (← below 5)).mapM fun _ => genScalar .f64)
  | .array e => do
    let n ← below 5
    return .arr (← (List.range (if depth > 2 then 0 else n)).mapM fun _ => obj e (depth + 1))
  | .list e => do
    let n ← below 5
    let xs ← (List.range (if depth > 2 then 0 else n)).mapM fun _ => obj e (depth + 1)
    return xs.foldr (fun x t => .ctor 1 [x, t] []) (.box 0)
  | .option e => if (← below 3) == 0 then return .box 0 else return .ctor 1 [← obj e (depth + 1)] []
  | .prod a b => return .ctor 0 [← obj a (depth + 1), ← obj b (depth + 1)] []
where
  obj (k : K) (depth : Nat) : G OV := do
    match scalarK k with
    | some t => return boxOV t (← genK k depth)
    | none => genK k depth

private def leanRun (p : Prim) (args : List OV) : Except Err OV :=
  match (do
      let vs ← args.mapM (materialize 1000)
      let r ← p (fun _ _ => refuse "a closure argument") vs
      observe 100000 r : M OV).run {} with
  | .ok (o, _) => .ok o
  | .error e => .error e

private structure Tally where
  cases : Nat := 0
  same : Nat := 0
  differ : Nat := 0
  refused : Nat := 0
  skipped : Nat := 0

private def record (kind name : String) (kv : List (String × String)) : String :=
  "\t".intercalate (["semcheck", kind, name] ++ kv.map fun (k, v) => s!"{k}={v}")

private def compare (t : Tally) (what name : String) (k : Nat) (args : List OV) (sem lean : Except Err OV) (strict : Bool) :
    Tally × Option String :=
  let t := { t with cases := t.cases + 1 }
  let kv (r : List (String × String)) := [("kind", what), ("case", toString k), ("input", " ".intercalate (args.map OV.render))] ++ r
  match sem, lean with
  | _, .error _ => ({ t with skipped := t.skipped + 1 }, none)
  | .ok a, .ok b =>
    if a == b then ({ t with same := t.same + 1 }, none)
    else ({ t with differ := t.differ + 1 }, some (record "mismatch" name (kv [("sem", a.render), ("lean", b.render)])))
  | .error (.refused w), .ok b =>
    if strict then ({ t with differ := t.differ + 1 }, some (record "refused" name (kv [("reason", w), ("lean", b.render)])))
    else ({ t with refused := t.refused + 1 }, none)
  | .error e, .ok b => ({ t with differ := t.differ + 1 }, some (record "mismatch" name (kv [("sem", e.str), ("lean", b.render)])))

private def check (plant : Bool) (cases : Nat) (seed : UInt64) : CoreM UInt32 := do
  let inp : Import.ImportIn := { cx := Import.ImportCx.ofEnv {} (← getEnv) }
  let mut t : Tally := {}
  let mut lines : Array String := #[]
  let names := (← getLocalImpureDecls).filter (fun (n : Name) => match n with
      | .str _ s => !s.startsWith "_boxed" && !s.startsWith "_lam" && !s.startsWith "_closed" | _ => true)
    |>.qsort fun a b => a.toString < b.toString
  let mut fns := 0
  let mut reached : NameSet := {}
  let mut uncovered : Array (Name × String) := #[]
  for f in names do
    let some md ← getMonoDecl? f | continue
    if md.params.isEmpty then continue
    let e ← match ← covered "no impure signature" ((fun r => some r.1) <$> Import.extFn inp {} f) with
      | .ok e => pure e
      | .error why => uncovered := uncovered.push (f, why); continue
    let (lp, _) ← match ← covered "not evaluable" (leanPrim e) with
      | .ok p => pure p
      | .error why => uncovered := uncovered.push (f, why); continue
    let some tys ← monoParams f | uncovered := uncovered.push (f, "no mono declaration"); continue
    let F ← GenFacts.collect {} tys
    let (facts, bodiless) ← match ← covered "" (some <$> semFacts [f]) with
      | .ok r => pure r
      | .error why => uncovered := uncovered.push (f, why); continue
    let cx := Sem.initialise { facts, prims := ← semPrims inp bodiless, raw := semRaw, plant }
    fns := fns + 1
    let mut answered := false
    for k in [0:cases] do
      let .ok args ← covered "" (some <$> (tys.mapM fun (ty, b) => runGR (genF F ty 0 b)).run' (G.seedAt seed s!"{f}#{k}"))
        | t := { t with skipped := t.skipped + 1 }; continue
      let sem := (Sem.run cx f args).result
      if sem matches .error .fuel then t := { t with skipped := t.skipped + 1 }; continue
      let (t', l) := compare t "lcnf" f.toString k args sem (leanRun lp args) true
      if t'.same > t.same then answered := true
      t := t'
      if let some l := l then lines := lines.push l
    if answered then reached := bodiless.foldl (·.insert ·) reached
  let mut prims := 0
  let mut primLines := #[]
  let mut primBad := 0
  for (n, p) in handPrims do
    let hplOnly := Fresh.hplLike n || (`HplRt).isPrefixOf n || borrowedTwins.contains n
    let io := ioPrims.contains n
    let e ← match ← covered "no impure signature" ((fun r => some r.1) <$> Import.extFn inp {} n) with
      | .ok e => pure e
      | .error why =>
        primLines := primLines.push (record "prim" n.toString [("status", if hplOnly then "hpl-only" else "no-lean-function"), ("reason", why)])
        unless hplOnly do primBad := primBad + 1
        continue
    let guard := guards.find? (·.1 == n) |>.map (·.2)
    let other (status why : String) : Array String × Nat :=
      let st := if hplOnly then "hpl-only" else if reached.contains n then "via-case" else if io then "io" else status
      (primLines.push (record "prim" n.toString [("status", st), ("reason", why)]), if ["hpl-only", "via-case", "io"].contains st then 0 else 1)
    let (ks, _) ← match ← covered "kinds not convertible" (leanKinds e guard.isSome) with
      | .ok r => pure r
      | .error why => let (pl, b) := other "not-convertible" why; primLines := pl; primBad := primBad + b; continue
    let (lp, _) ← match ← covered "not evaluable" (leanPrim e guard.isSome) with
      | .ok r => pure r
      | .error why => let (pl, b) := other "not-evaluable" why; primLines := pl; primBad := primBad + b; continue
    primLines := primLines.push (record "prim" n.toString [("status", "compared")])
    prims := prims + 1
    for k in [0:cases] do
      let args ← (ks.toList.mapM fun k => genK k 0).run' (G.seedAt seed s!"{n}#{k}")
      if let some g := guard then
        let ok := match (do let vs ← args.mapM (materialize 1000); g vs : M Bool).run {} with | .ok (b, _) => b | .error _ => false
        unless ok do t := { t with skipped := t.skipped + 1 }; continue
      let hand := leanRun p args
      if hand matches .error _ then t := { t with skipped := t.skipped + 1 }; continue
      let (t', l) := compare t "prim" n.toString k args hand (leanRun lp args) false
      t := t'
      if let some l := l then lines := lines.push l
  for l in lines do IO.println l
  for l in primLines do IO.println l
  for (f, why) in uncovered do IO.println (record "uncovered" f.toString [("reason", why)])
  let ok := t.differ == 0 && fns > 0 && prims > 0 && primBad == 0
  IO.println (record "summary" "" [("functions", toString fns), ("primitives", toString prims), ("cases", toString t.cases),
    ("same", toString t.same), ("differ", toString t.differ), ("refused", toString t.refused), ("skipped", toString t.skipped),
    ("uncovered", toString uncovered.size), ("prims_uncovered", toString primBad), ("plant", toString plant), ("verdict", if ok then "ok" else "fail")])
  return if ok then 0 else 1

def run (io : Hpl.Io.Ctx) (file : System.FilePath) (plant : Bool) (cases : Nat) (seed : UInt64) : IO UInt32 := do
  io.withFrontend file fun _ env => do
    withEnv (← Driver.loadPrivate io env) (check plant cases seed)

end Hpl.SemCheck
