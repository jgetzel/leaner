import SourceCheck.Env

open Lean Meta System

namespace SourceCheck.Lock

def bn (n : Name) : String := if n.hasMacroScopes then "_" else n.toString

def bi : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

partial def lvl : Level → String
  | .zero => "0"
  | .succ l => s!"S({lvl l})"
  | .max a b => s!"M({lvl a},{lvl b})"
  | .imax a b => s!"I({lvl a},{lvl b})"
  | .param n => n.toString
  | .mvar m => s!"?{m.name}"

def isMatcher (n : Name) : Bool := (last (privateToUserName n)).startsWith "match_"

def matcherValue? (env : Environment) (n : Name) : Option Expr :=
  if isMatcher n then (env.find? n).bind (·.value? (allowOpaque := true)) else none

partial def serWith (env : Environment) (anon : Bool) (acc : String) (e : Expr) : String :=
  let ser := serWith env anon
  let binder (n : Name) : String := if anon then "_" else bn n
  match e with
  | .bvar i => acc ++ s!"#{i} "
  | .fvar f => acc ++ s!"F{f.name} "
  | .mvar m => acc ++ s!"M{m.name} "
  | .sort l => acc ++ s!"S{lvl l} "
  | .const n ls =>
    match matcherValue? env n with
    | some v => serWith env true (acc ++ s!"W[{",".intercalate (ls.map lvl)}]( ") v ++ ") "
    | none => acc ++ s!"C{privateToUserName n}[{",".intercalate (ls.map lvl)}] "
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let args := if f.isConstOf `sorryAx && args.size ≥ 3 then (args.toList.eraseIdx 2).toArray else args
    args.foldl ser (ser (acc ++ "A( ") f) ++ ") "
  | .lam n t b i => ser (ser (acc ++ s!"L{binder n}{bi i} ") t) b
  | .forallE n t b i => ser (ser (acc ++ s!"P{binder n}{bi i} ") t) b
  | .letE n t v b nd => ser (ser (ser (acc ++ s!"E{binder n}{nd} ") t) v) b
  | .lit (.natVal k) => acc ++ s!"N{k} "
  | .lit (.strVal s) => acc ++ s!"T{s.quote} "
  | .mdata _ x => ser acc x
  | .proj s i x => ser (acc ++ s!"J{privateToUserName s}.{i} ") x

def ser (env : Environment) (acc : String) (e : Expr) : String := serWith env false acc e

def head (ci : ConstantInfo) : String := s!"{privateToUserName ci.name}.\{{",".intercalate (ci.levelParams.map toString)}}: "

def auxes (n : Name) (e : Expr) : CoreM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut work := e.getUsedConstants.toList
  while true do
    match work with
    | [] => break
    | c :: rest =>
      work := rest
      if seen.contains c || c == n || !(privateToUserName n).isPrefixOf (privateToUserName c) || isMatcher c then continue
      seen := seen.insert c
      unless internal c || (← owner c) == n do continue
      let some ci := env.find? c | continue
      if ci matches .thmInfo _ then continue
      out := out.push c
      if let some v := ci.value? (allowOpaque := true) then work := v.getUsedConstants.toList ++ work
  return out

def content (env : Environment) (ci : ConstantInfo) : CoreM String :=
  match ci with
  | .thmInfo _ | .axiomInfo _ => return ser env (head ci) ci.type
  | .inductInfo i => return Id.run do
    let mut s := s!"{head ci}{i.numParams} {i.numIndices} "
    for t in i.all do
      if let some (.inductInfo j) := env.find? t then
        s := ser env (s ++ s!"I{t} ") j.type
        for c in j.ctors do
          if let some cc := env.find? c then s := ser env (s ++ s!"K{c} ") cc.type
    return s
  | _ => do
    let some v := bodyOf env ci | return ser env (head ci) ci.type
    let mut s := ser env (ser env (head ci) ci.type) v
    for a in ← auxes ci.name v do
      if let some ac := env.find? a then
        s := ser env (s ++ s!"X{privateToUserName a} ") ac.type
        if let some av := ac.value? (allowOpaque := true) then s := ser env s av
    return s

def kindOf (env : Environment) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .defnInfo _ => if Meta.isInstanceCore env ci.name then "instance" else "def"
  | .inductInfo _ => if isClass env ci.name then "class" else if isStructure env ci.name then "structure" else "inductive"
  | _ => "other"

def lockWant (m : Name) : Bool :=
  layout.ofPass.isPrefixOf m || (layout.spec.isPrefixOf m && m != layout.spec) || layout.specs.isPrefixOf m || layout.gearSpecs.isPrefixOf m ||
  (m.getPrefix == layout.runtime && (last m).endsWith layout.machine)

def lockedDecl (env : Environment) (m : Name) (n : Name) : Bool :=
  lockWant m || layout.lockDecls.any fun d => privateToUserName n == d && modOf env d == some m

def records (scanned : Bool) (env : Environment) (m : Name) : CoreM (Array (Nat × String × String)) := do
  let mut out : Array (Nat × String × String) := #[]
  for n in constsOf env m do
    if !scanned && !lockedDecl env m n then continue
    let some ci := env.find? n | continue
    if internal n || (← owner n) != n then continue
    if env.find? n.getPrefix matches some (.ctorInfo _) then continue
    let some r ← findDeclarationRanges? n | continue
    let u := (privateToUserName n).toString
    out := out.push (r.range.pos.line, u, s!"{m}\t{kindOf env ci}\t{u}\t{hex16 (← content env ci).hash}")
  return out.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)

def report (w : World) (o : Opts) : IO Report := do
  let envs ← w.roots o layout.treeRoots
  let declMods : List Name := (envs.toList.flatMap fun (_, e) => layout.lockDecls.filterMap (modOf e ·)).eraseDups
  let (mods, missing) ← selected o envs fun m => lockWant m || declMods.contains m
  let mods := mods.qsort (·.1.toString < ·.1.toString)
  let mut lines := #[]
  for (m, env) in mods do
    lines := lines ++ (← core env (records (custom o && !o.scoped) env m)).map (·.2.2)
  return { lines, errors := missing, ok := s!"{lines.size} records of {mods.size} modules" }

end SourceCheck.Lock
