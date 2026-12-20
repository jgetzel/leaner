import SourceCheck.Env

open Lean Meta System

namespace SourceCheck.Views

def views : List Name := [`Hpl.Decl.wants, `Hpl.Decl.hints, `Hpl.Decl.slotMap]

def onceArgs (env : Environment) (f : Name) (n : Nat) : List Nat :=
  if [``Bind.bind, ``Option.bind, ``Option.map, ``Except.bind, ``Except.map, ``HOrElse.hOrElse, ``OrElse.orElse, ``Option.orElse, ``Option.getDM].contains f then [n - 1]
  else if f == ``dite then [3, 4]
  else if f == ``letFun then [3]
  else if let some m := Match.Extension.getMatcherInfo? env f then List.range' m.getFirstAltPos m.numAlts
  else if isCasesOnRecursor env f then match env.find? f.getPrefix with
    | some (.inductInfo i) => List.range' (i.numParams + i.numIndices + 2) n
    | _ => []
  else []

structure Hit where
  view : Name
  inv : Bool
  param : Bool

partial def go (env : Environment) (top : Nat) (depth : Nat) (k : Option Nat) (e : Expr) (out : Array Hit) : Array Hit :=
  match e.consumeMData with
  | .lam _ _ b _ => go env top (depth + 1) (some ((k.map (· + 1)).getD 1)) b out
  | .letE n _ v b _ =>
    let out := if n.toString.startsWith "__do_jp" then goOnce env top depth k v out else go env top depth k v out
    go env top (depth + 1) (k.map (· + 1)) b out
  | .proj _ _ s => go env top depth k s out
  | e@(.app ..) =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    let out := match f, args.back? with
      | .const c _, some d =>
        if !views.contains c then out else
        let inv := match k with
          | some n => !((List.range n).any d.hasLooseBVar)
          | none => false
        let param := match d.consumeMData with
          | .bvar j => j ≥ depth && j < depth + top
          | _ => false
        if inv || param then out.push { view := c, inv, param } else out
      | _, _ => out
    let once := match f with
      | .const c _ => onceArgs env c args.size
      | _ => []
    let out := match f with
      | .const .. => out
      | f => go env top depth k f out
    args.zipIdx.foldl (fun out (a, i) => if once.contains i then goOnce env top depth k a out else go env top depth k a out) out
  | _ => out
where
  goOnce (env : Environment) (top depth : Nat) (k : Option Nat) (e : Expr) (out : Array Hit) : Array Hit :=
    match e.consumeMData with
    | .lam _ _ b _ => goOnce env top (depth + 1) (k.map (· + 1)) b out
    | e => go env top depth k e out

partial def params (e : Expr) (acc : Array Expr) : Array Expr × Expr :=
  match e.consumeMData with
  | .lam _ t b _ => params b (acc.push t)
  | e => (acc, e)

def isConst (t : Expr) (n : Name) : Bool := t.consumeMData.isConstOf n

def want (m : Name) : Bool :=
  inDirs m

def scan (env : Environment) (m : Name) : CoreM (Array (Name × String × Nat × String)) := do
  let mut out := #[]
  for n in constsOf env m do
    if internal n || views.contains n then continue
    let some ci := env.find? n | continue
    unless ci matches .defnInfo _ do continue
    let some v := bodyOf env ci | continue
    let (ps, b) := params v #[]
    let keyed := ps.any (isConst · `Hpl.Var) && ps.any (isConst · `Hpl.Decl)
    let hits := go env ps.size 0 none b #[]
    let o ← owner n
    for h in hits do
      if h.param && keyed then
        out := out.push (privateToUserName o, fileOf m, ← lineOf o, s!"takes a variable and builds {h.view} of its Decl parameter, so every call with another variable rebuilds the whole-decl view; build the view once at the caller and pass it, or read the binder's own TL")
      else if h.inv then
          out := out.push (privateToUserName o, fileOf m, ← lineOf o, s!"builds {h.view} inside a function it passes on (a loop body or callback) from a Decl bound outside it, so the whole-decl view is rebuilt on every call; bind it once before the function")
  return out

def report (w : World) (o : Opts) : IO Report := do
  let envs ← w.roots o layout.treeRoots
  let (mods, missing) ← selected o envs want
  let mut occ := #[]
  for (m, env) in mods do
    occ := occ ++ (← core env (scan env m))
  let mut bad := missing
  let mut seen : Std.HashSet String := {}
  for (name, f, line, msg) in occ do
    let s := s!"{f}:{line}: {name} {msg}"
    if seen.contains s then continue
    seen := seen.insert s
    bad := bad.push s
  return { errors := bad, ok := s!"{mods.size} modules, no whole-decl view is rebuilt per variable" }

end SourceCheck.Views
