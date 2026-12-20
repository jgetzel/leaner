import SourceCheck.Env

open Lean Meta System

namespace SourceCheck.Escapes

def attached : List String := ["implemented_by", "extern"]
def classes : List String := ["dangerous", "opaque", "outside"]

def usedTokens : List (List Name × String) :=
  [([`unsafeCast], "unsafeCast"), ([`ptrEq, `ptrEqList], "ptrEq"), ([`ptrAddrUnsafe, `withPtrAddrUnsafe], "ptrAddrUnsafe"),
   ([`unsafeBaseIO, `unsafeIO, `unsafeEIO], "unsafeIO"), ([`Lean.ofReduceBool, `Lean.ofReduceNat], "ofReduceBool"),
   ([`sorryAx], "sorry"), ([`lcProof], "lcProof")]

def leanCtorIdx (env : Environment) (n : Name) : Bool :=
  match n with
  | .str t "ctorIdx" => (env.find? t matches some (.inductInfo _)) && Compiler.getImplementedBy? env n == some (n ++ `_impl)
  | _ => false

def leanOwn (env : Environment) (n : Name) : Bool :=
  leanCtorIdx env n || match n with
  | .str m "_impl" => leanCtorIdx env m
  | _ => false

def usedOf (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

structure Computed where
  types : NameSet := {}
  cast : NameSet := {}

def computedOf (env : Environment) (ns : Array Name) : Computed :=
  ns.foldl (init := {}) fun c n =>
    if !Elab.ComputedFields.computedFieldAttr.hasTag env n then c
    else
      let t := n.getPrefix
      let usesCast := ((env.find? n).map fun ci => (usedOf ci).contains `unsafeCast).getD false
      { types := c.types.insert t, cast := if usesCast then c.cast.insert t else c.cast }

def computedType (env : Environment) (c : Computed) (n : Name) : Option (Name × Bool) :=
  let (y, over) := match n with
    | .str p "_override" => (p, true)
    | _ => (n, false)
  if Compiler.getImplementedBy? env y != some (y ++ `_override) then none
  else
    let t? : Option Name := match y with
      | .str t "casesOn" => some t
      | _ => match env.find? y with
        | some (.ctorInfo i) => some i.induct
        | _ => if Elab.ComputedFields.computedFieldAttr.hasTag env y then some y.getPrefix else none
    t?.bind fun t => if c.types.contains t then some (t, over) else none

def tokens (env : Environment) (cf : Computed) (ci : ConstantInfo) : Array String := Id.run do
  let n := ci.name
  let own := leanOwn env n
  let gen := computedType env cf n
  let mut ts : Array String := #[]
  if ci.isUnsafe && (Compiler.isUnsafeRecName? n).isNone && !own && gen.isNone then ts := ts.push "unsafe"
  if isExtern env n then ts := ts.push "extern"
  if let some t := Compiler.getImplementedBy? env n then
    if !own && gen.isNone && !(`_unsafe_rec).isSuffixOf t then ts := ts.push "implemented_by"
  if ci matches .axiomInfo _ then ts := ts.push "axiom"
  let used := usedOf ci
  if used.any (fun c => c.components.any fun s => (last s).startsWith "_nativeDecide") then ts := ts.push "native_decide"
  for (cs, tok) in usedTokens do
    if used.any (cs.contains ·) then
      let castOfLean := tok == "unsafeCast" && (gen.any fun (t, over) => over && !cf.cast.contains t)
      if !castOfLean then ts := ts.push tok
  return ts

structure Hit where
  file : String
  decl : String
  token : String
  line : Nat
  body : Bool

def scan (env : Environment) (m : Name) : CoreM (Array Hit) := do
  let mut out : Array Hit := #[]
  let cf := computedOf env (constsOf env m)
  for n in constsOf env m do
    let some ci := env.find? n | continue
    let ts := tokens env cf ci
    if ts.isEmpty then continue
    let o ← owner n
    let line ← lineOf o
    let body := (ci matches .defnInfo _) || (ci matches .thmInfo _)
    for t in ts do
      out := out.push { file := fileOf m, decl := (privateToUserName o).toString, token := t, line, body }
  return out

structure Entry where
  cls : String
  task : Option String
  line : Nat

def taskOk (s : String) : Bool :=
  s.startsWith "#" && s.length > 1 && (s.toList.drop 1).all Char.isDigit

def readAllow (path : String) : IO (Std.HashMap (String × String × String) Entry × Array (String × String × String) × Array String) := do
  let mut allow : Std.HashMap (String × String × String) Entry := {}
  let mut order : Array (String × String × String) := #[]
  let mut bad : Array String := #[]
  let ls ← readRaw path
  let mut n := 0
  for l in ls do
    n := n + 1
    if l.trimAscii.toString.isEmpty || l.startsWith "#" then continue
    match l.splitOn "\t" with
    | [f, d, t, c] | [f, d, t, c, _] =>
      let task := (l.splitOn "\t")[4]?
      if !classes.contains c then bad := bad.push s!"{path}:{n}: class {c} is not one of {", ".intercalate classes}"
      if allow.contains (f, d, t) then bad := bad.push s!"{path}:{n}: {f} {d} [{t}] listed twice"
      if c == "dangerous" && !(task.any taskOk) then
        bad := bad.push s!"{path}:{n}: {d} is dangerous and names no board task (#N) in its fifth field: file one, or remove the escape"
      if c != "dangerous" && task.isSome then bad := bad.push s!"{path}:{n}: only a dangerous entry names a board task"
      allow := allow.insert (f, d, t) { cls := c, task, line := n }
      order := order.push (f, d, t)
    | fs => bad := bad.push s!"{path}:{n}: want 4 tab-separated fields (file, declaration, token, class), and a board task #N fifth on a dangerous one; got {fs.length}"
  return (allow, order, bad)

def escWant (_ : Name) : Bool := true

def report (w : World) (o : Opts) : IO Report := do
  let allowPath := o.getD "--allow" layout.allow
  let envs ← w.roots o layout.treeRoots
  let (mods, missing) ← selected o envs escWant
  let mut hits : Array Hit := #[]
  for (m, env) in mods do
    hits := hits ++ (← core env (scan env m))
  let (allow, order, bad0) ← readAllow allowPath
  let mut bad := missing ++ bad0
  let mut seen : Std.HashMap (String × String × String) Hit := {}
  let mut keys : Array (String × String × String) := #[]
  for h in hits do
    if !seen.contains (h.file, h.decl, h.token) then
      seen := seen.insert (h.file, h.decl, h.token) h
      keys := keys.push (h.file, h.decl, h.token)
  keys := keys.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let pats : Array ((String × String × String) × String) := order.filterMap fun k =>
    if k.2.1.endsWith ".*" then some (k, String.ofList k.2.1.toList.dropLast) else none
  let entryOf (k : String × String × String) : Option ((String × String × String) × Entry) :=
    match allow[k]? with
    | some e => some (k, e)
    | none => pats.findSome? fun (pk, p) =>
      if pk.1 == k.1 && pk.2.2 == k.2.2 && k.2.1.startsWith p then (allow[pk]?).map (pk, ·) else none
  let mut used : Std.HashSet (String × String × String) := {}
  for k in keys do
    let some h := seen[k]? | continue
    let shape := h.body && attached.contains h.token
    if let some (pk, _) := entryOf k then used := used.insert pk
    match (entryOf k).map (·.2) with
    | none =>
      let why := if shape then " (DANGEROUS: on a definition with a body, so the proofs read the body and the binary runs other code)" else ""
      bad := bad.push s!"{h.file}:{h.line}: new escape [{h.token}] in {h.decl}{why}: remove it, or list it in {allowPath} with its class"
    | some e =>
      if shape && e.cls != "dangerous" then
        bad := bad.push s!"{allowPath}:{e.line}: {h.decl} [{h.token}] is on a definition with a body ({h.file}:{h.line}): its class is dangerous, not {e.cls}"
  let files := mods.map fun (m, _) => fileOf m
  for k in order do
    let some e := allow[k]? | continue
    if !used.contains k && (!o.scoped || files.contains k.1) then
      bad := bad.push s!"{allowPath}:{e.line}: {k.1} {k.2.1} [{k.2.2}] has no escape left: drop the entry"
  let cnt (c : String) : Nat := (order.filter fun k => (allow[k]?.map (·.cls)) == some c).size
  return { errors := bad,
           ok := s!"{keys.size} entries (declaration, token) in {mods.size} modules: " ++ " ".intercalate (classes.map fun c => s!"{c}={cnt c}") }

def reasons : List String := ["fuel", "io-loop", "nonterminating", "derived", "todo"]

def partialWant (m : Name) : Bool := inDirs m

def scanPartials (env : Environment) (m : Name) : CoreM (Array (Name × String × Nat)) := do
  let mut out : Array (Name × String × Nat) := #[]
  for n in constsOf env m do
    if internal n || !env.contains (Compiler.mkUnsafeRecName n) || !(env.find? n matches some (.opaqueInfo _)) then continue
    let o ← owner n
    out := out.push (privateToUserName o, fileOf m, ← lineOf o)
  return out

def partialsReport (w : World) (o : Opts) : IO Report := do
  let listPath := o.getD "--list" layout.partials
  let envs ← w.roots o layout.treeRoots
  let (mods, missing) ← selected o envs partialWant
  let mut occ : Array (Name × String × Nat) := #[]
  for (m, env) in mods do
    occ := occ ++ (← core env (scanPartials env m))
  let mut bad := missing
  let mut present : Std.HashSet String := {}
  if o.scoped then
    for (m, env) in mods do
      for n in constsOf env m do present := present.insert (privateToUserName n).toString
  let mut allow : Std.HashMap String (String × Nat) := {}
  let mut order : Array String := #[]
  let ls ← readRaw listPath
  let mut n := 0
  for l in ls do
    n := n + 1
    if l.trimAscii.toString.isEmpty || l.trimAscii.toString.startsWith "#" then continue
    match (l.splitOn " ").filter (· != "") with
    | [name, r] =>
      if !reasons.contains r then bad := bad.push s!"{listPath}:{n}: reason {r} is none of {", ".intercalate reasons}"
      else if let some (_, k) := allow[name]? then bad := bad.push s!"{listPath}:{n}: {name} is listed twice (line {k})"
      else
        allow := allow.insert name (r, n)
        order := order.push name
    | _ => bad := bad.push s!"{listPath}:{n}: want <name> <reason>, got {l}"
  let mut seen : Std.HashSet String := {}
  for (name, f, line) in occ do
    let s := name.toString
    if seen.contains s then continue
    seen := seen.insert s
    if !allow.contains s then
      bad := bad.push s!"{f}:{line}: partial def {s} is not on {listPath}: make it total, or list it with its reason ({", ".intercalate reasons})"
  for name in order do
    if !seen.contains name && (!o.scoped || present.contains name) then
      bad := bad.push s!"{listPath}:{(allow[name]?.map (·.2)).getD 0}: {name} is no partial def any more: delete the line (the count only goes down)"
  let by_ := reasons.map fun r => s!"{r} {(order.filter fun x => (allow[x]?.map (·.1)) == some r).size}"
  return { errors := bad, ok := s!"{seen.size} partial defs, all listed: {", ".intercalate by_}" }

end SourceCheck.Escapes
