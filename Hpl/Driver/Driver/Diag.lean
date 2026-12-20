module

public import Hpl.Driver.Mid
public import Hpl.Driver.Driver.Source
import Hpl.Front.IRUtil
import Lean.Meta.Basic

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

private def nodeKey : Hpl.Code → Option Name
  | Hpl.Code.let _ _ _ (.call g _) _ | Hpl.Code.let _ _ _ (.prim g _) _ => some (Report.srcName g)
  | Hpl.Code.let _ t _ (.ctor cidx size usize ssize _) _ | Hpl.Code.let _ t _ (.reuse _ cidx size usize ssize _ _) _ => do
    guard (size + usize + ssize != 0)
    let (induct, _) ← t.key.spine?
    return Report.ctorKey induct cidx
  | Hpl.Code.let _ _ _ (.op (.arr ..) _) _ => some `aop
  | Hpl.Code.let _ _ _ (.op o _) _ => o.name?.map Report.srcName
  | _ => catchall% none

private def srcOrder (bools : Std.HashSet Var) (acc : Array Hpl.Code) (c : Hpl.Code) : Array Hpl.Code :=
  Code.walk (fun acc c fc => match fc with
    | .let _ _ _ _ k => k (acc.push c)
    | .jp _ _ _ b k => b (k acc)
    | .cases x alts d =>
      let acc := if bools.contains x.var && alts.map (·.1) == [0, 1] then alts.foldr (fun a acc => a.2 acc) acc
        else alts.foldl (fun acc a => a.2 acc) acc
      match d with | some a => a acc | none => acc
    | .inc _ _ k | .dec _ k => k acc
    | .jmp .. | .ret _ | .unreachable => acc) acc c

def attachSrcs (src : SrcInfo) (p : Hpl.Program) : Hpl.Program := Id.run do
  if src.calls.isEmpty then return p
  let origins := p.decls.map fun d => src.ranges.declOf? d.name
  let mut ranges : Array (Name × DeclarationRange) := #[]
  for (n, r) in origins.filterMap id do
    unless ranges.any (·.1 == n) do ranges := ranges.push (n, r)
  let le (a b : Position) := a.line < b.line || (a.line == b.line && a.column ≤ b.column)
  let mut apps : Std.HashMap Name (Std.HashMap Name (Array (Nat × Nat))) := {}
  for (k, at_) in src.calls do
    let inner := ranges.foldl (fun (b : Option (Name × DeclarationRange)) r =>
      if le r.2.pos at_ && le at_ r.2.endPos && (b.all fun b => le b.2.pos r.2.pos) then some r else b) none
    if let some (m, _) := inner then
      apps := apps.insert m ((apps.getD m {}).alter k fun a => some ((a.getD #[]).push (at_.line, at_.column)))
  return p.withDecls ((p.decls.zip origins).map fun (d, o) => Id.run do
    let some (m, _) := o | return d
    let some ks := apps[m]? | return d
    let mut seen : Std.HashMap Name Nat := {}
    let mut out : Array (Var × Src) := #[]
    let bools : Std.HashSet Var := (Unique.nodes 1 d.body).foldl (fun s (_, c) => match c with
      | .let x t _ _ _ => if t.lay matches .bool | .u8 then s.insert x else s
      | .jp _ ps _ _ _ => ps.foldl (fun s (p, t) => if t.lay matches .bool | .u8 then s.insert p else s) s | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => s)
      (d.params.foldl (fun s (p, t) => if t.lay matches .bool | .u8 then s.insert p else s) {})
    for c in srcOrder bools #[] d.body do
      let (some k, .let x ..) := (nodeKey c, c) | continue
      let i := seen.getD k 0
      seen := seen.insert k (i + 1)
      if let some (l, col) := (ks.getD k #[])[i]? then out := out.push (x, { fn := m, line := l, col })
    return d.setSrcs (Std.HashMap.ofList out.toList))

def renderDiag (file : String) (json : Bool) (posOf : Name → String) (d : Diag) (prog : Option Hpl.Program := none) : String :=
  let exprPos : Option String := do
    let some dn := d.node | none
    let some fd := prog.bind (·.decl? d.fn) | none
    let ns : List (Nat × Hpl.Code) := Unique.nodes 1 fd.body
    let callee := nodeKey
    let defOf (x : Var) : Option (Nat × Hpl.Code) := ns.find? fun (p : Nat × Hpl.Code) => match p.2 with | Hpl.Code.let y .. => y == x | _ => false
    let step : Hpl.Code → Option (Nat × Hpl.Code)
      | Hpl.Code.ret x => defOf x.var
      | Hpl.Code.let _ t _ (.conv c x) _ => match c.kind t.key with
        | .box | .unbox | .retag => defOf x.var
        | .rebox | .natBox | .natSmall | .reshape => none
      | _ => catchall% none
    let some (n0, c0) := ns.find? fun (m, _) => m == dn | none
    let some (_, c) := (if (callee c0).isSome then some (n0, c0) else
        (step c0).bind fun (n1, c1) => if (callee c1).isSome then some (n1, c1) else step c1) | none
    let .let x .. := c | none
    (fd.srcs.lookup x).map fun s => s!"{file}:{s.line}:{s.col}"
  let pos := exprPos.getD (posOf d.fn)
  let posKind := if exprPos.isSome then "expr" else "decl"
  let fix := d.fix
  let node := d.label
  if json then
    let fj := Json.mkObj (("kind", Json.str fix.kind) :: fix.fields.map fun (k, v) => (k, Json.str v))
    (Json.mkObj [("fix", fj), ("fn", d.fn.toString), ("hint", (d.hint.map Json.str).getD Json.null), ("id", d.id.text),
      ("msg", d.msg), ("node", node), ("other", (d.other.map fun (n, w) => Json.mkObj [("node", n), ("what", w)]).getD Json.null),
      ("pos", pos), ("pos_kind", posKind), ("record", "diag"), ("severity", d.severity.text),
      ("var", (d.var.map fun (ir, n) => Json.mkObj [("ir", ir), ("name", (n.map Json.str).getD Json.null)]).getD Json.null)]).compress
  else
    let other := (d.other.map fun (n, _) => s!" (other site: {n})").getD ""
    s!"{pos}: {d.severity.text}[{d.id.text}] {node}: {d.msg}{other}; fix: {fix.render}{(d.hint.map (s!"; hint: {·}")).getD ""}"

def resolveDiag (d : Diag) : CoreM Diag := do
  let fix ← match d.fix with
    | .annotate decl param ty => do
      let some ci := (← getEnv).find? decl.toName | pure d.fix
      let mut t := ci.type
      let mut ty := ty
      while true do
        let .forallE b dom body _ := t | break
        if b.toString == param then
          ty := s!"({← Meta.MetaM.run' (Meta.ppExpr dom.consumeMData)})"
          break
        t := body
      pure (.annotate decl param ty)
    | f => pure f
  return { d with fix }

def renderDiags (file : String) (json : Bool) (unname : Name → Name) (ds : List Diag)
    (ctx : Option Hpl.Program := none) : CoreM (List String) := do
  let ranges ← readPositions (ds.toArray.map (unname ∘ (·.fn)))
  let posOf := ranges.position file ∘ unname
  ds.mapM fun d => return renderDiag file json posOf (← resolveDiag d) ctx

private def oneLine (s : String) : String :=
  String.ofList (s.toList.foldl (fun (acc : List Char × Bool) c =>
    if c.isWhitespace then (if acc.2 then acc else (' ' :: acc.1, true)) else (c :: acc.1, false)) ([], false)).1.reverse

def renderRefused (file : String) (json : Bool) (rs : Array (Name × Fail)) : CoreM String := do
  let names := rs.foldl (fun ns (n, f) => match f with
    | .annot _ fn .. => ns.push fn.toName
    | .cannot .. => ns.push n
    | .target bad _ => bad.foldl (fun ns (g, _) => ns.push g.toName) ns) #[]
  let posOf := (← readPositions names).position file
  let diags := rs.filterMap fun (_, f) => match f with
    | .annot id fn msg rm _ => some (renderDiag file json posOf { id, fn := fn.toName, msg, fix := .remove fn none rm })
    | _ => none
  let mut lines : Array String := #[]
  for (n, f) in rs do
    match f with
    | .annot .. => pure ()
    | .cannot fn w => lines := lines.push s!"{posOf n}: {n}: {oneLine (if fn == toString n then w else f.text)}"
    | .target bad tgt => for (g, w) in bad do lines := lines.push s!"{posOf g.toName}: {g}: {oneLine w} (for {tgt})"
  let counts := (if diags.isEmpty then [] else [s!"{diags.size} uniqueness error(s)"]) ++ (if lines.isEmpty then [] else [s!"{lines.size} function(s) hpl cannot compile"])
  return "\n".intercalate (diags ++ lines).toList ++ s!"\nhpl: {", ".intercalate counts}; nothing written"

def renderFailure (diag : String × Bool) (f : Fail) : CoreM String :=
  renderRefused diag.1 diag.2 #[(f.fnName, f)]

def renderOpen (file : String) (json : Bool) (posOf : Name → String) (modName : Name) (r : Closed.Rec) : String :=
  let pos := if r.fn.isAnonymous then s!"{file}:1" else posOf r.fn
  let fn := if r.fn.isAnonymous then modName.toString else r.fn.toString
  if json then
    (Json.mkObj ([("record", Json.str s!"open-{r.kind}"), ("pos", Json.str pos), ("fn", Json.str fn)] ++ r.fields.map fun (k, v) => (k, Json.str v))).compress
  else
    s!"{pos} open-{r.kind} {fn}" ++ String.join (r.fields.map fun (k, v) => s!" {k}={v}")

end Hpl.Driver
