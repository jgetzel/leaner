module

public import Hpl.Pass.Unique
public import Hpl.Pass.PassM
import Hpl.Driver.Miss
import Hpl.Pass.Report

public section

open Lean

namespace Hpl.Explain

private def fuseOutcome : Fuse.Outcome → String
  | .kept w => s!"kept\t{w.render}"
  | .unpaired => "unpaired"
  | .fused worker counted => s!"fused\t{(worker.map toString).getD "inline"}{if counted then "\tcounted up from its bound" else ""}"
  | .inPlace x => s!"in place\tx_{x}"
  | .joined x => s!"joined\tx_{x}"
  | .sliced x => s!"sliced\tx_{x}"

def fuseLine : Fuse.Event → String
  | .site s => s!"fuse\t{s.caller}\tx_{s.x}\t{s.producer}\t{(s.consumer.map toString).getD "-"}\t{fuseOutcome s.outcome}"
  | .read n p c o => s!"fuse-read\t{n}\t{fuseOutcome o}\t{p}\t{(c.map toString).getD "-"}"
  | .noRead n => s!"fuse-read\t{n}\tkept\tno site of the native's Lean code met a producer or consumer"
  | .zip n g z => s!"fuse\t{n}\t-\t{g}\t-\tin place\t{z}"
  | .forward caller fn tn step => s!"fuse\t{caller}\t{fn}\tforward\tthe backward fold over {tn} has an associative step {step} with a unit: the list is folded forward"
  | .bounded caller fn tn => s!"fuse\t{caller}\t{fn}\tbounded\tthe backward fold over {tn} recurses on the list while the stack has room, then folds the rest as an array"
  | .fuelOut => "fuel-out\tfuse\t-"

private def constevalReason : ConstEval.Reason → String
  | .text message => message.replace "\n" " "
  | .collision n => s!"the once `{n}` has the name of a library function, a library body or an original declaration"
  | .noLiteral t => s!"no literal of type {t.show}"
  | .panics => "panics"
  | .prints => "prints"
  | .moduleBytes limit => s!"module size budget ({limit} bytes) spent"
  | .moduleSteps share => s!"module step budget leaves {share} steps per counted run"

def constevalDetail (a : ConstEval.Attempt) : String :=
  let run := s!"steps={a.steps} run={if a.counted then "counted" else "uncounted"}"
  match a.status with
  | .baked bytes objects => s!"baked bytes={bytes} objs={objects} {run}"
  | .fuel => s!"kept {run} why=out of fuel"
  | .kept why => s!"kept {run} why={constevalReason why}"

def eventLines : Pipeline.Events → Array String
  | .consteval es => es.map fun e => s!"consteval\t{e.name}\t{constevalDetail e.attempt}"
  | .fuse es => es.map fuseLine
  | .closure es => es.map fun
    | .fuelOut => "fuel-out\tclosure\t-"
    | .site caller x r =>
      let detail := match r with
        | .kept g why => s!"{(g.map toString).getD "?"}\tkept\t{Miss.closureDetail why}"
        | .direct g n => s!"{g}\tdirect\targs={n}"
        | .guarded g fixed applied => s!"{g}\tguarded\tfixed={fixed} applied={applied}"
        | .flat sig n => s!"?\tflat\tsig={sig} args={n}"
      s!"closure\t{caller}\tx_{x}\t{detail}"
  | .callpat es => es.map fun e =>
    let detail := match e.outcome with
      | .kept why => s!"kept\t{Miss.callPatDetail why}"
      | .specialised copy => s!"specialised\tcopy={copy}"
    s!"callpat\t{e.caller}\tx_{e.x}\t{e.callee}\t{detail}\tpattern={e.pattern}"
  | .argproj es => es.map fun
    | .fieldUnread f x g => s!"argproj\t{f}\tx_{x}\t{g}\tkept\t{Miss.argProjDetail}"
    | .projected f x g cp n => s!"argproj\t{f}\tx_{x}\t{g}\tprojected\tcopy={cp}{if n == 0 then "" else s!"\treads={n}"}"
  | .late es => es.map fun
    | .kept f w why => s!"late\t{f}\t{w}\tkept\t{Miss.lateDetail why}"
    | .split f w u => s!"late\t{f}\t{w}\tsplit\tthe walk runs before x_{u} is consumed"
  | .version es => es.map fun
    | .unpacked f xs copy => s!"range\t{f}\tunpacked\t{", ".intercalate (xs.map fun x => s!"x_{x}")}\tinto {copy}"
    | .escapes f x => s!"range\t{f}\tkept\tx_{x}\tescapes (stored, returned or passed to code outside the program)"
    | .versioned f detail => s!"version\t{f}\t{detail}"
    | .kept f why => s!"version\t{f}\tnone\t{Miss.versionDetail why}"
  | .refcell report => report.events.map fun e =>
    let line := match e with
      | .fuelOut => "fuel-out\trefcell\t-"
      | .call f x g cn => s!"refcell\t{f}\tx_{x}\tcall\tcallee={g}\tcopy={cn}"
      | .localCell f x ty => s!"refcell\t{f}\tx_{x}\tprivate\tcell={ty.show}"
      | .kept f x why => s!"refcell\t{f}\tx_{x}\tkept\t{Miss.refCellDetail why}"
    if report.undone then s!"{line}\t{Miss.refCellUndone}" else line
  | .counters es => es.map fun
    | .cloneCall f => s!"hoist\t{f}\tcounter\t-\tkept\t{Miss.cloneCallDetail}"
    | .narrowed f x => s!"hoist\t{f}\tcounter\tx_{x}\tusize\tevery self call passes a narrowed value"
    | .join f x jp => s!"hoist\t{f}\tcounter\tx_{x}\tusize\tjoin point {jp}: every jump passes a narrowed value or the parameter"
    | .seeded f x => s!"hoist\t{f}\tcounter\tx_{x}\tusize\tseeded, every self call passes it unchanged or narrowed"
  | .hoistUnique es => (es.map fun
    | .kept f x why => s!"hoist\t{f}\tunique\tx_{x}\tkept\t{why.text}"
    | .hoisted f x => s!"hoist\t{f}\tunique\tx_{x}\thoisted\tone exclusivity test per loop entry, writes in the loop unchecked"
    | .reserve f x pushes b => s!"hoist\t{f}\treserve\tx_{x}\thoisted\tpushes<={pushes}*(x_{b}-counter), room tested once per loop entry, push without capacity test").qsort (· < ·)
  | .take es => es.map fun
    | .shadowed fn => s!"take\t{fn}\t-\tkept\tarray=-\tparameters and binders are not distinct"
    | .kept fn x a why => s!"take\t{fn}\tx_{x}\tkept\tarray=x_{a}\t{why}"
    | .taken fn x a jps reads => s!"take\t{fn}\tx_{x}\ttaken\tarray=x_{a}\tjps={jps}\treads={reads}"
  | .redirect es => es.map fun
    | .sent caller g n copy => s!"libcall\t{caller}\t{g}\tsent\t{n}\t{copy}"
    | .kept caller g n why => s!"libcall\t{caller}\t{g}\tkept\t{n}\t{why}"
  | .inline _ es => es.map fun
    | .kept caller g why => s!"inline\t{caller}\t{g}\tkept\t{why}"
    | .inlined caller g n => s!"inline\t{caller}\t{g}\tinlined\tsize={n}"
    | .fuelOut caller => s!"fuel-out\tinline\t{caller}"
    | .grown c g n limit loop => s!"inline-grown\t{c}\tfor={g}\texpanded={n}>{limit}\t{if loop then "loop" else "any"}"

private def reason (f : Report.Finding) : Option (String × String) :=
  match f.tag with
  | .uniq => some ("copy", "tests the target's count at run time: updates in place when it is 1, copies the whole object when it is shared")
  | .alloc => some ("alloc", "allocates a new object" ++ (if f.alloc && (f.code matches .let _ _ _ (.reuse ..) _) then " (reuse: only when the reset cell was shared)" else ""))
  | .box => if f.alloc then some ("alloc", "allocates a box for an unboxed scalar or struct") else none
  | .unbox => if f.alloc then some ("alloc", "allocates an unboxed contiguous array from its boxed form") else none
  | .conv => if f.alloc then some ("alloc", "converts between hpl's layout and Lean's, allocating one object (a struct) or one per element (a list, an array)") else none
  | .reset => some ("reuse", "reuses the released cell if its count is 1, otherwise allocates a new one")
  | .inc => some ("count", "increments a reference count: the value is used again after being passed on, so it is shared from here")
  | .dec => some ("count", "decrements a reference count; frees the object when this was the last reference")
  | .bignum => some ("alloc", "an arbitrary-precision operation: allocates when the result leaves the small-number range")
  | _ => none

def renderWith (posOf : Name → String) (ures : Unique.Result) (p : Program) (json : Bool) (shows : Name → Bool := fun _ => true) : Array String := Id.run do
  let mut out := #[]
  let mut seen : NameSet := {}
  for d in p.decls do
    seen := seen.insert d.name
  let mut names : Array Name := #[]
  for f in ures.facts do
    if !names.contains f.fn && shows f.fn then names := names.push f.fn
  for fn in names do
    let pos := posOf fn
    for f in ures.facts.filter (·.fn == fn) do
      let id := s!"{fn}@{f.node}.x_{f.var}"
      let nm := if f.name.isEmpty then s!"x_{f.var}" else f.name
      out := out.push <|
        if json then (Json.mkObj (([("record", "var"), ("pos", pos), ("fn", fn.toString), ("node", s!"F@{f.node}"), ("id", id), ("var", s!"x_{f.var}"),
          ("name", nm), ("state", f.kind), ("why", f.why)] : List (String × Json)) ++ (match f.origin with | none => [] | some o => [("reason_id", Json.str (DiagId.shared o.text).text), ("reason_node", Json.str s!"F@{f.originNode}")] : List (String × Json)))).compress
        else s!"{pos} var {id} x_{f.var} {if f.name.isEmpty then "-" else f.name} {f.kind} {f.why}{match f.origin with | none => "" | some o => s!" [{(DiagId.shared o.text).text} {fn}@{f.originNode}]"}"
  for (d, _, fs) in Report.findings p do
    unless shows d.name do continue
    let pos := posOf d.name
    for f in fs do
      let some (may, why) := reason f | continue
      out := out.push <|
        if json then (Json.mkObj [("record", "site"), ("pos", pos), ("fn", d.name.toString), ("site", f.site), ("kind", f.kind), ("may", may),
          ("where", f.where_), ("detail", f.detail), ("why", why)]).compress
        else s!"{pos} site {f.site} {f.kind} may-{may} {f.where_} {why}{if f.detail.isEmpty then "" else s!" ({f.detail})"}"
  return out

end Hpl.Explain
