module

import Hpl.Pass.Nonblocking
import Hpl.Front.IRUtil
import Hpl.Pass.Report
import Hpl.Front.Par
import Hpl.Front.PrimSym
import Hpl.Pass.Unique
import Gear.Dedup
import Gear.Fix
public import Hpl.Base.Diag
public import Hpl.Front.IR.Decl
open Gear (dedup)
open Gear

public section

namespace Hpl.ParCheck

open Lean

private def effect (c : String) : Bool :=
  ["lean_io_", "lean_st_ref", "lean_dbg", "lean_mark_", "lean_runtime_", "lean_task", "lean_apply"].any (c.startsWith ·)

def sizePrim (f : Name) : Bool := (Prim.sizeFn? f).isSome || [`String.length, `String.utf8ByteSize].contains f

private def flowBound (r : List Decl) : Nat :=
  1 + (r.map (·.params.length)).sum

private def persistent (p : Program) (entry : Name) (r : List Decl) : List (Name × List Var) := Id.run do
  let stable (d : Decl) := RC.constBound (RC.constsOf p) {} d.body
  let mut seeds : List (Name × List Var) := r.map fun d =>
    (d.name, if d.name == entry then [] else (d.params.filter (·.2.lay.isObj)).map (·.1))
  let mut out : List (Name × List Var) := []
  for _ in [0:flowBound r] do
    out := r.map fun d => (d.name, (RC.frozenVars d ((seeds.lookup d.name).getD []) (stable d)).toList)
    let mut ns := seeds
    for d in r do
      let pv := (out.lookup d.name).getD []
      for c in Nonblocking.order d.body do
        if let .let _ _ _ (.call g xs) _ := c then
          if let some gd := r.find? (·.name == g) then
            if g != entry then
              let drop := (gd.params.zip xs).filterMap fun ((q, t), a) => if t.lay.isObj && !pv.contains a then some q else none
              ns := ns.map fun (n, qs) => if n == g then (n, qs.filter (!drop.contains ·)) else (n, qs)
    if ns.all (fun (n, qs) => ((seeds.lookup n).getD []).length == qs.length) then break
    seeds := ns
  return out

private abbrev Results := List (Name × List Nat)

private def sharedVars (p : Program) (d : Decl) (ps : List Var) (rs : Results) (pv : List Var := []) : List Var := Id.run do
  let nodes := Nonblocking.order d.body
  let jpOf := Code.joins d.body
  let round (sh : List Var) : Fix.Step (List Var) := Id.run do
    let s := sh
    let isSh (y : Var) := s.contains y
    let lets := nodes.filterMap fun
      | .let x t _ e _ =>
        let r := t.lay.holds && !pv.contains x && match e with
          | .var y | .proj _ y | .field _ y | .vfield _ _ y | .reset _ y _ | .reuse y .. => isSh y
          | .call g ys => match rs.lookup g with
            | none => ys.any (isSh ·.var)
            | some deps => deps.any fun i => ys[i]?.any (isSh ·.var)
          | .prim f ys => !sizePrim f && !((p.ext? f).bind Unique.entry? |>.any (·.res == .fresh)) && ys.any (isSh ·.var)
          | .op (.arr op _) ys => !(op matches .size | .usize | .small _) && ys.any (isSh ·.var)
          | .op o ys => !((Unique.opEntry? o).any (·.res == .fresh)) && ys.any (isSh ·.var)
          | .mk ys | .vmk _ ys | .ap _ ys => ys.any (isSh ·.var)
          | .pap .. => false
          | .conv cv y => match cv.kind t.key with
            | .unbox | .retag => isSh y
            | .box | .rebox | .natSmall | .natBox | .reshape => false
          | .lit .. | .ctor .. | .arith .. | .natCmp .. | .wide .. => false
        if r then some x else none
      | _ => none
    let jpsh := nodes.filterMap (fun | .jmp j as => some (j, as) | _ => none) |>.flatMap fun (j, as) =>
      ((jpOf.lookup j).getD []).zip as |>.filterMap fun ((q, t), a) => if t.lay.holds && isSh a && !pv.contains q then some q else none
    let next := dedup (ps ++ lets ++ jpsh)
    return if next.length == sh.length then .stop sh else .next next
  return (Fix.iterate round (nodes.length + (jpOf.map (·.2.length)).sum + 1) (ps.filter (!pv.contains ·))).settled.1

private def returnDeps (p : Program) (r : List Decl) : Results := Id.run do
  let all := r.map fun d => (d.name, d.params.zipIdx.filterMap fun ((_, t), i) =>
    if d.ret.lay.holds && t.lay.holds then some i else none)
  let round (rs : Results) : Fix.Step Results := Id.run do
    let next := (r.zip all).map fun (d, (_, deps)) =>
      let rets := d.body.collect fun | .ret x => [x.var] | _ => []
      (d.name, deps.filter fun i =>
        let seeds := d.params[i]?.toList.map (·.1)
        let sh := sharedVars p d seeds rs
        rets.any sh.contains)
    return if next == rs then .stop rs else .next next
  match Fix.iterate round (flowBound r) (r.map fun d => (d.name, [])) with
  | .converged rs => return rs
  | .fuelOut _ => return all

private def shared (p : Program) (entry : Name) (r : List Decl) (pvs : List (Name × List Var) := []) (seeds : Option (List Var) := none) :
    List (Name × List Var) × Results := Id.run do
  let sp : List (Name × List Var) := r.map fun d =>
    (d.name, if d.name != entry then [] else match seeds with
      | some s => s
      | none => d.params.filter (fun (x, t) => t.lay.holds && !d.nats.contains x) |>.map (·.1))
  let rs := returnDeps p r
  let round (sp : List (Name × List Var)) : Fix.Step (List (Name × List Var)) := Id.run do
    let mut nsp := sp
    for d in r do
      let sh := sharedVars p d ((sp.lookup d.name).getD []) rs ((pvs.lookup d.name).getD [])
      for c in Nonblocking.order d.body do
        if let .let _ _ _ (.call g xs) _ := c then
          if let some gd := r.find? (·.name == g) then
            let add := (gd.params.zip xs).filterMap fun ((q, t), a) => if t.lay.holds && sh.contains a then some q else none
            nsp := nsp.map fun (n, qs) => if n == g then (n, dedup (qs ++ add)) else (n, qs)
    return if nsp.all (fun (n, qs) => ((sp.lookup n).getD []).length == qs.length) then .stop sp else .next nsp
  return ((Fix.iterate round (flowBound r) sp).settled.1, rs)

private def diag (d : Decl) (site : Option String) (id : DiagId) (msg hint : String) (entry : Name) (what := "parMap/parRows") : Diag :=
  { id, fn := d.name, site, msg, hint := some hint,
    other := some (s!"{entry}@0", s!"{d.name} runs inside a parallel {if what == "parMap/parRows" then "chunk" else "job"} of {entry}"),
    fix := .remove entry.toString none what }

private def closureEffect (p : Program) (fn : Name) : Option (Name × String) :=
  (Par.region p fn).filterMap (fun g => p.decl? g) |>.findSome? fun d =>
    (Nonblocking.order d.body).findSome? fun
      | .let _ _ _ (.prim f _) _ => (p.ext? f).bind (fun e => match e.kind with | .standard c | .inline c => if effect c then some (f, c) else none | .lean .. | .hpl .. | .const .. | .static .. | .cffi .. => none)
      | _ => none

private def checkRegion (p : Program) (entry : Name) (seeds : Option (List Var) := none) (what := "parMap/parRows") : List Diag := Id.run do
  let mut out := []
  let r := (Par.region p entry).filterMap fun g => p.decl? g
  let pvs := persistent p entry r
  let (sp, rs) := shared p entry r pvs seeds
  let rp := Report.Prog.of p
  for d in r do
    let rcx := Report.Cx.of rp d
    let sh := sharedVars p d ((sp.lookup d.name).getD []) rs ((pvs.lookup d.name).getD [])
    let mut k := 0
    for c in Nonblocking.order d.body do
      let site := s!"{d.name}#{k}"
      k := k + (Report.nodeSites rcx {} c).length
      let err (id : DiagId) (msg hint : String) := diag d (some site) id msg hint entry what
      let parExt (x : Var) (holds : Bool) (f : Name) (kind : Option ExtKind) (en? : Option Unique.Entry) (ys : List Operand) : List Diag :=
        let on := ys.map (·.var) |>.filter sh.contains
        let passes := en?.any fun en => [Unique.Res.excl, .iff, .oob].contains en.res
        if (Prim.native? f).isSome || f == Par.frozenVal then []
        else if kind.any (· matches .lean _ | .hpl ..) && !on.isEmpty then
          [err .parCall s!"code of another module ({f}) is called at {site} on x_{on.head!}, which may be the array or a captured value; its count operations cannot be checked"
            "pass it only values the body computes, or compile the callee with hpl"]
        else if kind.any (· matches .cffi ..) then
          [err .parCall s!"the C function of {f} is called at {site}; it is not known to be thread-safe" "move the call out of the loop body"]
        else if let some c := kind.bind (fun | .standard c | .inline c => some c | .lean .. | .hpl .. | .const .. | .static .. | .cffi .. => none) |>.filter effect then
          [err .parEffect s!"{f} ({c}) at {site} is an effect whose order a parallel split changes" "move it out of the loop body"]
        else if holds && sh.contains x && !passes then
          [err .parCount s!"{f} at {site} returns a new reference into x_{on.headD 0}, which may be the array or a captured value: it incremented a count every chunk shares"
            "read only scalars out of captured values (a FloatArray, a ByteArray), or copy the value before the loop"]
        else []
      match c with
      | .inc x _ _ => if sh.contains x then
          out := out ++ [err .parCount s!"x_{x}'s count is incremented at {site}; it may be the array or a captured value, which every chunk holds"
            "read captured values without keeping them: pass them borrowed (@&), do not store or return them"]
      | .dec x _ => if sh.contains x then
          out := out ++ [err .parCount s!"x_{x} is released at {site}; it may be the array or a captured value, which every chunk holds"
            "read captured values without consuming them: pass them borrowed (@&)"]
      | .let x t _ e _ => match e with
        | .reset _ x _ => if sh.contains x then
            out := out ++ [err .parCount s!"x_{x} is reset at {site} (a count test, releases of its fields); it may be a captured value" "build a new value instead of updating a captured one"]
        | .pap fn _ .. => out := out ++ [match closureEffect p fn with
          | some (g, c) => err .parEffect s!"{g} ({c}), in the closure {fn} built at {site}, is an effect whose order a parallel split changes" "move it out of the loop body (`freeze` before the loop)"
          | none => err .parClosure s!"a closure is built or applied at {site}: lean_apply counts the values it captured"
              "call a named function instead of a function value inside the body"]
        | .ap .. => out := out ++ [err .parClosure s!"a closure is built or applied at {site}: lean_apply counts the values it captured"
            "call a named function instead of a function value inside the body"]
        | .prim f ys =>
          let ext := p.ext? f
          out := out ++ parExt x t.lay.holds f (ext.map (·.kind)) (ext.bind Unique.entry?) ys
        | .op (.arr op _) ys => if t.lay.holds && sh.contains x && !(op.writes || op matches .extract) then
            out := out ++ [err .parCount s!"an element read at {site} is a new reference into x_{(ys.map (·.var) |>.filter sh.contains).headD 0}, which may be a captured value: its count is incremented"
              "read only scalar elements out of captured arrays"]
        | .op o ys => out := out ++ (o.name?.map fun f => parExt x t.lay.holds f o.kind? (Unique.opEntry? o) ys).getD []
        | .conv cv y => match cv.kind t.key with
          | .unbox => if cv.held.holds && sh.contains y then
              out := out ++ [err .parCount s!"x_{y} is converted to hpl's layout at {site}; its fields' counts are incremented and it may be a captured value"
                "capture it in hpl's layout (compute it in the caller)"]
          | .box => if cv.held.holds && !(cv.held matches .obj) && sh.contains y then
              out := out ++ [err .parCount s!"x_{y} is converted to Lean's layout at {site}; its fields' counts are incremented and it may be a captured value"
                "keep it in hpl's layout: pass it only to functions hpl compiles"]
          | .rebox | .natSmall | .natBox | .retag | .reshape => pure ()
        | .lit .. | .var .. | .call .. | .ctor .. | .proj .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .reuse .. | .wide .. => pure ()
      | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable .. => pure ()
  return out

def checkEntry (p : Program) (entry : Name) (capture := true) : List Diag := Id.run do
  let some ed := p.decl? entry | return []
  let kind? := Par.kind? ed
  if capture && kind?.isNone then return []
  let n := ed.formals.length
  let ti := (kind?.map (·.target n)).getD n
  let mut out := []
  for (q, i) in ed.formals.zipIdx do
    let (x, t) := q.binder
    if !capture then break
    if i == ti || i + 2 >= n || !t.lay.holds || q.borrowed || t.facts.nat then continue
    out := out ++ [diag ed none .parCapture s!"x_{x}, a value the loop body captures, is owned by the chunk function: each chunk would release it"
      "capture only values the body reads (an array it indexes, a structure it projects), not one it consumes" entry]
  return out ++ checkRegion p entry

private def walked : Ty → Bool
  | .struct _ { fields := fs, .. } => fs.all fun f => walked f.2
  | .arr e => !e.holds
  | .sum _ | .adt _ => false
  | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .obj .. | .int .. | .u128 .. => true

private def checkJob (p : Program) (join entry : Name) (xs ys : List Var) (deepJobs : List (Name × Made) := []) : List Diag := Id.run do
  let some ed := p.decl? entry | return []
  let deep := ed.made.any fun m => deepJobs.contains m
  let mut out := []
  for (q, a) in ed.formals.zip xs do
    let (x, t) := q.binder
    if !t.lay.holds || q.borrowed then continue
    if ys.contains a then
      out := out ++ [diag ed none .parCapture s!"x_{x}, a value both jobs of {join} get, is owned by the job: it would release it while the other job reads it"
        "capture only values the jobs read (pass each job's own value as `a` or `b`)" join "LeanerPar.join"]
    else if deep && t.lay.isObj && !walked t.lay then
      out := out ++ [diag ed none .parJoinDeep s!"x_{x}, the job's own value with object fields, is in hpl's layout {repr t.lay}: the fork's walk does not enter it"
        "report this: the layout passes chose for a deep-unique own value" join "LeanerPar.join"]
    else if !deep && t.lay == .obj && t.want.any (· matches .arr _) then
      out := out ++ [diag ed none .parJoinDeep s!"x_{x}, the job's own array, is in Lean's layout: its elements are cells another value may hold"
        "make the element type @[unboxed]/@[c_layout] (hpl's contiguous layout)" join "LeanerPar.join"]
  let lent := ed.formals.filterMap fun q => if q.tl.lay.holds && q.borrowed && !q.tl.facts.nat then some q.x else none
  return out ++ checkRegion p entry (some lent) "LeanerPar.join"

def check (p : Program) (deepJobs : List (Name × Made) := []) : List Diag × Array String :=
  Par.sites p |>.foldl (fun (ds, log) (caller, callee) =>
    let (es, kind) : List Diag × String := match Par.callee? p callee with
      | some .join =>
        match (p.decl? callee).bind fun d => if Par.joinOf? p d then Par.jobCalls p d.body else none with
        | some ((_, j0, xs), (_, j1, ys)) => (checkJob p callee j0 (xs.map (·.var)) (ys.map (·.var)) deepJobs ++ checkJob p callee j1 (ys.map (·.var)) (xs.map (·.var)) deepJobs, "join")
        | none => ([], "join-serial")
      | some .rows => (checkEntry p callee, "rows")
      | _ => (checkEntry p callee, "map")
    (ds ++ es.filter (fun e => !ds.any fun d => d.id == e.id && d.fn == e.fn && d.site == e.site && d.msg == e.msg),
     log.push (if kind == "join-serial" then s!"par\t{caller}\t{callee}\tjoin\tserial"
       else s!"par\t{caller}\t{callee}\t{kind}\t{if es.isEmpty then "parallel" else s!"refused\t{es.length} error(s)"}"))) ([], #[])

end Hpl.ParCheck
