module

public import Hpl.Driver.Miss
public import Hpl.Pass.UniqueTypes
import Hpl.Pass.Report
import Hpl.Front.Fresh
import Hpl.Pass.Unique
import Gear.Dedup
open Gear

public section

open Lean

namespace Hpl.Expect

structure Line where
  no : Nat
  fn : String
  limits : List (String × Nat)

private def keys : List String := ["alloc", "box", "uniq", "cat", "conv", "bignum", "lean-call"]

def parse (efile text : String) : Except String (Array Line) := do
  let mut out := #[]
  let mut n := 0
  for l in text.splitOn "\n" do
    n := n + 1
    let ws := ((l.splitOn "#").head!.replace "\t" " " |>.splitOn " ").filter (!·.isEmpty)
    let some fn := ws.head? | continue
    let mut ls := []
    for w in ws.tail do
      let (k, v) := match w.splitOn "<=" with
        | [k, v] => (k, v)
        | _ => match w.splitOn "=" with | [k, v] => (k, v) | _ => (w, "")
      if !((keys.contains k && w.contains '<') || (k == "miss" && !w.contains '<')) || v.toNat?.isNone then
        throw s!"{efile}:{n}: error[expect.syntax] `{w}`: write KEY<=N for KEY in {", ".intercalate keys}, or miss=N; fix: edit the line, `leaner FILE --report --expect-write` prints a valid one"
      ls := ls ++ [(k, v.toNat!)]
    out := out.push { no := n, fn, limits := ls }
  return out

private def stripCopy (p : Program) (n : Name) : Name :=
  Prim.base (((p.decl? n).map (·.origin)).getD n)

private def matches_ (p : Program) (fn : String) (n : Name) : Bool :=
  let k := stripCopy p n
  k.toString == fn || Report.shortName k == fn

private def copies (p : Program) (ok : Name → Bool) : List Decl :=
  let ds := p.decls.filter fun d => ok d.name && !d.isSlow
  let ws := ds.filter fun d => d.made.any (·.2.isHpl)
  if ws.isEmpty then ds else ws

private def hit (k : String) (event : Report.Event) (c : Code) : Bool :=
  if k == "cat" then c matches .let _ _ _ (.op (.cat _) _) _ else event.tag.name == k

private def vec (cx : Report.Cx) (c : Code) : Array Nat :=
  let ns := Report.nodeSites cx {} c
  (keys.map fun k => (ns.filter fun n => hit k n.1 c).length).toArray

private def costs (P : Report.Prog) (d : Decl) : Array Nat × Bool :=
  let fs := Report.findingsOf P d
  let st := (keys.map fun k => (fs.filter fun f => hit k f.event f.code).size).toArray
  if Report.isLoopDecl d then
    match Report.pathsWith (vec (Report.Cx.of P d)) d {} d.body with
    | some (_, hi) => (hi, true)
    | none => (st, false)
  else (st, false)

private def fixOf : String → String
  | "alloc" => "keep the value unique and update it in place, reuse a consumed cell, or build it outside the loop (`leaner FILE --explain` says why a value is shared)"
  | "box" => "keep the scalar unboxed: it crosses a boxed boundary here (closure, Lean-compiled call, polymorphic container)"
  | "uniq" => "the site tests exclusivity and copies a shared object: find the sharer with `leaner FILE --explain` (shared-by=), or annotate the value `unique`"
  | "cat" => "a whole-array operation per iteration: build the array with push instead of `++`/`reverse`"
  | "conv" => "keep the value in hpl's layout: call a function hpl compiles (the `for=` callee is Lean's) or match on the list yourself"
  | "bignum" => "use a fixed-width type, or let hpl narrow the Nat (give it a bound it can prove)"
  | "lean-call" => "call a function hpl compiles, or inline the callee"
  | _ => "read the miss records: `leaner FILE --report --only miss`"

private def diag (id fn msg fix : String) (site : Name) : Diag :=
  { id := .expect id, fn := site, site := some fn, msg, fix := .text fix }


private def goneFix : String := "mark it `@[noinline]`, or mark its caller"

private def fixOfFuse : Miss.Reason → String
  | .fuseEarlyExit => "make the consumer's step total and the loop run to the end (`fold` instead of `all`/`any`/`find?`), or make the producer's step total"
  | .fuseListLayout => "use an element type that is a list in Lean's layout (a `Nat`, not a scalar type hpl lays out inline), or build an `Array`"
  | .fuseUnpaired => "consume it with a fold, `map`, `filter` or `foldl` hpl fuses (`leaner FILE --explain` lists the rules' pairs), or accept the list and drop `@[fused]`"
  | _ => "read the fuse record: `leaner FILE --explain | grep '^fuse'`; the intermediate must be used once, by one fusible consumer"

def fusedCheck (p : Program) (emitted : Name → Bool) (marked : List Name) (fl : Array Fuse.Site) (inl : Array (Name × Name)) : Array Diag := Id.run do
  let mut ds := #[]
  for fn in dedup (marked.map (stripCopy p)) do
    let f := fn.toString
    let cs := copies p fun n => emitted n && stripCopy p n == fn
    if cs.isEmpty then
      let into := (inl.filter fun (_, c) => stripCopy p c == fn).map (toString ·.1) |>.toList |> dedup
      let msg := s!"@[fused] {f} is not emitted as its own function" ++ (if into.isEmpty then "" else s!"; inlined into {", ".intercalate into}")
      ds := ds.push { id := .fuseGone, fn := fn, site := some f, msg, fix := .text goneFix }
      continue
    let mine := fl.filter fun r => Prim.base r.origin == fn
    let fusedXs := mine.filterMap fun r => if r.outcome matches .fused .. then some r.x else none
    let mut seen : List (Var × Miss.Reason) := []
    let (unpaired, other) := mine.partition (·.outcome == .unpaired)
    for r in other ++ unpaired do
      if fusedXs.contains r.x then continue
      let consumer := (r.consumer.map Report.shortName).getD "-"
      let producer := Report.shortName r.producer
      let (reason, why) ← match r.outcome with
        | .unpaired => pure (Miss.Reason.fuseUnpaired, s!"no fusion rule takes {producer} into {consumer}")
        | .kept w =>
          let some reason := Miss.fuseReason w | continue
          pure (reason, w.render)
        | .fused .. | .inPlace .. | .joined .. | .sliced .. => continue
      if (reason == .fuseUnpaired && seen.any (·.1 == r.x)) || seen.contains (r.x, reason) then continue
      seen := (r.x, reason) :: seen
      let node := cs.findSome? fun d => (Unique.nodes 1 d.body).findSome? fun (n, c) => match c with | .let y .. => if y == r.x then some (n, d.name) else none | _ => none
      let msg := s!"the list or array built by {producer} and read by {consumer} is built; Fuse kept it: {why} ({reason.id})"
      let at_ := (node.map (·.2)).getD cs.head!.name
      ds := ds.push { id := .fuseKept, fn := at_, node := node.map (·.1), site := some f, msg, fix := .text (fixOfFuse reason) }
  return ds

def check (efile : String) (p : Program) (emitted : Name → Bool) (ls : Array Line) (ms : Array Miss.Miss) (inl : Array (Name × Name)) :
    Array Diag × Array String := Id.run do
  let P := Report.Prog.of p
  let mut ds := #[]
  let mut notes := #[]
  for l in ls do
    let cs := copies p fun n => emitted n && matches_ p l.fn n
    if cs.isEmpty then
      let into := (inl.filter fun (_, c) => matches_ p l.fn c).map (toString ·.1) |>.toList |> dedup
      let msg := if into.isEmpty then "hpl emits no function of this name: Lean inlined it (`@[inline]`), or it is not compiled by hpl; names are as `leaner FILE --report --only fn` prints them"
        else s!"not emitted as its own function; inlined into {", ".intercalate into}"
      ds := ds.push (diag "gone" l.fn msg (if into.isEmpty then "budget its caller, or drop the line" else s!"budget {into.head!} (or drop the line), or `noinline` {l.fn}") l.fn.toName)
      continue
    let cv := cs.map fun d => (d, costs P d)
    for (k, lim) in l.limits do
      if k == "miss" then
        let mine := ms.filter fun m => matches_ p l.fn m.fn
        if mine.size > lim then
          let m := mine[0]!
          ds := ds.push (diag "miss" l.fn s!"{mine.size} > {lim} misses; first: {m.pass.text} {m.reason.id} subject={m.subject}" (fixOf "miss") cs.head!.name)
        else if mine.size < lim then notes := notes.push s!"{efile}:{l.no}: note[expect.better] {l.fn}: miss {mine.size} < {lim}; tighten the budget"
        continue
      let i := (keys.findIdx? (· == k)).getD 0
      let (d, (v, loop)) := cv.foldl (fun (b : Decl × Array Nat × Bool) (d, c) => if c.1[i]! > b.2.1[i]! then (d, c) else b) cv.head!
      if v[i]! > lim then
        let fs := (Report.findingsOf P d).filter fun f => hit k f.event f.code
        let f := (fs.find? (·.loc == .iter)).getD fs[0]!
        let why : Option Miss.Pass := if k == "conv" then some .layout else if k == "alloc" then some .fuse else none
        let m := (ms.find? fun m => some m.pass == why && matches_ p l.fn m.fn).map fun m => s!"; miss {m.pass.text} {m.reason.id}"
        ds := ds.push (diag k l.fn s!"{v[i]!} > {lim} {if loop then "per iteration" else "in the function"}; site {f.site} {f.kind} {f.detail}{m.getD ""}" (fixOf k) d.name)
      else if v[i]! < lim then
        notes := notes.push s!"{efile}:{l.no}: note[expect.better] {l.fn}: {k} {v[i]!} < {lim}; tighten the budget"
  return (ds, notes)

def render (p : Program) (emitted shows : Name → Bool) (ms : Array Miss.Miss) : Array String := Id.run do
  let P := Report.Prog.of p
  let names := (p.decls.filter (fun d => emitted d.name && !d.isSlow) |>.map (Prim.base ·.origin) |>.filter shows).toArray.qsort (fun a b => a.toString < b.toString) |>.toList |> dedup
  let mut out := #[]
  for fn in names do
    let cs := copies p fun n => emitted n && stripCopy p n == fn
    let vs := cs.map fun d => (costs P d).1
    let mx := fun (i : Nat) => vs.foldl (fun a v => max a v[i]!) 0
    let miss := (ms.filter fun m => stripCopy p m.fn == fn).size
    out := out.push s!"{fn} {" ".intercalate ((keys.zip (List.range keys.length)).map fun (k, i) => s!"{k}<={mx i}")} miss={miss}"
  return out

end Hpl.Expect
