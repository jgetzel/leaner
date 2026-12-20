module

public import Hpl.Driver.Pipeline
public import Hpl.Base.Io
public import Hpl.Front.IR.Text
import Hpl.Driver.Driver.Diag
import Hpl.Driver.Explain

public section

namespace Hpl.PassRun
open Gear.Text Hpl Hpl.Pipeline Hpl.IRText
open Lean (Name NameSet)

structure Input where
  unbox : Bool := true
  lower : Option Nat := none
  flags : Flags := {}
  layout : Options.LayoutPolicy := {}
  facts : PassCache.Facts := {}
  pre : Driver.Pre := { fexts := [], vexts := [], hexts := [], bexts := [], planar := [] }
  outside : Outside := {}
  wantFacts : Bool := true
  defer : List String := []
  joins : List (Name × Option (List (Bool × Bool))) := []
  test : Options.TestOpts := {}
  p0 : List Decl := []
  facts0 : PassCache.Facts := {}
  hide : Fresh.Hide := {}
  start : String := ""
  outs : List (String × String) := []

def inputFields : List (Fld Input) :=
  [.txt "unbox" (·.unbox) ({ · with unbox := · }), .txt "lower" (·.lower) ({ · with lower := · }),
   .txt "flags" (·.flags) ({ · with flags := · }), .txt "layout" (·.layout) ({ · with layout := · }), .txt "facts" (·.facts) ({ · with facts := · }),
   .txt "pre" (·.pre) ({ · with pre := · }), .txt "outside" (·.outside) ({ · with outside := · }),
   .txt "wantFacts" (·.wantFacts) ({ · with wantFacts := · }), .txt "defer" (·.defer) ({ · with defer := · }),
   .txt "joins" (·.joins) ({ · with joins := · }),
   .txt "test" (·.test) ({ · with test := · }), .txt "p0" (·.p0) ({ · with p0 := · }),
   .txt "facts0" (·.facts0) ({ · with facts0 := · }), .txt "hide" (·.hide) ({ · with hide := · }),
   .txt "start" (·.start) ({ · with start := · }),
   .txt "outs" (·.outs) ({ · with outs := · })]

def Input.cfg (i : Input) (lib : LibTable) : Cfg :=
  { unbox := i.unbox, lower := i.lower, flags := i.flags, layout := i.layout, facts := i.facts, pre := i.pre, outside := i.outside, wantFacts := i.wantFacts,
    defer := i.defer, joins := Std.HashMap.ofList i.joins, p0 := i.p0, facts0 := i.facts0, lib }

def Input.ofCfg (c : Cfg) (t : Options.TestOpts) (hide : Fresh.Hide) : Input :=
  { unbox := c.unbox, lower := c.lower, flags := c.flags, layout := c.layout, facts := c.facts, pre := c.pre, outside := c.outside,
    wantFacts := c.wantFacts, defer := c.defer, joins := c.joins.toList,
    test := t, hide, p0 := c.p0, facts0 := c.facts0 }

def reach (p : Program) (roots : List Name) : Std.HashSet Name :=
  let m := p.declMap
  let rec go : Nat → List Name → Std.HashSet Name → Std.HashSet Name
    | 0, _, s => s
    | _ + 1, [], s => s
    | k + 1, n :: ns, s =>
      if s.contains n then go k ns s else
      match m[n]? with
      | some d => go k (d.body.callees ++ ns) (s.insert n)
      | none => go k ns s
  go (p.decls.foldl (fun a d => a + d.body.callees.length + 1) (roots.length + 1)) roots {}

def cut (keep : Name → Bool) (p : Program) (i : Input) : Program × Input :=
  let names := reach p (p.decls.filterMap fun d => if keep d.name then some d.name else none)
  (p.withDecls (p.decls.filter (names.contains ·.name)), { i with p0 := i.p0.filter (names.contains ·.name) })

private def inputFormat := "  format := 12\n"

def fileText (p : Program) (i : Input) : String :=
  let ls := fieldLines inputFields 1 i {}
  programText p ++ if ls.isEmpty then "" else "inputs\n" ++ inputFormat ++ render ls

def fileOf (s : String) : Except String (Program × Input) := do
  let (ptext, itext) := match s.splitOn "\ninputs\n" with
    | [a] => if s.startsWith "inputs\n" then ("", (s.drop 7).toString) else (a, "")
    | a :: rest => (a ++ "\n", "\ninputs\n".intercalate rest)
    | [] => ("", "")
  unless itext.isEmpty || itext.startsWith inputFormat do
    throw "incompatible pass recording format, capture the input again with -Z dump-input=PASS"
  let p ← programOf ptext
  let ls ← lines (itext.dropPrefix inputFormat).toString
  let (i, j) ← fieldsAt ls 1 inputFields 0 {}
  if let some l := ls[j]? then throw s!"inputs, line {l.no}: expected one of the fields {", ".intercalate (inputFields.map (·.name))} in this order"
  if let .error why := Program.ofData { decls := i.p0, drops := p.drops } then throw s!"inputs.p0: {why}"
  return (p, i)

structure Ran where
  passes : Array (String × Phase × Phase) := #[]
  log : Array String := #[]
  outs : Array (String × String) := #[]

def hooks (recorded : String → Option String) (stopBefore : Option String) (save : Bool) : Hooks (EStateM (Program × Array Snap) Ran) :=
  let log (n : String) (ls : Array String) : EStateM (Program × Array Snap) Ran Unit :=
    modify fun r => { r with log := r.log ++ ls.map (n ++ "\t" ++ ·) }
  { pass := log
    events := fun n es => log n (Explain.eventLines es)
    snap := fun _ => pure none
    unique := fun _ => pure #[],
    note := fun d => modify fun r => { r with log := r.log.push s!"note\t{d.fn}\t{d.msg}" },
    warn := fun ds => modify fun r => { r with log := r.log ++ ds.toArray.map fun d => s!"warn\t{d.fn}\t{d.msg}" },
    survey := fun _ => pure none, tick := fun _ => pure (),
    output := if !save then none else some fun n s => modify fun r => { r with outs := r.outs.push (n, s ()) }
    given := some fun n a b p snaps => do
      if stopBefore == some n then throw (p, snaps)
      modify fun r => { r with passes := r.passes.push (n, a, b) }
      return recorded n }

def runOn (lib : LibTable) (i : Input) (recorded : String → Option String) (p : Program) (stopBefore : Option String) (save : Bool) :
    Except Pipeline.Err (Program × Array Snap) × Ran :=
  let r : Run (EStateM (Program × Array Snap) Ran) := { h := hooks recorded stopBefore save, c := i.cfg lib, t := i.test }
  match ((r.passes i.hide p).run.run { on := true }).run {} with
  | .error stopped ran => (.ok stopped, ran)
  | .ok (res, tr) ran => (res.map fun q => (q.prog, tr.snaps), ran)

def listing : Array (String × Phase × Phase) :=
  (runOn .empty {} (fun _ => none) { decls := [] } none false).2.passes

def pos (n : String) : Nat := (listing.findIdx? (·.1 == n)).getD listing.size

def missing (i : Input) (ns : List String) (last : Nat) : Option String :=
  let dump := "dump an earlier input with leaner FILE.lean -o OUT.c -Z dump-input=PASS"
  (ns.findSome? fun n =>
    if !listing.any (·.1 == n) then some s!"no pass is named {n}; leaner pass list prints the names in pipeline order"
    else if pos n < pos i.start then some s!"{n} comes before {i.start}, the pass whose input the file records; {dump}"
    else none) <|>
  ((listing.take last).toList.findSome? fun (n, _) =>
    if ns.contains n || (i.outs.lookup n).isSome then none
    else some s!"the file records no output of {n}, which this run skips; include {n} in the run or {dump}")

def main (readFile : System.FilePath → IO String) (lib : LibTable) (names : String) (file? : Option String) (out : Option String) (disabled : List Knob) (exp : List Exp) :
    IO (UInt32 × Hpl.Io.Writes) := do
  let some file := file? | do
    for (n, a, b) in listing do IO.println ("\t".intercalate ["pass", n, s!"in={text a}", s!"out={text b}"])
    return (0, #[])
  let (p, i) ← match fileOf (← readFile file) with
    | .ok r => pure r
    | .error e => IO.eprintln s!"leaner pass: {file}: {e}"; return (1, #[])
  let ns := names.splitOn ","
  let last := ns.foldl (fun m n => max m (pos n)) 0
  if let some why := missing i ns last then
    IO.eprintln s!"leaner pass: {why}"
    return (2, #[])
  let i := { i with flags := { i.flags with disabled := i.flags.disabled ++ disabled, exp := i.flags.exp ++ exp } }
  let next := listing[last + 1]?.map (·.1)
  let (r, ran) := runOn lib i (fun n => if ns.contains n then none else i.outs.lookup n) p next out.isSome
  for l in ran.log do IO.eprintln (i.hide.str l)
  match r with
  | .error e =>
    match e with
    | .diags ds _ _ | .unique ds _ _ =>
      for d in ds do IO.eprintln (i.hide.str (Driver.renderDiag file false (fun _ => file) d))
    | .msg _ | .fail _ | .retry _ => pure ()
    IO.eprintln s!"leaner pass: {i.hide.str e.text}"
    return (1, #[])
  | .ok (prog, snaps) =>
    for (n, _, _) in ran.passes.filter (ns.contains ·.1) do
      match snaps.find? (·.name == n) with
      | some s =>
        IO.println s!"-- after {n}"
        IO.print (render (s.prog.decls.flatMap declLines))
      | none => IO.println s!"-- {n} left the program as it was"
    let some o := out | return (0, #[])
    let outs := listing.toList.filterMap fun (n, _) =>
      (ran.outs.find? (·.1 == n)) <|> i.outs.find? (·.1 == n)
    let data := fileText prog { i with start := next.getD "", outs }
    return (0, #[(o, .put data.toUTF8)])

end Hpl.PassRun
