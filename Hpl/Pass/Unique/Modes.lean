module

public import Hpl.Pass.UniqueTypes
import Hpl.Front.CodeKit
import Hpl.Front.IR.Names
import Hpl.Pass.Unique
open Gear

public section

namespace Hpl.Unique

open Std

def structComps (t : Ty) : List Bool := match t with
  | .struct _ { fields := [a, b], .. } => [a.2.holds, b.2.holds]
  | _ => []

def structSpine (c : ModeCx) (t : Place.TL) : List Spine := match t.lay with
  | .struct _ r@{ fields := [a, b], .. } => [a, b].map fun (s, ft) =>
    if ft == .obj then
      ((c.keys.keyAt t.key (some r.cidx) s t.lay).bind (objectSpine? c.keys)).getD []
    else ft.spine c.adts []
  | _ => []

private def arrayMode (t : Ty) (use : Nat → Bool) : Option Mode := do
  let .struct _ r := t | none
  let cs := r.fields.zipIdx.map fun ((_, ty), i) => (ty matches .arr _) && use i
  guard (cs.any id)
  if cs.length == 2 then return { comps := cs }
  return { fields := cs.zipIdx.filterMap fun (b, i) => if b then some i else none }

def modesDepth : Nat := 3

structure MPath where
  fs : List Nat := []
  below : Bool := false
  deriving BEq, Hashable, Ord, Inhabited

def MPath.push (i : Nat) (π : MPath) : MPath :=
  if π.fs.length + 1 > modesDepth then { fs := (i :: π.fs).take modesDepth, below := true } else { π with fs := i :: π.fs }

def MPath.text (π : MPath) : String :=
  (if π.fs.isEmpty then "ε" else ".".intercalate (π.fs.map toString)) ++ (if π.below then "+" else "")

inductive MEdge where
  | push (i : Nat)
  | same
  | conv
  | pop (j : Nat)

def MEdge.apply : MEdge → MPath → Option MPath
  | .push i, π => some (π.push i)
  | .same, π => some π
  | .conv, π => some (if π.fs.isEmpty then π else { fs := [], below := true })
  | .pop j, π => match π.fs with
    | [] => some π
    | i :: r => if i == j then some { π with fs := r } else none

abbrev MDem := Var × MPath × Bool

structure ModeSum where
  excl : VarSet := {}
  target : VarSet := {}
  whole : VarSet := {}
  fields : HashMap Var (List Nat) := {}
  paths : HashMap Var (List MPath) := {}
  deriving Inhabited

def ModeSum.add (s : ModeSum) : MDem → ModeSum
  | (x, π, ex) =>
    let s := if ex then { s with excl := s.excl.insert x, paths := s.paths.insert x (π :: s.paths.getD x []) } else s
    let s := if ex && π.fs.isEmpty && !π.below then { s with target := s.target.insert x } else s
    match π.fs with
    | [] => { s with whole := s.whole.insert x }
    | i :: _ => if (s.fields.getD x []).contains i then s else { s with fields := s.fields.insert x ((s.fields.getD x []) ++ [i]) }

inductive OwnershipDemand where
  | report
  | transfers
  | both
  deriving BEq

inductive ModeQuery where
  | uses
  | ownership (fixed : Lean.Name → Bool) (demand : OwnershipDemand)

def ModeQuery.propagates (q : ModeQuery) (f : Lean.Name) (p : Decl.Param) : Bool :=
  match q with
  | .uses => true
  | .ownership fixed _ => !(fixed f && p.borrowed)

private structure ModeGraph where
  ids : HashMap Var Nat := {}
  back : Array (List (Nat × MEdge)) := #[]
  seeds : Array (Nat × Bool) := #[]
  indirect : Array (Nat × Bool) := #[]
  pushes : Nat := 0

private def ModeGraph.node (g : ModeGraph) (x : Var) : Nat × ModeGraph :=
  let (old, ids) := g.ids.getThenInsertIfNew? x g.back.size
  match old with
  | some i => (i, { g with ids })
  | none => (g.back.size, { g with ids, back := g.back.push [] })

private def ModeGraph.link (g : ModeGraph) (i : Nat) (y : Var) (e : MEdge) : ModeGraph :=
  let (j, g) := g.node y
  { g with back := g.back.modify i ((j, e) :: ·), pushes := if e matches .push _ then g.pushes + 1 else g.pushes }

private def ModeGraph.edge (g : ModeGraph) (x y : Var) (e : MEdge) : ModeGraph :=
  let (i, g) := g.node x
  g.link i y e

private def ModeGraph.seed (g : ModeGraph) (x : Var) (ex : Bool) (indirect := false) : ModeGraph :=
  let (i, g) := g.node x
  if indirect then { g with indirect := g.indirect.push (i, ex) }
  else { g with seeds := g.seeds.push (i, ex) }

private def ModeGraph.visit (params : HashMap Lean.Name (List (Option Nat))) (es : HashMap Lean.Name ExtFn)
    (structs : VarSet) (report transfer : Bool) (g : ModeGraph) (c : Code) : ModeGraph := Id.run do
  let mut graph := g
  match c with
  | .let x t _ e _ =>
    let natConv := match e with
      | .conv c _ => let k := c.kind t.key; k == .natBox || k == .natSmall
      | _ => catchall% false
    if let .call g ys := e then
      if let some ps := params[g]? then
        for y in ys, i in ps do
          if let some i := i then graph := graph.link i y.var .same
      else
        for y in ys do
          if structs.contains y.var then graph := graph.seed y.var false
      return graph
    let ext := match e with
      | .prim f _ => es[f]?
      | .op (.clo o@(.call _)) _ => some o.ext
      | _ => catchall% none
    let rs : List Own := match ext with
      | some ex => roles ex
      | none => if let .op o _ := e then (opRoles o).getD [] else []
    let imported := transfer && ext.any fun ex => ex.kind matches .hpl ..
    for (o, r) in e.operands do
      let y := o.var
      match r with
      | .part (.obj i) | .sub _ i => graph := graph.edge x y (.push i)
      | .alias | .conv .retag => graph := graph.edge x y .same
      | .conv .unbox => if !natConv then graph := graph.edge x y .conv
      | .conv .box | .conv .reshape =>
        if !natConv then
          graph := graph.edge x y .conv
          if structs.contains y then graph := graph.seed y false
      | .elem j => graph := graph.edge x y (.pop j)
      | .field sl =>
        if let .obj j := sl then graph := graph.edge x y (.pop j)
        if structs.contains y then graph := graph.seed y false
      | .arg (.op (.arr op _)) j =>
        if op.writeArg == some j then graph := graph.seed y true
        else if structs.contains y then graph := graph.seed y false
      | .arg (.prim _) j | .arg (.op _) j =>
        if imported && rs[j]? == some .owned then
          graph := graph.seed y true (indirect := true)
        if rs[j]? == some .target then graph := graph.seed y true
        else if structs.contains y then graph := graph.seed y false
      | .captured =>
        if structs.contains y then graph := graph.seed y false
        if transfer then graph := graph.seed y true (indirect := true)
      | .token | .moved _ => if structs.contains y then graph := graph.seed y false
      | .part (.usize _) | .part (.scalar ..) | .conv .natSmall | .conv .natBox | .conv .rebox | .read | .arg (.call _) _ => pure ()
  | .ret x => if report then graph := graph.seed x.var false
  | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. | .dec .. => pure ()
  return graph

private abbrev Demands := TreeSet (MPath × Bool) lexOrd.compare

private structure ModeWork where
  seen : Array Demands
  pending : Array (Nat × MPath × Bool) := #[]

private def ModeWork.add (w : ModeWork) (i : Nat) (π : MPath) (ex : Bool) : ModeWork :=
  let (paths, seen) := w.seen.swapAt! i {}
  let (old, paths) := paths.containsThenInsert (π, ex)
  { seen := seen.set! i paths, pending := if old then w.pending else w.pending.push (i, π, ex) }

private def ModeGraph.solve (g : ModeGraph) (seen : Array Demands) (roots : Array (Nat × Bool)) : Array Demands :=
  let init := roots.foldl (fun w (i, ex) => w.add i {} ex) ({ seen } : ModeWork)
  let expand (s : ModeWork) : Fix.Step ModeWork := Id.run do
    let mut w := { s with pending := #[] }
    for (i, π, ex) in s.pending do
      for (j, e) in g.back[i]! do
        if let some π' := e.apply π then
          w := w.add j π' (ex && !((e matches .pop _) && π.fs.isEmpty))
    return Fix.Step.ofChanged w (!w.pending.isEmpty)
  let paths := 2 * (g.pushes + 1) ^ modesDepth
  (Fix.iterate expand (g.back.size * paths * 2 + 1) init).settled.1.seen

def analyzeModes (p : Program) (q : ModeQuery) :
    HashMap Lean.Name ModeSum × HashSet (Lean.Name × Var) := Id.run do
  let report := match q with
    | .uses => true
    | .ownership _ demand => demand != .transfers
  let transfer := match q with
    | .uses => false
    | .ownership _ demand => demand != .report
  let ds := p.declMap
  let es : HashMap Lean.Name ExtFn := p.extMap
  let mut params : HashMap Lean.Name (List (Option Nat)) := {}
  let mut vars : HashMap Lean.Name (HashMap Var Nat) := {}
  let mut formals := 0
  for d in p.decls do
    let mut ids := vars.getD d.name {}
    vars := vars.erase d.name
    let mut ps := []
    for a in d.formals.reverse do
      if q.propagates d.name a then
        let (old, next) := ids.getThenInsertIfNew? a.x formals
        ids := next
        if old.isNone then
          ps := some formals :: ps
          formals := formals + 1
          continue
      ps := none :: ps
    if ds.contains d.name then params := params.insert d.name ps
    vars := vars.insert d.name ids
  let mut graph : ModeGraph := { back := .replicate formals [] }
  for d in p.decls do
    graph := { graph with ids := vars.getD d.name {} }
    vars := vars.erase d.name
    let structs : VarSet := if !report then {} else
      d.foldBinders (fun s x t => if isStruct t.lay then s.insert x else s.erase x) {}
    graph := d.body.fold (ModeGraph.visit params es structs report transfer) graph
    for (q, x) in RC.jumpPairs {} d.body do graph := graph.edge q x .same
    vars := vars.insert d.name graph.ids
  let seen := graph.solve (.replicate graph.back.size {}) graph.seeds
  let mut out : HashMap Lean.Name ModeSum := {}
  if report then
    for (f, xs) in vars do
      let mut s : ModeSum := {}
      for (x, i) in xs do
        for (π, ex) in seen[i]! do s := s.add (x, π, ex)
      unless s.whole.isEmpty && s.fields.isEmpty do out := out.insert f s
  let mut transfers : HashSet (Lean.Name × Var) := {}
  if transfer then
    let seen := graph.solve seen graph.indirect
    for (f, xs) in vars do
      for (x, i) in xs do
        if i < formals && seen[i]!.any (fun (π, ex) => ex && (!π.fs.isEmpty || π.below)) then
          transfers := transfers.insert (f, x)
  return (out, transfers)

def modes (p : Program) (fixed : Lean.Name → Bool) : HashMap Lean.Name ModeSum :=
  (analyzeModes p (.ownership fixed .report)).1

def transfersOf (p : Program) (fixed : Lean.Name → Bool) : HashSet (Lean.Name × Var) :=
  (analyzeModes p (.ownership fixed .transfers)).2

def targetsOf (ms : HashMap Lean.Name ModeSum) : HashSet (Lean.Name × Var) :=
  ms.fold (init := {}) fun s f m => m.target.fold (fun s x => s.insert (f, x)) s

def writtenOf (p : Program) (ms : HashMap Lean.Name ModeSum) : HashMap (Lean.Name × Var) (List Nat) :=
  p.decls.foldl (init := {}) fun out d =>
    let m := ms.getD d.name {}
    d.formals.foldl (init := out) fun out p =>
      let x := p.x
      match p.tl.lay with
      | .struct _ { fields := fs, .. } => out.insert (d.name, x) ((List.range fs.length).filter fun i => m.whole.contains x || (m.fields.getD x []).contains i)
      | _ => out

def exclFieldsOf (ms : HashMap Lean.Name ModeSum) (f : Lean.Name) (x : Var) : List Nat :=
  ((ms.getD f {}).paths.getD x []).foldl (init := []) fun out π => match π.fs with
    | i :: _ => if out.contains i then out else out ++ [i]
    | [] => out

def modeRecords (p : Program) (ms : HashMap Lean.Name ModeSum) : Array String :=
  p.decls.foldl (init := #[]) fun out d =>
    let m := (ms[d.name]? <|> (RC.variantSource? d).bind (ms[·]?)).getD {}
    d.formals.foldl (init := out) fun out p =>
      let (x, t) := p.binder
      if m.excl.contains x && !p.borrowed then
        out.push s!"mode\t{d.name}\tx_{x}\texclusive\t{",".intercalate ((m.paths.getD x []).map (·.text)).mergeSort}"
      else if t.lay.isObj then out.push s!"mode\t{d.name}\tx_{x}\t{if p.borrowed then "borrowed" else "owned"}\t-"
      else out

def spineT (adts : List AdtInfo) (t : Ty) (m : Mode) : List (List (Nat × List Nat)) :=
  match t.spine adts (m.spine.headD []) with | [] => [] | r => [r]

def offSpine (sp : List (List (Nat × List Nat))) (fs : List Nat) : List Nat := match sp with
  | [r] => let rs := (r.filter (!·.2.isEmpty)).map (·.2); if rs.isEmpty then fs else fs.filter fun i => !rs.all (·.contains i)
  | _ => fs

def fixSpine (adts : List AdtInfo) (t : Ty) (m : Mode) : Mode :=
  if m.unique then { m with spine := spineT adts t m }
  else if m.comps.any id then
    let tys : List Ty := match t with | .struct _ { fields := fs, .. } => fs.map (·.2) | _ => m.comps.map fun _ => t
    { m with spine := (m.comps.zip tys).zipIdx.map fun ((b, ft), i) => if b then ft.spine adts (m.spine.getD i []) else [] }
  else m

def wholeRefused (xt : Var × Place.TL) : Bool := xt.2.lay.isObj && !xt.2.copies

def paramMode (c : ModeCx) (d : Decl) (p : Decl.Param) : Option Mode := do
  let x := p.x
  let t := p.tl.lay
  let exported := c.exported d.name
  guard (!(exported && p.borrowed || wholeRefused p.binder))
  let components := Thunk.mk fun _ => c.components.get p.tl
  let copies (i : Nat) : Bool := components.get.copiesAt i
  let mask (cs : List Bool) : List Bool := cs.zipIdx.map fun (b, i) => b && copies i
  let inf := c.inferable d.name
  let ent := !inf && c.entryInferable d.name
  let m := p.mode.getD {}
  if ent && !p.borrowed && !p.uncopyable && !m.unique && (t matches .adt _) then
    let fs := c.xfs d.name x
    let ac := components.get.layout.arrays.zipIdx.map fun (b, i) => b && i < 32 && fs.contains i && copies i
    if ac.any id then
      return { unique := true, fields := (ac.zipIdx.filter (·.1)).map (·.2), comps := ac }
  let entArr := ent && !p.borrowed && c.tps.contains (d.name, x)
  let infU := inf && !p.borrowed && !(exported && p.uncopyable)
  if t.isObj && (infU || entArr || m.unique) then
    let sp := if infU || m.unique then spineT c.adts t m else []
    return { unique := true, fields := if infU && !m.unique then (offSpine sp (c.projs d x)).filter copies else [], spine := sp }
  if t.isObj || isStruct t then
    let comps := mask m.comps
    if flatComps comps then return { comps }
  guard (isStruct t)
  if inf && !exported then
    let comps := mask (structComps t)
    if flatComps comps then
      return { comps, spine := List.zipWith (fun s b => if b then s else []) (structSpine c p.tl) comps }
    return ← arrayMode t copies
  if inf then
    let written := c.wfs d.name x
    return ← arrayMode t fun i => written.contains i && copies i
  guard (ent && d.internal && !d.entry && !exported && !p.borrowed && !p.uncopyable)
  let exclusive := c.xfs d.name x
  arrayMode t fun i => exclusive.contains i && copies i

def annotGaps (prog : Program) : List Diag := Id.run do
  let components := prog.paramComponents
  let mut out : Array Diag := #[]
  let mut seen : Std.HashSet (Lean.Name × String) := {}
  for d in prog.decls do
    let fn := (d.made.head?.map (·.1)).getD d.name
    for p in d.formals do
      let xt := p.binder
      let x := xt.1
      let m := p.mode.getD {}
      let param := ((d.names.lookup x).map toString).getD s!"x_{x}"
      let whole := m.unique && wholeRefused xt
      let comps := (m.comps.zipIdx.filter fun (b, i) => b && !(components.get xt.2).copiesAt i).map (·.2)
      if (whole || !comps.isEmpty) && !seen.contains (fn, param) then
        seen := seen.insert (fn, param)
        let what := if whole then s!"parameter `{param}`" else s!"component(s) {comps} of parameter `{param}`"
        let site := s!"{fn}:x_{x}"
        let var : String × Option String := (s!"x_{x}", (d.names.lookup x).map toString)
        let msg := s!"`unique` on {what} of {fn} is not used: its type `{xt.2.key.render}` is one hpl does not describe yet, so it cannot tell that the run time can copy a shared value; the parameter gets a run-time exclusivity check instead"
        let fix : Diag.Fix := .text "no change needed for correct code; the annotation takes effect once hpl describes this type (task #2583)"
        let d : Diag := { id := .annotUndescribed, fn := fn, var := some var, site := some site, severity := Severity.warning, msg := msg, fix := fix }
        out := out.push d
  return out.toList

def resultMode (c : ModeCx) (d : Decl) : Mode :=
  let inf := c.inferable d.name
  let ent := !inf && c.entryInferable d.name
  let r := d.ret.lay
  if (inf || ent) && r.isObj then
    let sp := spineT c.adts r d.rmode; { unique := true, fields := offSpine sp (c.rneed.getD d.name []).mergeSort, spine := sp }
  else if (inf && !c.exported d.name || ent) && flatComps (structComps r) then { comps := structComps r, spine := structSpine c d.ret }
  else if inf || ent then (arrayMode r (fun _ => true)).getD (fixSpine c.adts r d.rmode)
  else fixSpine c.adts r d.rmode

def initDecl (c : ModeCx) (d : Decl) : Decl :=
  { d with noAlloc := false, formals := d.formals.map (fun p => { p with mode := paramMode c d p }), rmode := resultMode c d }

end Hpl.Unique
