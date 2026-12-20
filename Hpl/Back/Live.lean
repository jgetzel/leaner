module

public import Hpl.Back.C
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
import Hpl.Back.RtTable
public import Hpl.Base.Target

public section

namespace Hpl.Live
open Std

inductive Piece where
  | tops (ts : List C.Top)
  | text (t : String) (defs : List String := []) (refs : List String := [])
  deriving Inhabited

def Piece.print : Piece → String
  | .tops ts => String.join (ts.map (·.print))
  | .text t _ _ => t

def print (ps : List Piece) : String := String.join (ps.map (·.print))

def Piece.ren (r : C.Rename) : Piece → Piece
  | .tops ts => .tops (C.Top.renList r ts)
  | .text t ds rs => .text (r.text t) (ds.map r.sym) (rs.map r.sym)

def closedProgram (dead main : Bool) : Bool := !dead && main

structure Hdr where
  edges : Array (String × Array String) := #[]
  ndebug : Array (String × Array String) := #[]
  decls : Array String := #[]
  inline : Array String := #[]
  deriving Inhabited

def Hdr.table : Hdr := Id.run do
  let mut es : HashMap String (Array String) := {}
  let mut nd : HashMap String (Array String) := {}
  let mut ds : Array String := #[]
  let mut is : Array String := #[]
  for l in RtTable.text.splitOn "\n" do
    match l.splitOn "\t" with
    | ["H", f, g] =>
      es := es.insert f ((es.getD f #[]).push g)
      nd := nd.insert f ((nd.getD f #[]).push g)
    | ["A", f, g] => es := es.insert f ((es.getD f #[]).push g)
    | ["D", d] => ds := ds.push d
    | ["I", f] => is := is.push f
    | _ => pure ()
  return { edges := es.toArray, ndebug := nd.toArray, decls := ds, inline := is }

structure Env where
  defined : List C.Macro := []
  eqs : List (C.Macro × C.Macro) := []
  deriving Inhabited, BEq

def Env.holds (e : Env) (d : HashSet String) : C.Pp → Bool
  | .link _ => false
  | .defined m => d.contains m.spell || e.defined.contains m
  | .hasAttr _ | .hasBuiltin _ => true
  | .eq a b => e.eqs.contains (a, b) || e.eqs.contains (b, a)
  | .not p => !e.holds d p
  | .and a b => e.holds d a && e.holds d b

def Env.ofTarget (t : Target.Target) : Env :=
  let wide := t.bits == 64
  let platform : List C.Macro := match t with
    | .x86_64Linux | .aarch64Linux | .armv7Linux => [.linux, .elf, .glibc]
    | .wasm32Wasi => []
  { defined := [.clang, .gnu, .hasAttribute, .hasBuiltin, .leanMi] ++ platform ++
      (if wide then [.int128] else []) ++ (if t == .x86_64Linux then [.x86_64] else [])
    eqs := [(.byteOrder, .littleEndian)] ++ (if wide then [(.ptrMax, .u64Max)] else []) }

mutual
def Env.pickTop (e : Env) : C.Top → HashSet String → List C.Top × HashSet String
  | .ifs arms els, d =>
    let (out, d', taken) := e.pickArms d false arms d
    if taken then (out, d') else e.pickList els d
  | .define m, d => ([], d.insert m.spell)
  | .knob k _, d => ([], d.insert k.macro)
  | t@(.fnMacro m _), d => ([t], d.insert m.spell)
  | .attrMacro m _, d => ([], d.insert m.spell)
  | t@(.valueMacro x _), d => ([t], d.insert x)
  | t, d => ([t], d)
def Env.pickList (e : Env) : List C.Top → HashSet String → List C.Top × HashSet String
  | [], d => ([], d)
  | t :: ts, d =>
    let (a, d) := e.pickTop t d
    let (b, d) := e.pickList ts d
    (a ++ b, d)
def Env.pickArms (e : Env) (at_ : HashSet String) (taken : Bool) : List (C.Pp × List C.Top) → HashSet String → List C.Top × HashSet String × Bool
  | [], d => ([], d, taken)
  | (p, b) :: as, d =>
    if !taken && e.holds at_ p then
      let (out, d) := e.pickList b d
      (out, d, true)
    else e.pickArms at_ taken as d
end

structure Cfg where
  roots : Array String := #[]
  lib : Bool := false
  keepHdr : Bool := false
  kept : Array String := #[]
  abi : Array String := #[]
  shared : Bool := false
  hide : Bool := false
  early : Array (String × String) := #[]
  late : Array (String × String) := #[]
  env : Env := {}
  deriving Inhabited, BEq

inductive Kind where
  | fn | var | decl | blob | keep
  deriving BEq, Inhabited

structure Leaf where
  kind : Kind
  names : Array String := #[]
  refs : Array String := #[]
  stat : Bool := false
  weak : Bool := false
  root : Bool := false
  fixed : Bool := false
  deriving Inhabited

def Leaf.isDef (l : Leaf) : Bool := l.kind == .fn || l.kind == .var || (l.kind == .blob && !l.names.isEmpty)

private def pinned (l : C.Link) : Bool := l.attrs.any fun a => a == .used || a == .destructor

def leaf : C.Top → Leaf
  | .item (.fn f) _ => { kind := .fn, names := #[f.sym], refs := f.refs, stat := f.link.scope == .static, weak := f.link.attrs.contains .weak, root := pinned f.link }
  | .item (.proto l _ x _) _ =>
    match l.attrs.findSome? fun | .alias t => some t | _ => none with
    | some t => { kind := .fn, names := #[x], refs := #[t] }
    | none => { kind := .decl, names := #[x], stat := l.scope == .static }
  | .item (.global l _ x init) _ =>
    if l.scope == .extern then { kind := .decl, names := #[x] }
    else { kind := .var, names := #[x], refs := (init.map (C.Expr.ids · #[])).getD #[], stat := l.scope == .static, weak := l.attrs.contains .weak, root := pinned l }
  | .legacy _ xs rs _ => { kind := .blob, names := xs.toArray, refs := rs.toArray, root := xs.isEmpty, fixed := true }
  | .decl _ xs => { kind := .decl, names := xs.toArray, fixed := true }
  | .ext _ x => { kind := .decl, names := #[x] }
  | .asmProto l _ x _ _ => { kind := .decl, names := #[x], stat := l.scope == .static }
  | .fnMacro m b => { kind := .keep, names := #[m.spell], refs := b.ids }
  | .valueMacro x e => { kind := .keep, names := #[x], refs := e.ids #[] }
  | t => { kind := .keep, refs := t.refs }

structure Ren where
  early : HashMap String String
  late : HashMap String String

def Ren.of (c : Cfg) : Ren := { early := HashMap.ofList c.early.toList, late := HashMap.ofList c.late.toList }

def Ren.name (r : Ren) (x : String) : String := let y := r.early.getD x x; r.late.getD y y

def Ren.leaf (r : Ren) (l : Leaf) : Leaf := { l with names := l.names.map r.name, refs := l.refs.map r.name }

def Ren.both (r : Ren) (xs : Array String) : Array String := xs.foldl (fun a x => let y := r.name x; if y == x then a.push x else (a.push x).push y) #[]

structure Tu where
  pieces : List Piece
  leaves : Array Leaf

def Tu.of (r : Ren) (ps : List Piece) : Tu :=
  { pieces := ps
    leaves := ps.foldl (fun a p => match p with
      | .tops ts => (C.Top.leavesList ts).foldl (fun a t => a.push (r.leaf (leaf t))) a
      | .text _ ds rs => a.push { kind := .blob, names := ds.toArray.map r.name, refs := rs.toArray.map r.name, root := true }) #[] }

abbrev Graph := HashMap String (Array String)

private def add (g : Graph) (n : String) (rs : Array String) : Graph := if rs.isEmpty then g else g.insert n (g.getD n #[] ++ rs)

def graph (r : Ren) (hdr : Hdr) (tus : Array Tu) : Graph := Id.run do
  let mut g : Graph := {}
  for (f, gs) in hdr.edges do g := add g (r.early.getD f f) (gs.map fun x => r.early.getD x x)
  for t in tus do
    for l in t.leaves do
      if l.kind == .decl then continue
      for n in l.names do g := add g n (l.refs.filter (· != n))
  return g

def reach (g : Graph) (seeds : Array String) : HashSet String := Id.run do
  let mut seen : HashSet String := {}
  let mut todo := seeds
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    for y in g.getD x #[] do
      unless seen.contains y do todo := todo.push y
  return seen

structure Plan where
  live : HashSet String
  global : HashSet String
  stat : HashSet String
  seeds : Array String
  hide : Bool

def plan (c : Cfg) (hdr : Hdr) (tus : Array Tu) (extra : Array Tu := #[]) : Plan := Id.run do
  let r := Ren.of c
  let hg : HashSet String := HashSet.ofArray (r.both (hdr.decls ++ (if c.keepHdr then c.abi else #[])))
  let roots := r.both c.roots
  let mut seeds := roots
  let mut global : HashSet String := HashSet.ofArray roots
  for t in tus do
    for l in t.leaves do
      if l.root then
        seeds := seeds ++ l.names ++ l.refs
        if l.isDef then global := global.insertMany l.names
      else if l.isDef && !l.stat then
        if c.lib || (c.shared && l.weak) || (c.keepHdr && l.names.any hg.contains) || l.names.any (·.startsWith "__wrap_") then
          seeds := seeds ++ l.names
          global := global.insertMany l.names
  let kept := r.both c.kept
  let g := graph r hdr (tus ++ extra)
  let live := reach g (seeds ++ kept)
  let keptOnly : HashSet String := if kept.isEmpty then {} else
    let own := reach g seeds
    tus.foldl (fun s t => t.leaves.foldl (fun s l =>
      if l.kind != .fn then s else l.names.foldl (fun s y => if live.contains y && !own.contains y then s.insert y else s) s) s) {}
  global := global.insertMany hg
  let mut cand : HashSet String := {}
  let mut blocked : HashSet String := {}
  for t in tus do
    for l in t.leaves do
      if l.kind == .keep || !l.names.any live.contains then continue
      if l.isDef then for y in l.names do if !global.contains y then cand := cand.insert y
      if l.root || l.fixed then blocked := blocked.insertMany l.names
  for t in tus do
    for l in t.leaves do
      if l.kind == .keep then continue
      if l.names.any cand.contains && !l.names.all cand.contains then blocked := blocked.insertMany l.names
  return { live, global, seeds, hide := c.hide, stat := cand.filter fun y => (c.hide || keptOnly.contains y) && !blocked.contains y }

mutual
def editTop (f : C.Top → List C.Top) : C.Top → List C.Top
  | .ifs arms els => [.ifs (editArms f arms) (editList f els)]
  | t => f t
def editList (f : C.Top → List C.Top) : List C.Top → List C.Top
  | [] => []
  | t :: ts => editTop f t ++ editList f ts
def editArms (f : C.Top → List C.Top) : List (C.Pp × List C.Top) → List (C.Pp × List C.Top)
  | [] => []
  | (p, b) :: as => (p, editList f b) :: editArms f as
end

private def static (l : C.Link) : C.Link := { l with scope := .static, attrs := l.attrs.filter (· != .weak) }

private def toStatic : C.Top → C.Top
  | .item (.fn f) c => .item (.fn { f with link := static f.link }) c
  | .item (.proto l r x ps) c => .item (.proto (static l) r x ps) c
  | .item (.global l t x i) c => .item (.global (static l) t x i) c
  | .ext t x => .item (.global { scope := .static } t x none)
  | .asmProto l r x ps lbl => .asmProto (static l) r x ps lbl
  | t => t

private def unexport (l : C.Link) : C.Link := if l.scope == .leanExport then { l with scope := .plain } else l

private def toPlain : C.Top → C.Top
  | .item (.fn f) c => .item (.fn { f with link := unexport f.link }) c
  | .item (.proto l r x ps) c => .item (.proto (unexport l) r x ps) c
  | .item (.global l t x i) c => .item (.global (unexport l) t x i) c
  | t => t

private def editable (l : Leaf) : Bool := l.kind != .keep && !l.root && !l.names.isEmpty

def emit (p : Plan) (r : Ren) (t : Tu) (local_ : Option (HashSet String)) : List Piece :=
  let f (top : C.Top) : List C.Top :=
    let l := r.leaf (leaf top)
    if !editable l then [top] else
    let liveL := match local_ with
      | some s => l.names.any s.contains
      | none => true
    if !l.names.any p.live.contains || !liveL then [] else
    match local_ with
    | some _ => if p.hide && !l.names.any p.global.contains then [toPlain top] else [top]
    | none => if !l.stat && !l.fixed && l.names.all p.stat.contains then [toStatic top] else [top]
  t.pieces.map fun | .tops ts => .tops (editList f ts) | q => q

def quiet : String :=
  "#pragma GCC diagnostic ignored \"-Wunused-function\"\n#ifdef __clang__\n#pragma GCC diagnostic ignored \"-Wunneeded-internal-declaration\"\n#endif\n"

private def promote (cross : HashMap String String) (ts : List C.Top) : List C.Top :=
  let link (l : C.Link) (n : String) := if l.scope == .static && cross.contains n then { l with scope := .hidden, inl := .plain } else l
  let edit : C.Top → List C.Top
    | .item (.fn f) c => [.item (.fn { f with link := link f.link f.sym }) c]
    | .item (.proto l r n ps) c => [.item (.proto (link l n) r n ps) c]
    | .item (.global l t n i) c => [.item (.global (link l n) t n i) c]
    | t => [t]
  C.Top.renList (.syms cross) (editList edit ts)

private def bridges (sfx : String) (parts : Array (Tu × HashSet String × HashSet String)) : HashMap String String := Id.run do
  let mut imported : HashSet String := {}
  for (_, defs, used) in parts do
    for n in used do
      unless defs.contains n do imported := imported.insert n
  let mut cross : HashMap String String := {}
  for (t, _, _) in parts do
    for l in t.leaves do
      if l.stat && l.isDef then
        for n in l.names do
          if imported.contains n then cross := cross.insert n s!"hpl_share_{sfx}_{n}"
  return cross

def runPieces (c : Cfg) (hdr : Hdr) (outs : Array (List Piece)) (split : Bool) (extra : Array (List Piece) := #[])
    (share : Option String := none) :
    HashSet String × Array (List Piece) :=
  let r := Ren.of c
  let tus := outs.map (Tu.of r)
  let p := plan c hdr tus (extra.map (Tu.of r))
  let pre : List Piece := if c.kept.isEmpty then [] else [.text quiet]
  if !split then (p.live, tus.map (pre ++ emit p r · none)) else
  let defs (t : Tu) : HashSet String := t.leaves.foldl (fun s l => if l.isDef then s.insertMany l.names else s) {}
  let indexed := tus.map fun t => (t, defs t)
  let ext : HashSet String := indexed.foldl (fun s (t, d) => t.leaves.foldl (fun s l => s.insertMany (l.refs.filter (!d.contains ·))) s) {}
  let shared (l : Leaf) : Bool :=
    if l.kind == .blob then l.names.any fun n => p.global.contains n || ext.contains n
    else !l.stat || (share.isSome && l.names.any ext.contains)
  let parts := indexed.map fun (t, defd) =>
    let seeds := t.leaves.foldl (fun a l =>
      if l.kind == .keep then a
      else if l.root then a ++ l.names ++ l.refs
      else if l.isDef && shared l && l.names.any p.live.contains then a ++ l.names
      else a) ((r.both (c.roots ++ c.kept)).filter defd.contains)
    (t, defd, reach (graph r hdr #[t]) seeds)
  let cross := (share.map (bridges · parts)).getD {}
  (p.live, parts.map fun (t, _, used) =>
    let kept := emit p r t (some used)
    pre ++ if cross.isEmpty then kept else kept.map fun | .tops ts => .tops (promote cross ts) | q => q)

def run (c : Cfg) (hdr : Hdr) (outs : Array (List Piece)) (split : Bool) : Array String :=
  (runPieces c hdr outs split).2.map print

structure Def where
  name : String
  root : Bool
  stat : Bool
  refs : Array String
  deriving Inhabited

def topDefs (r : Ren) (t : C.Top) : Array Def :=
  let ren (xs : Array String) : Array String := xs.map r.name
  t.leaves.foldl (fun a l => a ++ match l with
    | .item (.fn f) _ => #[{ name := r.name f.sym, root := f.link.scope != .static && f.link.inl == .plain, stat := f.link.scope == .static, refs := ren f.refs }]
    | .item (.global gl _ x (some e)) _ =>
      if gl.scope == .extern then #[] else #[{ name := r.name x, root := gl.scope != .static, stat := gl.scope == .static, refs := ren (e.ids #[]) }]
    | .item (.proto pl _ x _) _ => match pl.attrs.findSome? fun | .alias t => some t | _ => none with
      | some t => #[{ name := r.name x, root := pl.scope != .static, stat := pl.scope == .static, refs := #[r.name t] }]
      | none => #[]
    | .legacy _ xs rs gs => xs.toArray.map fun x => { name := r.name x, root := gs.contains x, stat := !gs.contains x, refs := ren rs.toArray }
    | .fnMacro m b => #[{ name := r.name m.spell, root := false, stat := true, refs := ren b.ids }]
    | .valueMacro x e => #[{ name := r.name x, root := false, stat := true, refs := ren (e.ids #[]) }]
    | _ => #[]) #[]

def defs (c : Cfg) (hdr : Hdr) (outs : Array (List Piece)) : Array Def :=
  let r := Ren.of c
  let ours := outs.foldl (fun a ps => (ps.foldl (fun (a, d) p => match p with
    | .tops ts => let (ts, d) := c.env.pickList ts d; (ts.foldl (fun a t => a ++ topDefs r t) a, d)
    | .text .. => (a, d)) (a, ({} : HashSet String))).1) #[]
  ours ++ hdr.ndebug.map fun (f, gs) => { name := r.early.getD f f, root := false, stat := true, refs := gs.map fun x => r.early.getD x x }

def live (c : Cfg) (hdr : Hdr) (outs : Array (List Piece)) : HashSet String :=
  let r := Ren.of c
  (plan c hdr (outs.map (Tu.of r))).live

end Hpl.Live
