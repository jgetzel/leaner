module

public import Hpl.Back.C
public import Hpl.Back.Live
public import Hpl.Back.EmitC.Chunks
public import Gear.CText
import Gear.Graph
open Gear

public section

namespace Hpl.Units
open Std (HashMap HashSet)

structure Unit where
  hash : String
  text : String
  syms : Array String := #[]
  refs : Array String := #[]
  deriving Inhabited, BEq

def live (main : Array String) (us : Array Unit) : Array Unit := Id.run do
  let owner : HashMap String Nat := us.zipIdx.foldl (fun m (u, i) => u.syms.foldl (fun m s => m.insert s i) m) {}
  let refs (xs : Array String) : List Nat := xs.foldl (fun a s => match owner.get? s with | some i => i :: a | none => a) []
  let ids := us.map fun u => refs u.refs
  let mut on := Array.replicate us.size false
  let mut todo := refs main
  for _ in [0:us.size * us.size + 1] do
    match todo with
    | [] => break
    | i :: rest =>
      todo := rest
      unless on[i]! do
        on := on.set! i true
        todo := ids[i]! ++ todo
  return us.zipIdx.filterMap fun (u, i) => if on[i]! then some u else none

structure Plan where
  head : String := ""
  names : HashMap String String := {}
  units : Array Unit := #[]
  moved : Lean.NameSet := {}
  dropped : Lean.NameSet := {}
  exported : List C.Fn := []
  deriving Inhabited

private def hiddenLink (l : C.Link) : C.Link := { l with scope := .hidden, inl := .plain }

private def placeless : C.Item → C.Item
  | .fn f => .fn { f with src := none }
  | i => i

private def hideItem : C.Item → C.Item
  | .fn f => .fn { f with link := hiddenLink f.link, src := none }
  | .proto l r x ps => .proto (hiddenLink l) r x ps
  | i => i

def hide (ns : Lean.NameSet) (u : C.CUnit) : C.CUnit :=
  { u with decls := u.decls.map fun o => if ns.contains o.name then { o with items := o.items.map hideItem, protos := o.protos.map hideItem, debug := none } else o }

def Plan.apply (p : Plan) (u : C.CUnit) : C.CUnit :=
  let gone := p.dropped.foldl (·.insert ·) p.moved
  let u := hide gone u
  { u with decls := u.decls.map fun o => if gone.contains o.name then { o with items := [] } else o }

def Plan.forwards (p : Plan) : List C.Item :=
  p.exported.flatMap fun f =>
    let u := p.names.getD f.sym f.sym
    let args := f.params.map (C.Expr.var ·.2)
    let body := if f.ret == .void then [C.Stmt.call none (.fn u) args, .retVoid] else [.retCall false (.fn u) args]
    [.proto (hiddenLink f.link) f.ret u f.params, .fn { f with locals := [], body, src := none }]

private def constObj : C.Ty → Bool
  | .const _ => true
  | .arrN t _ | .arr t => constObj t
  | _ => false

private def leafState : C.Top → Bool
  | .item (.fn f) _ => f.link.scope != .static && f.link.inl == .plain && !f.link.attrs.contains .weak
  | .item (.global l t _ init) _ =>
    let weak := l.attrs.contains .weak
    l.scope != .extern && ((l.scope == .static && !constObj t) || (init.isSome && l.scope != .static && !weak) || (l.attrs.contains .tls && !weak))
  | .legacy _ xs _ _ => !xs.isEmpty
  | _ => false

def stateful (ts : List C.Top) : Bool := ts.any fun t => t.leaves.any leafState

inductive Role where
  | cand
  | helper
  | pinned
  deriving BEq, Inhabited

private def topNames (t : C.Top) : List String :=
  t.leaves.flatMap fun
    | .typedef _ x | .structDef x .. | .vector _ x .. | .ext _ x | .valueMacro x _ | .asmProto _ _ x _ _ => [x]
    | .fnMacro m _ => [m.spell]
    | .decl _ xs => xs
    | l => l.syms

private structure Sel where
  g : Live.Graph
  names : Array (List String)

private def Sel.of (head : List Live.Piece) (items : Array (List C.Top)) : Sel :=
  let r := Live.Ren.of {}
  let g := Live.graph r {} #[Live.Tu.of r head]
  let g := items.foldl (fun g ts =>
    let is := ts.foldl (fun a t => a ++ t.names) #[]
    (ts.flatMap topNames).foldl (fun g n => g.insert n (g.getD n #[] ++ is)) g) g
  { g, names := items.map (·.flatMap topNames) }

private def Sel.on (s : Sel) (ids : HashSet String) : Array Bool :=
  let r := Live.reach s.g ids.toArray
  s.names.map fun ns => ns.isEmpty || ns.any r.contains

def dependencies (items : Array (List C.Top)) (roots : List C.Top) : Array Bool :=
  let sel := Sel.of [] items
  sel.on (roots.foldl (fun ns t => ns.insertMany t.names) {})

private structure Cx where
  itemIds : Array (HashSet String)
  itemBad : Array Bool
  sel : Sel
  owner : HashMap String Lean.Name
  role : HashMap Lean.Name Role
  ids : HashMap Lean.Name (HashSet String)
  bad : HashMap Lean.Name Bool
  pinnedSyms : HashSet String

private structure Close where
  helpers : Array Lean.Name := #[]
  on : Array Bool := #[]
  deps : Array Lean.Name := #[]
  ok : Bool := true
  deriving Inhabited

private def Cx.close (x : Cx) (start : Lean.Name) : Close := Id.run do
  let own := (x.ids.get? start).getD {}
  let mut helpers : Array Lean.Name := #[]
  let mut seen : HashSet Lean.Name := HashSet.emptyWithCapacity 8 |>.insert start
  let mut on : Array Bool := #[]
  let mut all : HashSet String := own
  for _ in [0:x.role.size + 1] do
    let ids := helpers.foldl (fun a h => a.union ((x.ids.get? h).getD {})) own
    on := x.sel.on ids
    all := on.zipIdx.foldl (fun a (b, i) => if b then a.union x.itemIds[i]! else a) ids
    let mut grew := false
    for s in all do
      if let some n := x.owner.get? s then
        if !seen.contains n && x.role.get? n == some .helper then
          seen := seen.insert n; helpers := helpers.push n; grew := true
    unless grew do break
  let mut deps : Array Lean.Name := #[]
  let mut ok := !((x.bad.get? start).getD true) && !helpers.any (fun h => (x.bad.get? h).getD true) &&
    !on.zipIdx.any (fun (b, i) => b && x.itemBad[i]!)
  for s in all do
    if x.pinnedSyms.contains s then ok := false
    match x.owner.get? s with
    | some n =>
      if n != start then
        match x.role.get? n with
        | some .cand => unless deps.contains n do deps := deps.push n
        | some .helper => pure ()
        | _ => ok := false
    | none => pure ()
  return { helpers, on, deps, ok }

private def stem (sfx : String) (s : String) : String :=
  if sfx.isEmpty then s else
  let ps := s.splitOn sfx
  let last := ps.getLastD ""
  let hex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')
  if ps.length ≥ 2 && (last.isEmpty || last.startsWith "___" || (last.length == 10 && last.startsWith "__" && (last.toList.drop 2).all hex)) then
    sfx.intercalate ps.dropLast ++ last
  else s

private def strip (sfx : String) (s : String) : String :=
  let t := stem sfx s
  if t == s then s else t ++ "___hpl_unit"

private def symsOf (o : C.DeclOut) : List String := o.fns.map (·.sym)

private def namesOf (ts : List C.Top) : HashSet String := ts.foldl (fun s t => s.insertMany t.names) {}

private def partsOf (o : C.DeclOut) : List C.Top := o.parts.toList.flatten

private def loose (s : String) (a : Array String) : Array String := let ws := C.patNames s; if ws == #[s] then a else a ++ ws

private def looseOf (ts : List C.Top) : Array String := ts.foldl (fun a t => a ++ t.frags loose) #[]

private def byMap (m : HashMap String String) : C.Rename := { var := fun x => m.getD x x, sym := fun x => m.getD x x, text := fun x => m.getD x x }

private def isCand (copies : Lean.NameSet) (keyed : Lean.NameSet) (o : C.DeclOut) : Bool :=
  copies.contains o.name && !o.objEntry && o.join.isEmpty && !keyed.contains o.name && !o.fns.isEmpty &&
    o.fns.all (fun f => f.link.inl == .plain && (f.link.scope == .static || f.link.scope == .leanExport)) && o.items.all (· matches .fn _)

private def isHelper (keyed : Lean.NameSet) (o : C.DeclOut) : Bool :=
  !o.objEntry && o.join.isEmpty && !keyed.contains o.name && !o.fns.isEmpty && o.fns.all (·.link.scope == .static) &&
    o.items.all (· matches .fn _)

private def topo (deps : Lean.Name → Array Lean.Name) (comps : Array (List Lean.Name)) : Array (List Lean.Name) := Id.run do
  let mut done : HashSet Lean.Name := {}
  let mut out := #[]
  let mut pending := comps
  for _ in [0:comps.size + 1] do
    if pending.isEmpty then break
    let mut rest := #[]
    for c in pending do
      if c.all (fun m => (deps m).all fun d => done.contains d || c.contains d) then
        out := out.push c
        done := done.insertMany c
      else rest := rest.push c
    pending := rest
  return out

def plan (copies : Lean.NameSet) (sfx : String) (headPieces : List Live.Piece) (u : C.CUnit) : Plan := Id.run do
  let head := Live.print headPieces
  let sfx := if sfx.isEmpty then "" else "___hpl_in_" ++ sfx
  let keyed : Lean.NameSet := u.glue.foldl (fun s (k, _) => match k with | some n => s.insert n | none => s) {}
  let ours := u.ours.toArray
  let role : HashMap Lean.Name Role := ours.foldl (fun m o =>
    m.insert o.name (if isCand copies keyed o then .cand else if isHelper keyed o then .helper else .pinned)) {}
  if !ours.any (role.get? ·.name == some .cand) then return {}
  let owner : HashMap String Lean.Name := u.decls.foldl (fun m o => (symsOf o).foldl (fun m s => m.insert s o.name) m) {}
  let byName : HashMap Lean.Name C.DeclOut := u.decls.foldl (fun m o => m.insert o.name o) {}
  let pinnedSyms : HashSet String :=
    let tops := u.tail ++ u.objs.getD [] ++ u.glue.flatMap (fun (k, ts) => if k.isSome then ts else [])
    let s := tops.foldl (fun s t => s.insertMany t.syms) (HashSet.emptyWithCapacity 64)
    let s := u.globals.foldl (fun s g => s.insert g.sym) s
    let s := u.decls.foldl (fun s o => if o.objEntry then s.insertMany (symsOf o) else s) s
    u.prims.foldl (fun s o => s.insertMany (symsOf o)) s
  let commons := (EmitC.commonItems u).toArray
  let sel := Sel.of headPieces commons
  let renamed (s : String) : Bool := owner.contains s || strip sfx s != s
  let cx : Cx := {
    itemIds := commons.map namesOf, itemBad := commons.map fun ts => stateful ts || (looseOf ts).any renamed, sel, owner, role, pinnedSyms
    ids := ours.foldl (fun m o => m.insert o.name (namesOf (partsOf o))) {}
    bad := ours.foldl (fun m o => m.insert o.name ((looseOf (partsOf o)).any renamed)) {} }
  let cands := ours.filterMap fun o => if role.get? o.name == some .cand then some o.name else none
  let closes : HashMap Lean.Name Close := cands.foldl (fun m n => m.insert n (cx.close n)) {}
  let mut live : HashSet Lean.Name := cands.foldl (fun s n => if (closes.get? n).any (·.ok) then s.insert n else s) {}
  for _ in [0:cands.size + 1] do
    let next := live.fold (fun s n => if ((closes.get? n).getD default).deps.all live.contains then s.insert n else s) {}
    if next.size == live.size then break
    live := next
  if live.isEmpty then return {}
  let order := cands.filter live.contains
  let ix : HashMap Lean.Name Nat := order.zipIdx.foldl (fun m (n, i) => m.insert n i) {}
  let g : Graph Nat := order.zipIdx.foldl (fun g (n, i) => g.insert i ((((closes.get? n).getD default).deps.toList.filterMap ix.get?).mergeSort)) {}
  let comps := topo (fun n => ((closes.get? n).getD default).deps) ((Graph.sccs g (List.range order.size)).map (·.map (order[·]!)))
  let hidden := hide (live.fold (fun s n => s.insert n) ({} : Lean.NameSet)) u
  let hidden := { hidden with decls := hidden.decls.map fun o => { o with items := o.items.map placeless, debug := none } }
  let hParts : HashMap Lean.Name (List C.Top) := hidden.ours.foldl (fun m o => m.insert o.name (partsOf o)) {}
  let hItems := (EmitC.commonItems hidden).toArray
  let headHash := hash head
  let mut names : HashMap String String := {}
  let mut seen : HashSet String := {}
  let mut units : Array Unit := #[]
  let mut moved : Lean.NameSet := {}
  let mut dropped : Lean.NameSet := {}
  for comp in comps do
    let ms := comp.toArray
    let cs := ms.map fun m => (closes.get? m).getD default
    let on := (List.range hItems.size).toArray.map fun i => cs.any fun c => c.on[i]?.getD false
    let helpers := (cs.foldl (fun a c => c.helpers.foldl (fun a h => if a.contains h then a else a.push h) a) #[]).filter (!ms.contains ·)
    let syms := (ms.toList.flatMap fun m => ((byName.get? m).map symsOf).getD []).toArray.qsort fun a b => strip sfx a < strip sfx b
    let own : HashMap String Nat := syms.zipIdx.foldl (fun m (s, i) => m.insert s i) {}
    let sortedBy (ns : Array Lean.Name) : List C.Top :=
      ((ns.map fun n => ((((byName.get? n).bind (symsOf · |>.head?)).map (strip sfx)).getD n.toString, (hParts.get? n).getD [])).qsort (fun a b => a.1 < b.1)).toList.flatMap (·.2)
    let body := (hItems.zipIdx.toList.filterMap (fun (t, i) => if on[i]! then some t else none)).flatten ++ sortedBy helpers ++ sortedBy ms
    let bodyNames := namesOf body
    let ren : HashMap String String := bodyNames.fold (fun m s =>
      match names.get? s, own.get? s with
      | some r, _ => m.insert s r
      | none, some i => m.insert s s!"hpl_unit_X_{i}"
      | none, none => let t := strip sfx s; if t != s then m.insert s t else m) {}
    let norm := EmitC.tops (C.Top.renList (byMap ren) body)
    let stems := syms.map (stem sfx)
    let h := CText.hex16 (mixHash headHash (hash (String.intercalate "\n" (norm :: stems.toList))))
    let final (i : Nat) : String := s!"{stems[i]!}___hpl_unit_{h}"
    let back : HashMap String String := syms.zipIdx.foldl (fun m (_, i) => m.insert s!"hpl_unit_X_{i}" (final i)) {}
    for (s, i) in syms.zipIdx do names := names.insert s (final i)
    if seen.contains h then
      for m in ms do dropped := dropped.insert m
    else
      seen := seen.insert h
      for m in ms do moved := moved.insert m
      let fin : HashMap String String := ren.fold (fun m k v => m.insert k (back.getD v v)) {}
      units := units.push { hash := h, text := EmitC.tops (C.Top.renList (byMap fin) body), syms := syms.zipIdx.map (final ·.2),
                            refs := bodyNames.toArray.map fun s => fin.getD s s }
  let exported := ours.toList.flatMap fun o =>
    if live.contains o.name then o.fns.filter (·.link.scope == .leanExport) else []
  return { head, names, units, moved, dropped, exported }

end Hpl.Units
