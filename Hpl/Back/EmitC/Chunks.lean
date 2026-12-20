module

public import Hpl.Back.C
public import Gear.Codec
import Gear.Codec.Derive
import Hpl.Front.Fresh
import Lean.Data.UnionFind
import Std.Data.TreeSet.Basic
open Gear

public section

open Lean

namespace Hpl.EmitC

def tops (ts : List C.Top) : String := String.join (ts.map (·.print))

private def protoTops (o : C.DeclOut) : List C.Top := o.protos.map (.item ·)

def _root_.Hpl.C.CUnit.ours (u : C.CUnit) : List C.DeclOut := u.decls.toList.filter (!·.objEntry)

def objTops (u : C.CUnit) : List C.Top := match u.objs with
  | none => []
  | some g =>
    let os := u.decls.toList.filter (·.objEntry)
    os.flatMap protoTops ++ os.flatMap (·.parts.toList.flatten) ++ g

def objText (u : C.CUnit) : String := tops (objTops u)

def bodyTops (u : C.CUnit) : List C.Top :=
  let ours := u.ours
  u.tyDefs.flatten ++ u.ffi ++ u.types ++ ours.flatMap protoTops ++ u.glue.flatMap (·.2) ++ objTops u ++ ours.flatMap (·.parts.toList.flatten) ++ u.tail

def oneBody (u : C.CUnit) : String := tops (bodyTops u)

def oneFile (u : C.CUnit) : String := tops u.head ++ oneBody u

private def inlineBody? (o : C.DeclOut) : Option C.Fn := do
  guard (!o.objEntry && o.join.isEmpty)
  let [.fn f] := o.items | none
  let [.proto l _ s _] := o.protos | none
  guard (f.sym == s && f.link == l)
  return f

private def forwardedCall : C.Expr → Option String
  | .cast _ e | .paren e => forwardedCall e
  | .call (.var s) _ => some s
  | _ => none

private def forwarded (inPart : Bool) (t : C.Top) : List String :=
  t.items.flatMap fun
    | .fn f => if inPart || f.link.scope == .static then f.body.filterMap (fun
      | .ret e | .expr e => forwardedCall e
      | _ => none) else []
    | _ => []

def splitInline (p : Program) (u : C.CUnit) : C.CUnit := Id.run do
  let copies := p.libraryCopies
  let eligible : NameSet := p.decls.foldl (fun ns d =>
    if d.cinline && d.internal && !d.once && d.baked.isNone && !copies.contains d.name then ns.insert d.name else ns) {}
  let targets : Std.HashMap String Nat := u.decls.foldl (fun m o => Id.run do
    unless eligible.contains o.name do return m
    let some f := inlineBody? o | return m
    unless f.link == { scope := .hidden } do return m
    return m.insert f.sym 0) {}
  if targets.isEmpty then return u
  let mut left := targets
  for o in u.decls do
    if o.objEntry then
      for item in o.protos ++ o.all do
        for s in item.ids do left := left.erase s
      continue
    for item in o.all do
      for s in item.refs do
        if let some k := left[s]? then left := left.insert s (k + 1)
      if let .fn f := item then
        for s in C.Stmt.callsList f.body do
          if let some k := left[s]? then left := left.insert s (k - 1)
  let mut pinned : NameSet := {}
  let partNames : NameSet := u.ours.foldl (fun ns o => ns.insert o.name) {}
  for (key, group) in u.glue do
    if let some n := key then pinned := pinned.insert n
    let inPart := key.any partNames.contains
    for t in group do
      for s in t.ids do
        if let some k := left[s]? then left := left.insert s (k + 1)
      for s in forwarded inPart t do
        if let some k := left[s]? then left := left.insert s (k - 1)
  for t in u.head ++ u.tyDefs.flatten ++ u.ffi ++ u.types ++ u.objs.getD [] ++ u.tail do
    for s in t.ids do left := left.erase s
  let decls := u.decls.map fun o => Id.run do
    let some f := inlineBody? o | return o
    unless left[f.sym]? == some 0 && !pinned.contains o.name do return o
    let link : C.Link := { scope := .static, inl := .always }
    return { o with items := [.fn { f with link }], protos := [.proto link f.ret f.sym f.params] }
  return { u with decls }

def itemGroups (u : C.CUnit) (keyed : Name → Bool) : List (List C.Top) × List (List C.Top) :=
  let (owned, shared) := u.glue.partition fun (k, _) => k.any keyed
  (u.tyDefs ++ u.ffi.map ([·]) ++ u.types.map ([·]) ++ (u.ours.flatMap protoTops).map ([·]) ++ shared.map (·.2), owned.map (·.2))

def commonItems (u : C.CUnit) : List (List C.Top) :=
  let names := u.ours.foldl (fun s o => s.insert o.name) ({} : NameSet)
  (itemGroups u names.contains).1

private def sharedBodies (u : C.CUnit) : List (Name × C.Fn) :=
  u.ours.filterMap fun o => do
    let f ← inlineBody? o
    guard (f.link == { scope := .static, inl := .always })
    return (o.name, f)

def chunkItems (u : C.CUnit) : List (List C.Top) :=
  commonItems u ++ (sharedBodies u).map fun (_, f) => [.item (.fn f)]

def chunkFns (u : C.CUnit) : Array (Name × List C.Top) := Id.run do
  let mut glue : Std.HashMap Name (List C.Top) := {}
  for (key, g) in u.glue.reverse do
    if let some key := key then glue := glue.insert key (g ++ glue.getD key [])
  return u.ours.toArray.flatMap fun o =>
    let ps := match glue[o.name]? with
      | some ts => o.parts.modify 0 (· ++ ts)
      | none => o.parts
    ps.map (o.name, ·)

namespace Chunk

structure Plan where
  parts : Nat
  placement : Array Nat
  names : Array (String × String × Nat) := #[]
  deriving Inhabited

private def ids (ts : List C.Top) : Std.HashSet String := ts.foldl (fun s t => s.insertMany t.ids) {}

private def hiddenDefs (ts : List C.Top) : List String :=
  (ts.flatMap (·.items)).filterMap fun | .fn f => if f.link.scope == .hidden then some f.sym else none | _ => none

private def needed (items : List (List C.Top)) (seed : Std.HashSet String) : List (List C.Top) :=
  let syms := items.map fun ts => ts.flatMap (·.syms)
  let refs := items.map ids
  let rec go (fuel : Nat) (want : Std.HashSet String) (on : List Bool) : List Bool :=
    match fuel with
    | 0 => on
    | f + 1 =>
      let on' := (on.zip syms).map fun (b, ss) => b || ss.isEmpty || ss.any want.contains
      let want' := ((on'.zip refs).filter (·.1)).foldl (fun w (_, r) => w.insertMany r) want
      if on' == on then on else go f want' on'
  let on := go (items.length + 1) seed (items.map fun _ => false)
  ((items.zip on).filter (·.2)).map (·.1)

def nextPow2 (n : Nat) : Nat := Id.run do
  let mut k := 1
  while k < n do k := 2 * k
  return k

def part (k : Nat) (n : Name) : Nat := (hash n.toString % k.toUInt64).toNat

private def owners (u : C.CUnit) : Std.HashMap String Name := Id.run do
  let mut m : Std.HashMap String Name := {}
  for o in u.ours do
    unless (inlineBody? o).any (·.link == { scope := .static, inl := .always }) do
      for f in o.fns do m := m.insert f.sym o.name
  for (key, ts) in u.glue do
    let some key := key | continue
    for t in ts do
      for s in t.syms do m := m.insert s key
  return m

attribute [local instance] lexOrd

private def affinity (k budget : Nat) (u : C.CUnit)
    (fns : Array (Name × Bool × List C.Top)) (bids : Array (Std.HashSet String)) : Array Nat := Id.run do
  let mut index : Std.HashMap Name Nat := {}
  let mut groups : UnionFind := .emptyWithCapacity fns.size
  let mut sizes : Array Nat := Array.replicate fns.size 0
  for (n, _, b) in fns do
    let i := groups.size
    groups := groups.push.1
    let j := index.getD n i
    if j == i then index := index.insert n i else groups := groups.union! j i
    sizes := sizes.modify j (· + (tops b).utf8ByteSize)
  let defs := owners u
  let mut edges : Std.HashSet (Nat × Nat) := {}
  let mut incoming : Array Nat := Array.replicate fns.size 0
  for h : i in [:fns.size] do
    let src := index[fns[i].1]!
    for sym in bids[i]! do
      let some dst := defs[sym]?.bind (index[·]?) | continue
      if src == dst || edges.contains (src, dst) then continue
      edges := edges.insert (src, dst)
      incoming := incoming.modify dst (· + 1)
  let rank (e : Nat × Nat) := (incoming[e.2]!, e)
  for (src, dst) in edges.toList.mergeSort (fun a b => compare (rank a) (rank b) != .gt) do
    let i := groups.root! src
    let j := groups.root! dst
    if i == j then continue
    let size := sizes[i]! + sizes[j]!
    if size > budget then continue
    groups := groups.union! i j
    sizes := sizes.set! (groups.root! i) size
  let roots := (List.range fns.size).filter fun i => groups.root! i == i
  let mut loads : Std.TreeSet (Nat × Nat) := {}
  for c in [:k] do loads := loads.insert (0, c)
  let mut chunks := Array.replicate fns.size 0
  for i in roots.mergeSort (fun i j => sizes[i]! > sizes[j]! || (sizes[i]! == sizes[j]! && i ≤ j)) do
    let (load, c) := loads.min!
    loads := (loads.erase (load, c)).insert (load + sizes[i]!, c)
    chunks := chunks.set! i c
  return (Array.range fns.size).map fun i => chunks[groups.root! i]!

def plan (k budget : Nat) (u : C.CUnit) (fns : Array (Name × Bool × List C.Top)) (sfx : String := "") : Except String Plan := do
  let fixed := tops u.head ++ objText u
  let items := chunkItems u
  let bids := fns.map fun (_, _, b) => ids b
  let placement := if budget > 0 && k > 1 then affinity k budget u fns bids else fns.map (part k ·.1)
  let cps := (List.range fns.size).filter fun i => fns[i]!.2.1
  let defs : Std.HashMap String Nat := cps.foldl (fun m i => (hiddenDefs fns[i]!.2.2).foldl (fun m s => m.insert s i) m) {}
  let calls (i : Nat) : List Nat := bids[i]!.toList.filterMap (defs[·]?) |>.filter (· != i)
  let rec close (fuel : Nat) (todo : List Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
    match fuel, todo with
    | 0, _ | _, [] => acc
    | f + 1, i :: rest => if acc.contains i then close f rest acc else close f (calls i ++ rest) (acc.insert i)
  let mut names : Array (String × String × Nat) := #[]
  let mut hs : Std.HashMap String Nat := {}
  for i in cps do
    let cl := (close (fns.size * fns.size + 1) [i] {}).toArray
    let texts := (cl.map fun j => tops fns[j]!.2.2).qsort (· < ·)
    let its := ((needed items (cl.foldl (fun h j => h.insertMany bids[j]!) {})).map tops |>.filter (!·.trimAscii.isEmpty)).toArray.qsort (· < ·)
    let nm (t : String) := if sfx.isEmpty then t else t.replace sfx ""
    let h := CText.hex16 (hash (String.intercalate "\x00" (([tops fns[i]!.2.2, fixed] ++ its.toList ++ texts.toList).map nm)))
    if let some j := hs[h]? then throw s!"leaner: internal error: library copies `{fns[j]!.1}` and `{fns[i]!.1}` hash to one C name (EmitC.Chunk.plan); report it with the program"
    hs := hs.insert h i
    let ss := defs.toList.filterMap fun (s, j) => if j == i then some s else none
    let short := (ss.foldl (fun a s => if a.isEmpty || s.length < a.length then s else a) "")
    for s in ss do
      names := names.push (s, "hpl_c_" ++ h ++ (if s.startsWith short then (s.drop short.length).toString else "_" ++ s), placement[i]!)
  return { parts := k, names, placement }

def Plan.rename (p : Plan) (c : Nat) : Std.HashMap String String :=
  p.names.foldl (fun m (s, n, o) => m.insert s (if o == c then n ++ "_impl" else n)) {}

private def owned (own : Std.HashSet String) (l : C.Link) (x : String) : C.Link :=
  if l.scope == .hidden && own.contains x then { l with scope := .static } else l

private def localise (own : Std.HashSet String) : C.Top → List C.Top
  | .item (.fn f) c =>
    let base := (f.sym.dropEnd 5).toString
    let alias : List C.Top := if f.link.scope == .hidden && own.contains f.sym then [.item (.proto { scope := .hidden, attrs := [.weak, .alias f.sym] } f.ret base f.params)] else []
    .item (.fn { f with link := owned own f.link f.sym }) c :: alias
  | .item (.proto l r x ps) c => [.item (.proto (owned own l x) r x ps) c]
  | t => [t]

def print (p : Plan) (u : C.CUnit) : Array (List C.Top) := Id.run do
  let allItems := (commonItems u).flatten
  let shared := sharedBodies u
  let fns := chunkFns u
  let mut buckets : Array (List C.Top) := Array.replicate p.parts []
  let mut assigned : Std.HashMap Name Nat := {}
  for h : i in [:fns.size] do
    let c := p.placement[i]!
    buckets := buckets.modify c (· ++ fns[i].2)
    assigned := assigned.insert fns[i].1 c
  let mut out := #[]
  for c in List.range p.parts do
    let copies := shared.filterMap fun (n, f) => if assigned[n]! == c then none else some (C.Top.item (.fn f))
    let body := copies ++ buckets[c]! ++ (if c == 0 then u.tail else [])
    let own : Std.HashSet String := p.names.foldl (fun a (_, n, o) => if o == c then a.insert (n ++ "_impl") else a) {}
    let ts := C.Top.renList (.syms (p.rename c)) (allItems ++ body)
    let (aliases, rest) := (ts.flatMap (localise own)).partition fun
      | .item (.proto l _ _ _) _ => l.attrs.any (· matches .alias _)
      | _ => false
    out := out.push (rest ++ aliases)
  return out

end Chunk

end Hpl.EmitC

namespace Hpl.Codec
open Gear.Codec
derive_codec EmitC.Chunk.Plan
end Hpl.Codec
