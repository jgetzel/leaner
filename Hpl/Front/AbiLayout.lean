module

public import Lean.Data.Json.Basic
public import Lean.Expr
import Lean.Data.Json.Printer
public import Hpl.Front.IR.Decl
import Hpl.Front.Fresh
import Hpl.Front.IR.ClosureAbi
open Gear

public section

namespace Hpl.Abi
open Lean

def loc : Slot → String
  | .obj i => s!"obj {i}"
  | .usize i => s!"usize {i}"
  | .scalar w o _ => s!"scalar {w}+{o}"

def slot : Slot → String
  | .obj i => s!"obj {i}"
  | .usize i => s!"usize {i}"
  | .scalar w o t => s!"scalar {w}+{o} {t.show}"

def spelledInline (t : Ty) : Bool := !(t matches .struct .. | .arr _ | .adt _ | .sum _)

private def paramSlots (records : List Rec) : List (String × Json) :=
  if records.all (·.params.isEmpty) then [] else [("paramSlots", toJson (records.map (·.params)))]

def layout (p : Program) (stack : List Ty.Key) (planar : Ty → Bool) : Ty → Json
  | .struct n r =>
    let h := r.leanHdr
    let order : List (String × Json) := match r.order with
      | .hpl => []
      | .lean | .c none => [("order", "declared")]
      | .c (some a) => [("order", "declared"), ("cAbi", toJson (a.cname, a.members))]
    Json.mkObj (paramSlots [r] ++ order ++ [("struct", (n.render : Json)), ("cidx", r.cidx), ("size", h.objs), ("usize", h.usize), ("ssize", h.ssize),
      ("fields", Json.arr (r.fields.map fun lt => Json.mkObj [("loc", loc lt.1), ("ty", layout p stack planar lt.2)]).toArray)])
  | .arr e => Json.mkObj ([("arr", layout p stack planar e), ("planar", planar e)] ++ if e.strided then [("stride", (e.leaves.length : Json))] else [])
  | .adt n => named n fun a _ _ => [("adt", n.render), ("ctors", Json.arr (a.ctors.toArray.map fun c =>
      let h := c.place.1
      let l := c.leanHdr
      Json.mkObj [("cidx", c.cidx), ("size", h.objs), ("usize", h.usize), ("ssize", h.ssize),
        ("leanSize", l.objs), ("leanUsize", l.usize), ("leanSsize", l.ssize),
        ("fields", Json.arr (c.placed.toArray.map fun f =>
          Json.mkObj ([("lean", (slot f.lean : Json)), ("ours", (slot f.ours : Json)), ("ty", layout p (n :: stack) planar f.ty)] ++
            if f.leaves.isEmpty then [] else [("leaves", Json.arr (f.leaves.toArray.map fun l =>
              Json.mkObj [("path", Json.arr (l.path.toArray.map fun (i : Nat) => (i : Json))), ("slot", (slot l.slot : Json))]))])))]))]
  | .sum n => named n fun a _ _ => [("sum", n.render), ("ctors", Json.arr (a.vals.toArray.map fun fs =>
      Json.arr (fs.toArray.map (layout p (n :: stack) planar))))]
  | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f64) | t@(.f32) | t@(.obj) | t@(.int) | t@(.u128) => t.show
termination_by t => (unseen p.adtMap.keys stack, t)
where
  named (n : Ty.Key) (f : (a : AdtInfo) → p.adtMap[n]? = some a → ¬ stack.contains n → List (String × Json)) : Json :=
    if h : stack.contains n then Json.mkObj [("rec", n.render)] else
      match h' : p.adt? n with
      | some a => Json.mkObj (paramSlots a.ctors ++ f a h' h)
      | none => Json.mkObj [("opaque", n.render)]

def copyOf? (d : Decl) : Option Name :=
  if d.internal && !d.once && !d.cinline && !d.params.isEmpty then d.madeAs .lib else none

def workerOrigins (decls : List Decl) : Std.HashSet Name :=
  decls.foldl (init := {}) fun origins d =>
    if !d.internal then origins else
      match d.madeAs .hpl with
      | some origin => origins.insert origin
      | none => origins

def record? (workers : Std.HashSet Name) (visible : Name → Bool) (copies : Bool) (d : Decl) : Option (String × Name) :=
  match d.madeAs .hpl with
  | some f => if d.internal && visible f then some ("worker", f) else none
  | none => match d.madeAs .refined with
    | some f => if visible f then some ("refined", f) else none
    | none => if let some g := (if copies then copyOf? d else none) then some ("copy", g)
      else if !d.internal && visible d.name && !workers.contains d.name then some ("same", d.name) else none

def arrayKey (t : Ty) := (layout { decls := [] } [] (fun _ => false) t).compress

def adopt (m : Std.HashMap String Bool) (t : Ty) : Option Bool := m[arrayKey t]?

def layoutRef (description : Json) : String := CText.hex16 (hash description.compress)

def tyRef (p : Program) (planar : Ty → Bool) (t : Ty) : String :=
  if spelledInline t then t.show else layoutRef (layout p [] planar t)

def deepElems (p : Program) (stack : List Ty.Key) : Ty → List Ty
  | .struct _ { fields := fs, .. } => fs.flatMap (deepElems p stack ·.2)
  | .arr e => e :: deepElems p stack e
  | .adt n | .sum n => if stack.contains n then [] else match _h : p.adtMap[n]? with
    | some a => a.ctors.flatMap (·.fields.flatMap (deepElems p (n :: stack) ·.2)) ++ a.vals.flatMap (·.flatMap (deepElems p (n :: stack)))
    | none => []
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => []
termination_by t => (unseen p.adtMap.keys stack, t)

structure Worker where
  module : Name
  file : System.FilePath
  sym : String
  mono : String
  params : List (String × Bool)
  ret : String
  modes : List Mode
  rmode : Mode
  preferSource : Bool := true

def refinedKey (f : Name) : String := "refined\x00" ++ f.toString

abbrev Shapes := Array Lean.Expr × Lean.Expr

inductive RecordKind where
  | same
  | worker
  | copy
  | refined (shapes : Option Shapes)

structure Candidate where
  fn : String
  kind : RecordKind
  worker : Worker

structure ArrayLayout where
  key : String
  planar : Bool
  stride : Option String

structure TypeRecord where
  module : Name
  layout : Json
  arrays : Array ArrayLayout

structure Runtime where
  name : String
  target : String
  platform : String
  allocator : String
  closed : Bool
  needs : Array String
  deriving ToJson, FromJson

structure Index where
  modules : Std.HashSet Name := {}
  foreignLayouts : Std.HashSet Name := {}
  globals : Std.HashSet String := {}
  runtimes : Std.HashMap Name Runtime := {}
  notes : Array String := #[]
  records : Array Candidate := #[]
  layouts : Std.HashMap String (Array TypeRecord) := {}

structure Selection where
  leanEntry? : Option (Name → Bool) := none
  flat : Bool := false
  index : Index := {}
  workers : Std.HashMap String (Array Worker) := {}
  copyKeys : Std.HashSet String := {}
  same : Std.HashMap String Worker := {}
  shapes : Std.HashMap Name Shapes := {}
  planar : Std.HashMap String Bool := {}

def Selection.refinedSharesWorker (sel : Selection) (g : Name) : Bool :=
  (sel.workers.getD (refinedKey g) #[]).any fun refined =>
    (sel.workers.getD g.toString #[]).any fun worker => worker.module == refined.module && worker.sym == refined.sym

def Index.type? (index : Index) (w : Worker) (ref : String) : Option TypeRecord :=
  index.layouts[ref]?.bind (·.find? (·.module == w.module))

def Index.arraysOf (index : Index) (w : Worker) : List ArrayLayout :=
  (w.ret :: w.params.map (·.1)).flatMap fun ref =>
    ((index.type? w ref).map (·.arrays.toList)).getD []

abbrev Uses := Std.HashMap String Nat

def interfaceSites (flat : Bool) (c : Code) : List (Name × Option Nat) :=
  let closure (g : Name) (n : Nat) := if flatEntryArity n then [(g, some n)] else []
  c.collect fun
    | .let _ _ _ (.prim g _) _ => [(g, none)]
    | .let _ _ _ (.pap g _ n _) _ => if flat then closure g n else []
    | .let _ _ _ (.lit (.static v)) _ => if flat then v.clos.flatMap fun (g, _, n) => closure g n else []
    | _ => catchall% []

def Selection.addUse (sel : Selection) (uses : Uses) (g : Name) (refined : Bool) : Uses :=
  let key := if refined && sel.shapes.contains g then refinedKey g else g.toString
  if sel.workers.contains key then uses.alter key fun n => some (n.getD 0 + 1) else uses

private structure Constraint where
  key : String
  count : Nat
  alternatives : Array (List ArrayLayout)
  planes : Nat

private def Constraint.before (x y : Constraint) : Bool :=
  if x.alternatives.size != y.alternatives.size then x.alternatives.size < y.alternatives.size
  else if x.count != y.count then x.count > y.count
  else if x.planes != y.planes then x.planes > y.planes
  else x.key < y.key

def Selection.plan (sel : Selection) (uses : Uses) (final : Bool) (cArrays : List Ty := []) : Selection := Id.run do
  let mut planar : Std.HashMap String Bool := {}
  let mut contested : Std.HashSet String := {}
  let mut constraints := #[]
  for (key, count) in uses do
    let alternatives := (sel.workers.getD key #[]).map sel.index.arraysOf
    if alternatives.all List.isEmpty then continue
    for xs in alternatives do
      for a in xs do
        if (planar[a.key]?).any (· != a.planar) then contested := contested.insert a.key
        planar := planar.insert a.key a.planar
    if final then
      let planes := alternatives.foldl (fun n xs => max n (xs.countP (·.planar))) 0
      constraints := constraints.push ({ key, count, alternatives, planes } : Constraint)
  for k in contested do planar := planar.erase k
  if !uses.isEmpty then
    for t in cArrays do planar := planar.insert (arrayKey t) false
  if final && !contested.isEmpty then
    for c in constraints.qsort Constraint.before do
      let some xs := c.alternatives.find? (fun xs => xs.all fun a => (planar[a.key]?).all (· == a.planar)) | continue
      for a in xs do planar := planar.insert a.key a.planar
  return { sel with planar }

end Hpl.Abi
