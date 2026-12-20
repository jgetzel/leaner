module

import Init.Data.Queue
import Hpl.Front.IRUtil
import Hpl.Front.Fresh
import Hpl.Front.IR.ClosureAbi
import Hpl.Front.PrimSym
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl.Closed
open Std

structure Rec where
  kind : String
  fn : Lean.Name
  fields : List (String × String)
  deriving Inhabited, BEq

private def holdsObj : Ty → Bool
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => false
  | .struct _ { fields := fs, .. } => fs.attach.any fun ⟨(_, t), _⟩ => holdsObj t
  | .obj | .int | .arr _ | .adt _ | .sum _ => true

private def operands : Expr → List Var
  | .var x | .proj _ x | .field _ x | .vfield _ _ x => [x.var]
  | .conv _ x => [x.var]
  | .ctor _ _ _ _ fs | .reuse _ _ _ _ _ _ fs => fs.map (·.2.var)
  | .mk xs | .vmk _ xs | .op _ xs | .prim _ xs => xs.map (·.var)
  | .ap f xs => f.var :: xs.map (·.var)
  | .reset _ x _ => [x.var]
  | .lit _ | .call .. | .pap .. | .arith .. | .natCmp .. | .wide .. => []

private structure Forwarder where
  borrow : List Bool
  result : Nat

private def runtimeForwarders : List (String × Forwarder) :=
  let rows : List (Rt.Row × Forwarder) :=
    [(.panicFn, ⟨[false, false], 0⟩), (.panicFnBorrowed, ⟨[true, false], 0⟩),
     (.arrayGetPanic, ⟨[false], 0⟩), (.arraySetPanic, ⟨[false, false], 0⟩),
     (.dbgTraceIfShared, ⟨[true, false], 1⟩)]
  rows.filterMap fun (r, f) => r.entry.leanSym.map (·, f)

private structure PrimFlow where
  retFree : Lean.Name → Bool
  forwards : HashMap (Lean.Name × Nat) Nat

private def primFlow (p : Program) (retFree : Lean.Name → Bool) (foreign : Lean.Name → Option String) : PrimFlow :=
  let forwards := p.exts.foldl (init := ({} : HashMap (Lean.Name × Nat) Nat)) fun m e => Id.run do
    let .standard sym := e.kind | return m
    let some f := runtimeForwarders.lookup sym | return m
    unless !e.foreign && foreign e.name == some "runtime" && e.ret == .obj do return m
    let args := ExtParam.actualArgs e.params.zipIdx e.params
    unless args.all (·.1.ty == .obj) && args.map (·.1.borrow) == f.borrow do return m
    let some (_, i) := args[f.result]? | return m
    return m.insert (e.name, e.params.length) i
  { retFree, forwards }

private abbrev Node := Nat

private structure Taint where
  entry : Nat := 0
  enclosed : Nat := 0
  unknown : Nat := 0
  deriving BEq, Inhabited

private def Taint.all (t : Taint) := t.entry ||| t.enclosed ||| t.unknown

private def Taint.union (a b : Taint) : Taint :=
  ⟨a.entry ||| b.entry, a.enclosed ||| b.enclosed, a.unknown ||| b.unknown⟩

private def Taint.delta (a b : Taint) : Taint :=
  ⟨a.entry ^^^ b.entry, a.enclosed ^^^ b.enclosed, a.unknown ^^^ b.unknown⟩

private structure Target where
  params : List Node
  voids : List Nat
  ret : Node
  anyParam : Node
  deriving Inhabited

private structure Frame extends Target where
  vars : HashMap Var Node
  deriving Inhabited

private structure Entry where
  name : Lean.Name
  arity : Nat
  fixed : Nat
  target : Option Target
  flat : Option Target
  slots : Option (List (Option Node))
  captures : Array Node
  deriving Inhabited

private structure Apply where
  args : List Node
  merged : Node
  result : Option Node

private inductive Use where
  | copy (to : Node)
  | enclose (to : Node)
  | forget (to : Node)
  | capture (to : Node) (index : Nat)
  | apply (call : Apply)

private structure Cell where
  known : Taint := {}
  sent : Taint := {}
  uses : List Use := []
  deriving Inhabited

private structure Graph where
  cells : Array Cell := #[]
  pending : Queue Node := .empty
  entries : Array Entry := #[]
  ids : HashMap (Lean.Name × Nat × Nat) Nat := {}
  partialCalls : HashSet (Node × Node) := {}

private abbrev M := StateM Graph

private def fresh : M Node := modifyGet fun s =>
  (s.cells.size, { s with cells := s.cells.push {} })

private def watch (x : Node) (use : Use) : M Unit := modify fun s =>
  { s with cells := s.cells.modify x fun c => { c with uses := use :: c.uses } }

private def send (x : Node) (t : Taint) : M Unit := modify fun s =>
  let c := s.cells[x]!
  let known := c.known.union t
  if known == c.known then s else
  { s with cells := s.cells.set! x { c with known }
           pending := if c.known == c.sent then s.pending.enqueue x else s.pending }

private def link (x y : Node) : M Unit := do
  watch x (.copy y)
  let sent := (← get).cells[x]!.sent
  unless sent == {} do send y sent

private def direct (args params : List Node) : M Unit := do
  for x in args, y in params do link x y

private def boxed (e : Entry) (fixed : Nat) (args : List Node) (merged : Option Node) : M Unit := do
  let some target := e.target | return
  if let some slots := e.slots then
    if fixed + args.length ≤ e.arity then
      for x in args, slot in slots.drop fixed do
        if let some y := slot then link x y
      return
  match merged with
  | some x => link x target.anyParam
  | none => for x in args do link x target.anyParam

private abbrev Frames := HashMap Lean.Name Frame

private def framesOf (p : Program) : M Frames := do
  let mut frames := {}
  for d in p.decls do
    let mut vars : HashMap Var Node := {}
    for (x, _) in d.binders do vars := vars.insert x (← fresh)
    let params := d.formals.map fun p => vars[p.x]!
    let anyParam ← fresh
    for x in params do watch anyParam (.copy x)
    frames := frames.insert d.name { vars, params, voids := d.voids, anyParam, ret := ← fresh }
  return frames

private def entryFor (p : Program) (frames : Frames) (g : Lean.Name) (n k : Nat) : M (Nat × Entry) := do
  if let some i := (← get).ids[(g, n, k)]? then return (i, (← get).entries[i]!)
  let target := frames[g]?.map (·.toTarget)
  let flat := (flatEntryFor? p.decl? Decl.hasAssumptions g n k).bind fun (h, _) => frames[h]?.map (·.toTarget)
  let slots := target.bind fun t =>
    if t.params.length + t.voids.length == n then some (voidSlots t.voids n t.params) else none
  let mut captures := #[]
  for _ in [:k] do captures := captures.push (← fresh)
  let e : Entry := ⟨g, n, k, target, flat, slots, captures⟩
  modifyGet fun s => ((s.entries.size, e), { s with
    ids := s.ids.insert (g, n, k) s.entries.size, entries := s.entries.push e })

private def build (p : Program) (isHpl : Lean.Name → Bool) (prim : PrimFlow) : M Frames := do
  let frames ← framesOf p
  for d in p.decls do
    let frame := frames[d.name]!
    let node (x : Var) := frame.vars[x]!
    let args (xs : List Operand) := xs.map fun x => node x.var
    let enter (jps : HashMap JoinId (List Node)) (j : JoinId) (ps : List (Var × Place.TL)) (_ : JpContract) :=
      jps.insert j (ps.map fun p => node p.1)
    Code.visitM { scope := { jpBody := enter, jpK := enter }, pre := fun jps c => do
      match c with
      | .let x ty _ e _ =>
        let y := node x
        let obj := holdsObj ty.lay
        match e with
        | .pap g _ n xs =>
          let (i, entry) ← entryFor p frames g n xs.length
          let vs := args xs
          direct vs entry.captures.toList
          boxed entry 0 vs none
          if obj then
            let localEntry := isHpl g && entry.target.isSome
            for v in vs do watch v (if localEntry then .enclose y else .forget y)
            if isHpl g then
              send y (if localEntry then { entry := 1 <<< i } else { unknown := 1 <<< i })
        | .call g xs =>
          if let some t := frames[g]? then
            direct (args xs) t.params
            if obj then link t.ret y
        | .ap f xs | .op (.clo (.call _)) (f :: xs) =>
          let vs := args xs
          let merged ← fresh
          for v in vs do watch v (.copy merged)
          if obj then watch merged (.forget y)
          watch (node f.var) (.apply ⟨vs, merged, if obj then some y else none⟩)
        | .op (.clo (.get i)) [f] =>
          if obj then watch (node f.var) (.capture y i)
        | .prim g xs =>
          if obj then
            match prim.forwards[(g, xs.length)]?.bind (fun i => xs[i]?) with
            | some v => watch (node v.var) (.copy y)
            | none => unless prim.retFree g do
              for v in args xs do watch v (.forget y)
        | e@(.lit _) | e@(.var _) | e@(.ctor ..) | e@(.proj ..) | e@(.conv ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.mk _) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..) | e@(.op ..) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) =>
          if obj then
            for v in operands e do watch (node v) (.copy y)
      | .jmp j xs => direct (args xs) (jps.getD j [])
      | .ret x => watch (node x.var) (.copy frame.ret)
      | .jp .. | .cases .. | .unreachable | .inc .. | .dec .. => pure ()
      return true } {} d.body
  return frames

private def indices (mask : Nat) : List Nat := Id.run do
  let mut m := mask
  let mut acc := []
  for _ in [:mask.log2 + 1] do
    if m == 0 then break
    let i := m.log2
    acc := i :: acc
    m := m ^^^ (1 <<< i)
  return acc

private def activate (f : Node) (a : Apply) (delta : Taint) : M Unit := do
  if let some y := a.result then
    if delta.unknown != 0 then send y { unknown := delta.unknown }
  for i in indices delta.unknown do
    let e := (← get).entries[i]!
    if let some target := e.target then
      link a.merged target.anyParam
      if let some y := a.result then link target.ret y
  for i in indices delta.entry do
    let e := (← get).entries[i]!
    boxed e e.fixed a.args (some a.merged)
    if let some flat := e.flat then direct (f :: a.args) flat.params
    if let some y := a.result then
      if let some target := e.target then link target.ret y
      if e.fixed + a.args.length == e.arity then
        if let some flat := e.flat then link flat.ret y
      else unless (← get).partialCalls.contains (f, y) do
        modify fun s => { s with partialCalls := s.partialCalls.insert (f, y) }
        watch f (.forget y)
        send y { unknown := (← get).cells[f]!.sent.all }

private def propagate (x : Node) (c : Cell) : M Unit := do
  let delta := c.known.delta c.sent
  for use in c.uses do
    match use with
    | .copy y => send y delta
    | .enclose y => send y { enclosed := delta.all }
    | .forget y => send y { unknown := delta.all }
    | .capture y index =>
      if delta.unknown != 0 then send y { unknown := delta.unknown }
      for i in indices delta.entry do
        let e := (← get).entries[i]!
        let offset := if e.flat.isSome then 1 else 0
        if offset ≤ index then
          if let some v := e.captures[index - offset]? then link v y
    | .apply a => activate x a delta

private def solve (g : Graph) : Graph := Id.run do
  let mut s := g
  for _ in [:3 * g.entries.size * g.cells.size] do
    let some (x, pending) := s.pending.dequeue? | break
    let c := s.cells[x]!
    s := { s with pending, cells := s.cells.set! x { c with sent := c.known } }
    s := ((propagate x c).run s).2
  return s

private def origins (g : Graph) (mask : Nat) : String :=
  let names := (indices mask).foldl (fun (s : HashSet Lean.Name) i => s.insert g.entries[i]!.name) {}
  ",".intercalate ((names.toArray.qsort Lean.Name.quickLt).toList.map toString)

private structure Sink where
  callee : Lean.Name
  via : String
  symbol : String
  args : List Var
  boxed : Bool := false

private def sinks (p : Program) (isHpl : Lean.Name → Bool) (foreign : Lean.Name → Option String) (c : Code) (lowered : HashSet Var) : List Sink := c.collect fun
  | .let x _ _ e _ =>
    match e with
    | .prim g xs => match (p.ext? g).map (·.kind) with
      | some (ExtKind.lean sym) => if isHpl g || lowered.contains x then [] else [⟨g, "lean", sym, xs.map (·.var), false⟩]
      | some (ExtKind.standard c) => (foreign g).toList.map fun v => ⟨g, v, c, xs.map (·.var), false⟩
      | some (ExtKind.inline _) => (foreign g).toList.map fun v => ⟨g, v, "inline", xs.map (·.var), false⟩
      | some (ExtKind.cffi sym ..) => [⟨g, "ffi", sym, xs.map (·.var), false⟩]
      | none | some (.hpl ..) | some (.const ..) | some (.static ..) => []
    | .pap g sym _ xs => if isHpl g then [] else [⟨g, "lean-closure", sym, xs.map (·.var), true⟩]
    | .lit _ | .var _ | .call .. | .ctor .. | .proj .. | .conv .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => []
  | _ => []

def leanUses (p : Program) (isHpl : Lean.Name → Bool) (c : Code) (lowered : HashSet Var := {}) : List (Lean.Name × String × String) := c.collect fun
  | .let x _ _ e _ =>
    match e with
    | .prim g _ => match (p.ext? g).map (·.kind) with
      | some (ExtKind.lean sym) => if isHpl g || lowered.contains x then [] else [(g, "call", sym)]
      | some (ExtKind.const sym _) => if isHpl g then [] else [(g, "const", sym)]
      | some (ExtKind.static sym ..) => if isHpl g then [] else [(g, "const", sym)]
      | none | some (.standard _) | some (.inline _) | some (.hpl ..) | some (.cffi ..) => []
    | .pap g sym _ _ => closure g sym
    | .lit (.static v) => v.clos.flatMap fun (g, sym, _) => closure g sym
    | .lit _ | .var _ | .call .. | .ctor .. | .proj .. | .conv .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => []
  | _ => []
where
  closure (g : Lean.Name) (sym : String) := if isHpl g then [] else [(g, "closure", sym)]

def edges (p : Program) (isHpl : Lean.Name → Bool) (cls : Lean.Name → String → String) (sinkParams : Lean.Name → Bool → List Bool)
    (retFree : Lean.Name → Bool) (foreign : Lean.Name → Option String) (lowered : HashMap Lean.Name (HashSet Var)) : Array Rec := Id.run do
  let mut calls : Array (Lean.Name × Lean.Name × String × String) := #[]
  let mut callers : HashMap Lean.Name (List Lean.Name) := {}
  for d in p.decls do
    for (g, how, sym) in leanUses p isHpl d.body (lowered.getD d.name {}) do
      match callers[g]? with
      | some fs => unless fs.contains d.name do callers := callers.insert g (fs ++ [d.name])
      | none =>
        callers := callers.insert g [d.name]
        calls := calls.push (g, d.name, how, sym)
  let mut out : Array Rec := calls.map fun (g, f, how, sym) =>
    { kind := "call", fn := f, fields := [("callee", g.toString), ("class", cls g how), ("how", how), ("sym", sym),
      ("callers", toString (callers.getD g []).length)] }
  let prim := primFlow p retFree foreign
  let (frames, graph) := (build p isHpl prim).run {}
  let graph := solve graph
  for d in p.decls do
    let frame := frames[d.name]!
    let mut done : List Lean.Name := []
    for sink in sinks p isHpl foreign d.body (lowered.getD d.name {}) do
      let g := sink.callee
      let ps := sinkParams g sink.boxed
      let forwarded := if sink.boxed then none else prim.forwards[(g, sink.args.length)]?
      let t := sink.args.zipIdx.foldl (fun t (x, i) =>
        if forwarded != some i && ps.getD i true then t ||| graph.cells[frame.vars[x]!]!.known.all else t) 0
      if t == 0 || done.contains g then continue
      done := done ++ [g]
      out := out.push { kind := "closure", fn := d.name, fields := [("callee", g.toString), ("via", sink.via), ("sym", sink.symbol),
        ("closures", origins graph t)] }
  return out

def summaryLine (rs : Array Rec) : String :=
  let c (k : String) := (rs.filter (·.kind == k)).size
  s!"closed n={rs.size} call={c "call"} closure={c "closure"} conv={c "conv"} init={c "init"}"

end Hpl.Closed
