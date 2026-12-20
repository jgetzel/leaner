module

public import Hpl.Front.Layout.Of
public import Hpl.Front.Import.Layout
public import Hpl.Front.Rep
public import Gear.Intern
public import Leaner.Annot.Ext

open Leaner

public section

open Lean

namespace Hpl.Layout

structure Table where
  tgt : Gear.Layout.Data
  pol : Policy
  memo : Memo := {}
  keys : Gear.Intern Ty.Lean := {}
  rows : Std.HashMap Nat (Except String (Option Ty)) := {}
  deriving Inhabited

def Table.new (tgt : Gear.Layout.Data) (pol : Policy) : Table := { tgt, pol }

def Table.digest (t : Table) : UInt64 := mixHash t.pol.digest (hash (toString (repr t.tgt)))

def Table.find? (t : Table) (k : Ty.Lean) : Option (Except String (Option Ty)) := (t.keys.find? k).bind (t.rows[·]?)

def Table.adts (t : Table) : Std.HashMap Ty.Key AdtInfo := t.memo.adts

def Table.entry? (t : Table) (e : Lean.Expr) : Option Entry := t.memo.entries[e]?

def Table.fixedOk (t : Table) (n : Nat) (e : Ty) : Bool :=
  0 < n && !e.holdsRef t.adts && match e.layoutOn? t.tgt t.adts with
    | some (s, _) => 0 < s && n * s ≤ t.pol.elemBytes
    | none => false

partial def Table.expr (facts : IO.Ref Import.Layout.Facts) (t : Lean.Expr) (tab : Table) : CoreM (Except String Entry × Table) := do
  let env ← getEnv
  let unboxed := unboxedAttr.hasTag env
  let cAbi := cLayoutAttr.hasTag env
  let i : Import.Layout.Inputs := { pol := tab.pol.flags, tgt := tab.tgt, unboxed, cAbi }
  let rec loop : CoreM (Except String Entry × Table) := do
    let f ← facts.get
    match layoutOf { tgt := tab.tgt, pol := tab.pol, decls := .ofFacts f unboxed cAbi } tab.memo t with
    | (.ok e, m) => return (.ok e, { tab with memo := m })
    | (.error (.fail msg), _) => return (.error msg, tab)
    | (.error (.need q), _) => facts.set (← Import.Layout.gather i f q); loop
  loop

def sizedLay (fixedOk : Nat → Ty → Bool) (n : Nat) : Ty → Ty
  | .arr e => if fixedOk n e then Ty.fixed n e else .arr e
  | u => catchall% u

partial def Table.key (facts : IO.Ref Import.Layout.Facts) (k : Ty.Lean) (tab : Table) : CoreM (Except String (Option Ty) × Table) := do
  if let some r := tab.find? k then return (r, tab)
  let (r, tab) ← match k with
    | .sized n t => do
      let (r, tab) ← Table.key facts t tab
      pure (r.map (·.map (sizedLay tab.fixedOk n)), tab)
    | .bounded b t => match b.lay? with
      | some l => pure (.ok (some l), tab)
      | none => Table.key facts t tab
    | k => match k.expr? with
      | some e => do
        let (r, tab) ← Table.expr facts e tab
        pure (r.map (·.lay), tab)
      | none => pure (.ok none, tab)
  let (id, keys) := tab.keys.intern k
  return (r, { tab with keys, rows := tab.rows.insert id r })

def Table.keysIn (facts : IO.Ref Import.Layout.Facts) (ks : List Ty.Lean) (tab : Table) : CoreM (List (Except String (Option Ty)) × Table) := do
  let mut tab := tab
  let mut out := #[]
  for k in ks do
    let (r, t) ← Table.key facts k tab
    tab := t
    out := out.push r
  return (out.toList, tab)

def Table.ofKeys (tgt : Gear.Layout.Data) (pol : Policy) (ks : List Ty.Lean) : CoreM (List (Except String (Option Ty)) × Table) := do
  let facts ← IO.mkRef {}
  Table.keysIn facts ks (.new tgt pol)

end Hpl.Layout
