module

import Gear.Graph
public import Hpl.Pass.PassTypes
public import Hpl.Front.Par
public import Hpl.Pass.LayoutEnv
import Hpl.Pass.Unbox.Conv
import Hpl.Front.CodeKit
import Hpl.Front.Rep
import Hpl.Front.IR.Names
import Hpl.Front.PrimSym
open Gear

public section

namespace Hpl.Unbox

open Std

def pure? (onces : Std.HashSet Lean.Name) (keys : HashMap Var Ty.Lean) (x : Var) : Expr → Bool
  | .call g [] => onces.contains g
  | .lit _ | .var _ | .proj .. | .mk _ | .field .. | .vmk .. | .vfield .. | .ctor .. => true
  | .conv c _ =>
    match c.kind (keys.getD x .anyTy) with
    | .box | .unbox | .natBox | .retag | .reshape => true
    | .rebox | .natSmall => false
  | .arith .. | .natCmp .. | .wide .. | .op (.clo (.test ..)) _ => true
  | .op (.arr op _) _ => (op matches .size | .usize | .get | .uget | .getBor | .ugetBor | .small _ | .mkEmpty)
  | .call .. | .prim .. | .op .. | .pap .. | .ap .. | .reset .. | .reuse .. => catchall% false

def cellValue (exts : HashMap Lean.Name ExtFn) : Expr → Bool
  | .proj .. | .field .. | .vfield .. => true
  | .prim f _ => (exts[f]?.bind (·.aop?)).any (·.arr? == some .get)
  | .op (.arr op _) _ => op.arr? == some .get
  | _ => catchall% false

private inductive CellLayout where
  | record (tag : Nat) (fields : Array (Slot × Ty)) (params : HashSet Nat)
  | sum (ctors : Array Rec)

private structure Cell where
  layout : CellLayout
  slot : Bool
  depth : Nat

private def Cell.of? (realized : Option Ctx) (read : Bool) (depth : Nat) (c : Conv) : Option Cell := do
  guard (c.layKind == .unbox)
  match c.dst with
  | .struct _ r =>
    let .ctor tag := r.lean | none
    guard c.dst.fixed?.isNone
    return ⟨.record tag r.fields.toArray (HashSet.ofList r.params), c.slot, depth⟩
  | .sum n =>
    guard read
    let a ← (← realized).adts[n]?
    guard a.byValue
    return ⟨.sum a.ctors.toArray, c.slot, depth⟩
  | _ => catchall% none

private def CellLayout.field? (layout : CellLayout) (tag : Option Nat) (i : Nat) : Option (Nat × Slot × Ty × Bool) := do
  match layout, tag with
  | .record c fields params, none =>
    let (loc, ft) ← fields[i]?
    return (c, loc, ft, match loc with | .obj j => params.contains j | _ => false)
  | .sum ctors, some c =>
    let r ← ctors[c]?
    guard (r.cidx == c)
    let (loc, ft) ← r.fields[i]?
    return (c, loc, ft, r.paramAt loc)
  | _, _ => none

private structure Read where
  loc : Slot
  convert : Option Conv := none

private def Cell.read? (s : Cell) (realized : Option Ctx) (tag : Option Nat) (i : Nat) (t : Place.TL) : Option Read := do
  let (c, loc, ft, param) ← s.layout.field? tag i
  guard (ft.sameRep t.lay)
  match loc with
  | .usize _ => guard (ft == .usize); return { loc }
  | .scalar .. => guard ft.isScalar; return { loc := loc.withTy ft }
  | .obj _ =>
    if ft == .obj then return { loc }
    let cx ← realized
    let site := if s.slot || param then some Boundary.Site.erased else none
    let slot := slotEnd cx.shaped site ft
    let cv : Conv := { src := .obj, dst := ft, slot, edge := some (.field c loc), sites := site.map ([·]) }
    guard (slot || Rep.imageCost cx.adts cx.shaped [] ft == .bounded)
    guard (cv.kind t.key != .natSmall)
    return { loc, convert := some cv }

private structure Cells where
  sources : HashSet Var := {}
  cells : HashMap Var Cell := {}
  reads : HashMap Var (Operand × Read) := {}
  projected : HashSet Var := {}
  pinned : HashSet Var := {}
  whole : HashMap Var Nat := {}
  converted : HashMap (Var × Nat) Nat := {}
  tick : Nat := 0

private def Cells.wholeUse (s : Cells) (depth : Nat) (x : Var) : Cells :=
  match s.cells[x]? with
  | none => s
  | some cell =>
    { s with
      whole := s.whole.insert x (s.tick + 1)
      tick := s.tick + 1
      pinned := if depth == cell.depth && (cell.layout matches .record ..) then s.pinned else s.pinned.insert x }

private def Cells.bind (s : Cells) (realized : Option Ctx) (read : Bool) (depth : Nat) (x : Var) (cv : Conv) : Cells :=
  match Cell.of? realized read depth cv with
  | some cell => { s with cells := s.cells.insert x cell }
  | none => s

private def Cells.read (s : Cells) (depth start : Nat) (x : Var) (a : Operand) (i : Nat) (r : Read) : Cells :=
  let parent := a.var
  let keep (s : Cells) := { s with reads := s.reads.insert x (a, r), projected := s.projected.insert parent }
  if r.convert.any (·.layKind == .unbox) then
    if s.whole.getD parent 0 > start || s.converted.getD (parent, i) 0 > start ||
        (s.cells[parent]?).any (·.depth != depth) then
      s.wholeUse depth parent
    else
      keep { s with converted := s.converted.insert (parent, i) (s.tick + 1), tick := s.tick + 1 }
  else keep s

private def cellScan (realized : Option Ctx) (c : Code) : Cells :=
  Code.walk (ρ := Nat × Cells) (fun (depth, s) _ fc => match fc with
    | .let x t _ e k =>
      let s := if t.lay == .obj && realized.any (fun cx => cellValue cx.exts e) then
          { s with sources := s.sources.insert x }
        else s
      let field (tag : Option Nat) (i : Nat) (a : Operand) :=
        match s.cells[a.var]?.bind (·.read? realized tag i t) with
        | some r =>
          let start := s.tick
          let s' := match r.convert with
            | some cv => s.bind realized true depth x cv
            | none => s
          (k (depth, s')).read depth start x a i r
        | none => k (depth, s.wholeUse depth a.var)
      match e with
      | .field i a => field none i a
      | .vfield c i a => field (some c) i a
      | .conv cv a => k (depth, (s.wholeUse depth a.var).bind realized (s.sources.contains a.var) depth x cv)
      | _ => catchall% k (depth, e.vars.foldl (·.wholeUse depth ·) s)
    | .jp _ _ _ b k => k (depth, b (depth + 1, s))
    | .jmp _ xs => xs.foldl (fun s a => s.wholeUse depth a.var) s
    | .cases x alts d =>
      let s := if s.cells[x.var]?.any (·.layout matches .sum _) then s else s.wholeUse depth x.var
      let s := alts.foldl (fun s a => a.2 (depth, s)) s
      match d with | some a => a (depth, s) | none => s
    | .ret x => s.wholeUse depth x.var
    | .inc x _ k | .dec x k => k (depth, { s with pinned := s.pinned.insert x })
    | .unreachable => s) (0, {}) c

private def Cells.defer (s : Cells) (x : Var) : Bool :=
  !s.pinned.contains x && (s.projected.contains x || (s.cells.contains x && !s.whole.contains x))

private structure Pending where
  tl : Place.TL
  ct : Bool
  conv : Conv
  src : Operand

private def Pending.source (p : Pending) (a : Operand) : Operand :=
  a.subst fun _ => if p.ct then { p.src with cast := some p.tl.ty } else p.src

private structure CellEnv where
  pending : TreeMap Var Pending := {}
  ren : TreeMap Var Var := {}

private def CellEnv.sub (env : CellEnv) (a : Operand) : Operand :=
  a.map fun x => env.ren.getD x x

private structure CellState where
  next : Nat
  bound : HashSet Var := {}

private instance : Supply .var CellState := { get := CellState.next, set := fun s n => { s with next := n } }

private abbrev CellM := StateM CellState

private def CellEnv.force (env : CellEnv) (xs : List Var) (k : CellEnv → CellM Code) : CellM Code := do
  if env.pending.isEmpty then return ← k env
  let mut env := env
  let mut pre := #[]
  for x in xs do
    let some p := env.pending[x]? | continue
    let y ← if (← get).bound.contains x then fresh else pure x
    if y == x then modify fun s => { s with bound := s.bound.insert x }
    pre := pre.push (y, p)
    env := { pending := env.pending.erase x, ren := if y == x then env.ren else env.ren.insert x y }
  return pre.foldr (fun (y, p) b => .let y p.tl p.ct (.conv p.conv p.src) b) (← k env)

private def cellGo (cells : Cells) (body : Code) : CellM Code :=
  Code.walk (ρ := CellEnv) (fun env _ fc => match fc with
    | .let x t ct e k => do
      let bind (cv : Conv) (a : Operand) : CellM Code := do
        if cells.defer x then
          k { env with pending := env.pending.insert x ⟨t, ct, cv, a⟩ }
        else return .let x t ct (.conv cv a) (← k env)
      if let some (a, r) := cells.reads[x]? then
        if let some p := env.pending[a.var]? then
          let proj := Expr.proj r.loc (p.source a)
          match r.convert with
          | none => return .let x t ct proj (← k env)
          | some cv =>
            let v ← fresh
            let raw := { t.produced .obj with facts := { src := t.facts.src } }
            return .let v raw ct proj (← bind cv (.of v))
      if let .conv cv a := e then
        if cells.cells.contains x then return ← bind cv a
      env.force e.vars fun env => do
        let e := if env.ren.isEmpty then e else e.mapOps env.sub
        return .let x t ct e (← k env)
    | .jp j ps jc b k => return .jp j ps jc (← b env) (← k env)
    | .jmp j xs => env.force (xs.map (·.var)) fun env => pure (.jmp j (xs.map env.sub))
    | .cases x alts d =>
      let branch (env : CellEnv) (y : Operand) : CellM Code := do
        let alts ← alts.mapM fun (i, a) => return (i, ← a env)
        return .cases y alts (← d.mapM (· env))
      match env.pending[x.var]?.filter (·.conv.dst matches .sum _) with
      | some p => branch env (p.source x)
      | none => env.force [x.var] fun env => branch env (env.sub x)
    | .ret x => env.force [x.var] fun env => pure (.ret (env.sub x))
    | .inc x n k => return .inc x n (← k env)
    | .dec x k => return .dec x (← k env)
    | .unreachable => pure .unreachable) {} body

def cellSums (ctx : Ctx) (c : Code) : List Var :=
  let leanBox (cv : Conv) := !cv.slot || Ty.sameBox ctx.adts ctx.shaped [] cv.held
  let bump (m : HashMap Var Nat) (y : Var) := m.insert y (m.getD y 0 + 1)
  let scan (defs : HashMap Var (Var × Bool)) (bad alt : HashMap Var Nat) (fld : HashMap Var Var) (st : HashSet Var) (c : Code) :
      HashMap Var (Var × Bool) × HashMap Var Nat × HashMap Var Nat × HashMap Var Var × HashSet Var := Code.walk (fun (r : HashMap Var (Var × Bool) × HashMap Var Nat × HashMap Var Nat × HashMap Var Var × HashSet Var) _ fc =>
    let (defs, bad, alt, fld, st) := r
    match fc with
    | .let y t _ e k =>
      let defs := match e with
        | .conv c x =>
          match c.layKind, c.held with
          | .unbox, .sum n =>
            if (ctx.adts[n]?).any (·.vals.any (·.any (· matches .sum _ | .struct ..))) && leanBox c then
              defs.insert y (x.var, false)
            else defs
          | .box, _ | .unbox, _ | .rebox, _ | .natBox, _ | .natSmall, _ | .retag, _ | .reshape, _ => defs
        | .vmk .. => defs.insert y (y, true)
        | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => defs
      let fld := match e with
        | .vfield _ _ s => if (t.lay matches .sum _ | .struct ..) && (defs[s.var]?.map (·.2)) == some false then fld.insert y s.var else fld
        | _ => fld
      let st := match e with
        | .conv c s => if c.layKind == Conv.Kind.box then (match fld[s.var]? with | some c => st.insert c | none => st) else st
        | _ => st
      let (bad, alt) := match e with
        | .vfield _ _ s => (bad, if (defs[s.var]?.map (·.2)) == some true then bump alt s.var else alt)
        | .conv c s =>
          match c.layKind with
          | .box =>
            match defs[s.var]? with
            | some (_, false) => (bad, bump alt s.var)
            | some (_, true) => (if leanBox c then bad else bump bad s.var, alt)
            | none => (bad, alt)
          | .unbox | .rebox | .natBox | .natSmall | .retag | .reshape => ((Expr.vars e).foldl bump bad, alt)
        | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .op .. | .reset .. | .reuse .. | .wide .. => ((Expr.vars e).foldl bump bad, alt)
      k (defs, bad, alt, fld, st)
    | .jp _ _ _ b k => k (b r)
    | .jmp _ xs => (defs, xs.foldl (fun m a => bump m a.var) bad, alt, fld, st)
    | .cases x alts d =>
      let alt := if (defs[x.var]?.map (·.2)) == some true then bump alt x.var else alt
      let r := alts.foldl (fun r a => a.2 r) (defs, bad, alt, fld, st)
      match d with | some a => a r | none => r
    | .ret x => (defs, bump bad x.var, alt, fld, st)
    | .inc x _ k | .dec x k => k (defs, bump bad x, alt, fld, st)
    | .unreachable => r) (defs, bad, alt, fld, st) c
  let (defs, bad, alt, _, st) := scan {} {} {} {} {} c
  defs.toList.filterMap fun (y, x, mk) => if bad.getD y 0 + alt.getD y 0 == 0 && (mk || st.contains y) then some x else none

def consumer (x : Var) (c : Code) : Option Peer := c.find? fun
  | .let _ _ _ e _ =>
    match e with
    | .prim f xs => if xs.any (·.var == x) then some { text := s!"an argument of `{f}`", fn := f } else none
    | .call f xs => if xs.any (·.var == x) then some { text := s!"an argument of `{f}`", fn := f } else none
    | .ctor _ _ _ _ fs => if fs.any (·.2.var == x) then some { text := "a field of a constructor in Lean's layout" } else none
    | .pap f _ _ xs => if xs.any (·.var == x) then some { text := s!"a value the closure of `{f}` holds", fn := f } else none
    | .ap _ xs => if xs.any (·.var == x) then some { text := "an argument of a closure call" } else none
    | .lit .. | .var .. | .proj .. | .conv .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => if (Expr.vars e).contains x then some { text := "a conversion" } else none
    | .op o xs => match o.name? with
      | some f => if xs.any (·.var == x) then some { text := s!"an argument of `{f}`", fn := f } else none
      | none => none
  | .jmp _ xs => if xs.any (·.var == x) then some { text := "a join point argument" } else none
  | .ret y => if y.var == x then some { text := "the result, in Lean's ABI" } else none
  | .jp .. | .cases .. | .unreachable | .inc .. | .dec .. => none

def producer (y : Var) (c : Code) : Option Peer := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let x _ _ e k =>
    if x != y then k () else match e with
      | .prim f _ | .call f _ => some { text := s!"the result of `{f}`", fn := f }
      | .proj _ z => some { text := s!"a field of x_{z}" }
      | .ap .. => some { text := "the result of a closure" }
      | .lit .. | .var .. | .ctor .. | .conv .. | .pap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => none
      | .op o _ => match o.name? with
        | some f => some { text := s!"the result of `{f}`", fn := f }
        | none => none
  | .jp _ _ _ b k => (b ()).orElse k
  | .cases _ alts d => (alts.findSome? (·.2 ())).orElse fun _ => d.bind (· ())
  | .inc _ _ k | .dec _ k => k ()
  | .jmp .. | .ret .. | .unreachable => none) () c

def constProducer (y : Var) (c : Code) : Option Lean.Name := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let x _ _ e k =>
    if x != y then k () else match e with
      | .call f [] | .prim f [] => some f
      | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none
  | .jp _ _ _ b k => (b ()).orElse k
  | .cases _ alts d => (alts.findSome? (·.2 ())).orElse fun _ => d.bind (· ())
  | .inc _ _ k | .dec _ k => k ()
  | .jmp .. | .ret .. | .unreachable => none) () c

def deepTy (adts : HashMap Ty.Key AdtInfo) : Ty → Bool
  | .adt n => (adts[n]?.map (·.deep)).getD true
  | t => t.holdsArr adts

def linArg (f : Lean.Name) : Bool :=
  [``List.lengthTR, ``List.length, ``List.toArrayImpl, ``List.toArrayAux].contains (Prim.base f) ||
  [`Array.toList, `Array.toListImpl, `Array.mk, `List.toArray].contains f
def linRes (f : Lean.Name) : Bool :=
  [``Array.ofFn, ``List.toArrayImpl, ``List.toArrayAux].contains (Prim.base f) ||
  [`Array.mk, `List.toArray, `Array.toList, `Array.toListImpl].contains f

def callee? (lib : Lean.Name → Option Lean.Name) : Expr → Option Lean.Name
  | .prim f _ => some f
  | .call f _ => some ((lib f).getD f)
  | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none

def linearUses (lib : Lean.Name → Option Lean.Name) (x : Var) (c : Code) : Bool := !c.any fun
  | .let _ _ _ e _ => (Expr.vars e).contains x && !(callee? lib e).any linArg
  | .jmp _ xs => xs.any (·.var == x)
  | .cases y .. | .ret y => y.var == x
  | .jp .. | .unreachable | .inc .. | .dec .. => false

def emptyRes (f : Lean.Name) : Bool := Prim.emptyOf? f == some .arr

def linearProducer (lib : Lean.Name → Option Lean.Name) (y : Var) (c : Code) : Option Lean.Name := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let x _ _ e k => if x != y then k () else (callee? lib e).filter fun f => linRes f || emptyRes f
  | .jp _ _ _ b k => (b ()).orElse k
  | .cases _ alts d => (alts.findSome? (·.2 ())).orElse fun _ => d.bind (· ())
  | .inc _ _ k | .dec _ k => k ()
  | .ret _ | .jmp .. | .unreachable => none) () c

def slowAps (c : Code) : List (Var × List Var) :=
  let tested := c.collect fun
    | .let _ _ _ (.op (.clo (.test ..)) [c]) _ => [c.var]
    | _ => []
  c.collect fun
    | .let x _ _ (.ap c ys) _ => if tested.contains c.var then [(x, ys.map (·.var))] else []
    | _ => []

def conversionsIn (lib : Lean.Name → Option Lean.Name) (adts : HashMap Ty.Key AdtInfo) (shaped : HashSet Ty.Key) (whole : Code) (skip : Code → Bool) (slow : List (Var × List Var)) (c : Code) :
    List Crossing := c.collect fun
  | .let x tx _ e k =>
    let slowNote := "; only for a closure no guard names (the guard's lean_apply)"
    let slowIn := slow.any (·.2.contains x)
    let slowOut (y : Var) := slow.any (·.1 == y)
    let linIn := if slowIn then slowNote else if linearUses lib x k then "; the call is O(n) in it itself" else ""
    let linOut (y : Var) : Peer := match linearProducer lib y whole with
      | some f => { text := if emptyRes f then s!"; `{f}` gives an empty array" else s!"; `{f}` is O(n) in it itself", fn := f }
      | none => { text := "" }
    let lo (y : Var) : Peer := if slowOut y then { text := slowNote } else linOut y
    let constOut (y : Var) : Peer := match constProducer y whole with
      | some f => { text := s!"; `{f}` is a constant", fn := f }
      | none => { text := "" }
    let here := match e with
      | .conv c y =>
        let t := c.held
        let deep := Rep.conversionCost adts shaped c == .walk
        match c.kind tx.key with
        | .box => match t with
          | .u64 | .usize | .f64 | .f32 | .struct .. | .arr _ | .adt _ | .sum _ =>
            let u := consumer x whole
            [{ site := x, dir := .box, text := s!"box {t.show} for {(u.map (·.text)).getD "a later use"}{if deep then linIn else ""}",
               peer := u.bind (·.fn), refuses := deep && !skip k && linIn.isEmpty }]
          | .bool | .u8 | .u16 | .u32 | .obj | .int | .u128 => []
        | .unbox =>
          if t matches .adt _ then
            let l := lo y.var
            [{ site := x, dir := .unbox, text := s!"unbox {t.show} (x_{y}{if deep then ", O(n) copy of a Lean value" ++ l.text else ""})",
               peer := if deep then l.fn else none, refuses := deep && !skip k && l.text.isEmpty }]
          else if !deep then [] else
            let l := lo y.var
            let pr := producer y.var whole
            let co := constOut y.var
            [{ site := x, dir := .unbox, text := s!"unbox {t.show} (x_{y}{(pr.map (", " ++ ·.text)).getD ""}, O(n) copy of a Lean array{l.text}{co.text})",
               peer := ((pr.bind (·.fn)).orElse fun _ => l.fn).orElse fun _ => co.fn, refuses := !skip k && l.text.isEmpty && (constProducer y.var whole).isNone }]
        | .rebox | .natBox | .natSmall | .retag | .reshape => []
      | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => []
    here
  | .jp .. | .cases .. | .jmp .. | .ret .. | .unreachable | .inc .. | .dec .. => []

def conversions (lib : Lean.Name → Option Lean.Name) (adts : HashMap Ty.Key AdtInfo) (shaped : HashSet Ty.Key) (whole : Code) (skip : Code → Bool := fun _ => false) (c : Code) : List Crossing :=
  conversionsIn lib adts shaped whole skip (slowAps whole) c

def callsStoppingAtRc (c : Code) : List Lean.Name := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let _ _ _ (.call f _) k => f :: k ()
  | .let _ _ _ _ k => k ()
  | .jp _ _ _ b k => b () ++ k ()
  | .cases _ alts d => alts.flatMap (·.2 ()) ++ ((d.map (· ())).getD [])
  | .jmp .. | .ret .. | .unreachable | .inc .. | .dec .. => []) () c

def papSites (c : Code) : List (Lean.Name × Nat × Nat) := c.collect fun
  | .let _ _ _ (.pap g _ n ys) _ => [(g, n, ys.length)]
  | _ => []

def staticClos (c : Code) : List (Lean.Name × Nat × Nat) := c.collect fun
  | .let _ _ _ (.lit (.static v)) _ => go v
  | _ => []
where
  go : SVal → List (Lean.Name × Nat × Nat)
    | .clo f _ n fs => (f, n, fs.length) :: fs.flatMap go
    | .ctor _ fs => fs.flatMap go
    | .scalar _ | .str _ => []

structure Loopy where
  g : HashMap Lean.Name (List Lean.Name) := {}
  refs : HashMap Lean.Name (Array Lean.Name) := {}
  tops : HashMap Lean.Name (HashSet Lean.Name × HashSet Lean.Name) := {}
  out : HashSet Lean.Name := {}
  entry : HashMap Lean.Name (HashSet Lean.Name) := {}

def Loopy.update (st : Loopy) (names : List Lean.Name) (changed : List (Lean.Name × List Lean.Name)) : Loopy := Id.run do
  let g : Graph Lean.Name := changed.foldl (fun g (n, es) => g.insert n es) st.g
  let dirty : HashSet Lean.Name := changed.foldl (init := {}) fun s (n, _) =>
    let s := s.insert n
    if st.g.contains n then s else (st.refs.getD n #[]).foldl (·.insert ·) s
  let refs := changed.foldl (init := st.refs) fun m (n, es) =>
    es.foldl (fun m t => if g.contains t then m else m.insert t ((m.getD t #[]).push n)) (m.erase n)
  let comps := Graph.sccs g names
  let compOf : HashMap Lean.Name Nat := comps.zipIdx.foldl (fun m (c, i) => c.foldl (fun m v => m.insert v i) m) {}
  let succ (v : Lean.Name) : List Lean.Name := (g.getD v []).filter g.contains
  let cyclic := Graph.cyclic g
  let mut below : Array Bool := .replicate comps.size false
  for k in [0:comps.size] do
    let c := comps.size - 1 - k
    unless below[c]! || cyclic comps[c]! do continue
    for v in comps[c]! do
      for w in succ v do
        let cw := compOf.getD w c
        if cw != c then below := below.set! cw true
  let out := Graph.reach g (comps.toList.filter cyclic).flatten (lifo := true)
  let mut mark : Array Nat := .replicate comps.size 0
  let mut down : Array (Array Nat) := #[]
  let mut outside : Array (List Lean.Name) := #[]
  for i in [0:comps.size] do
    let mut ks : Array Nat := #[]
    outside := outside.push (comps[i]!.flatMap fun v => (g.getD v []).filter (!g.contains ·))
    for v in comps[i]! do
      for w in succ v do
        let cw := compOf.getD w i
        if cw != i && mark[cw]! != i + 1 then
          mark := mark.set! cw (i + 1)
          ks := ks.push cw
    down := down.push ks
  let mut seen : Array Nat := .replicate comps.size 0
  let mut entry : HashMap Lean.Name (HashSet Lean.Name) := {}
  let mut tops : HashMap Lean.Name (HashSet Lean.Name × HashSet Lean.Name) := {}
  for i in [0:comps.size] do
    let c := comps[i]!
    if cyclic c && !below[i]! then
      let old := (c.head?.bind (st.tops[·]?)).filter fun (ms, r) =>
        ms.size == c.length && c.all ms.contains && !dirty.fold (fun b x => b || r.contains x) false
      let mut ms : HashSet Lean.Name := {}
      let mut r : HashSet Lean.Name := {}
      match old with
      | some (ms0, r0) =>
        ms := ms0
        r := r0
      | none =>
        let mut stack : Array Nat := #[i]
        seen := seen.set! i (i + 1)
        for _ in [0:comps.size] do
          let some k := stack.back? | break
          stack := stack.pop
          r := comps[k]!.foldl (·.insert ·) r
          r := outside[k]!.foldl (·.insert ·) r
          for j in down[k]! do
            if seen[j]! != i + 1 then
              seen := seen.set! j (i + 1)
              stack := stack.push j
        ms := c.foldl (·.insert ·) ms
      for f in c do
        entry := entry.insert f r
        tops := tops.insert f (ms, r)
  return { g, refs, tops, out, entry }

def loopyBy (edges : Decl → List Lean.Name) (p : Program) : HashSet Lean.Name × HashMap Lean.Name (HashSet Lean.Name) :=
  let l := ({} : Loopy).update (p.decls.map (·.name)) (p.decls.map fun d => (d.name, edges d))
  (l.out, l.entry)

def loopy (p : Program) : HashSet Lean.Name × HashMap Lean.Name (HashSet Lean.Name) :=
  loopyBy (fun d => callsStoppingAtRc d.body ++ (papSites d.body).map (·.1)) p

def leaves (cyc : HashSet Lean.Name) (c : Code) : Bool := !c.any fun
  | .let _ _ _ (.call f _) _ | .let _ _ _ (.pap f ..) _ => cyc.contains f
  | .jp .. | .jmp .. => true
  | _ => catchall% false

def dropSumSig (d : Decl) : Decl :=
  let ps := d.formals.map (·.x)
  let used := d.body.usedBesidesRet
  let d := d.keepWants fun x t => !(t matches .sum _ && (ps.contains x || !used.contains x))
  { d with ret := d.ret.keepHint fun t => !t.tupOnly && !(t matches .sum _) }

def bodyCheck (name : Lean.Name) (params : List (Var × Place.TL)) (body : Code) : Except Error Unit :=
  let tys : HashMap Var Ty := params.foldl (fun m q => m.insert q.1 q.2.lay) {}
  if !(params.all fun q => tys[q.1]? == some q.2.lay) then
    throw (.other s!"internal: unbox: a parameter of {name} is bound in two layouts")
  else
    let Γ := body.foldBinders (fun m x t => m.insert x t.lay) tys
    match (Layout.readsC body).find? (!Γ.contains ·) with
    | some x => throw (.other s!"internal: unbox: x_{x} is read in {name} and not bound")
    | none => pure ()

def cellReads (realized : Option Ctx) (d : Decl) : Except Error Decl := do
  unless d.body.any (fun
    | .let _ _ _ (.conv cv _) _ => cv.layKind == .unbox && ((cv.dst matches .struct ..) || (realized.isSome && (cv.dst matches .sum _)))
    | _ => catchall% false) do return d
  let s := cellScan realized d.body
  let s := if realized.isSome then s else { s with pinned := s.pinned.insertMany s.whole.keys }
  unless s.cells.any (fun x _ => s.defer x) do return d
  let body := (cellGo s d.body).run' { next := d.firstVar }
  bodyCheck d.name d.params body
  return { d with body }

def newFormals (d : Decl) (ps : List Ty) : List Decl.Param :=
  (d.formals.zip ps).map fun (p, t) => { p with tl := p.tl.relay t, borrowed := p.borrowed && t.holds }

def newParams (d : Decl) (ps : List Ty) : List (Var × Place.TL) := (newFormals d ps).map Decl.Param.binder

def lets (c : Code) : Nat := c.fold (fun n c => if c matches .let .. then n + 1 else n) 0

structure BodyIndex where
  defs : HashMap Var Expr
  users : HashMap Var (Array (Var × Expr))
  jmps : HashMap Var (Array Var)
  rets : HashSet Var
  lets : Nat

def BodyIndex.of (body : Code) : BodyIndex := Id.run do
  let ns := Code.nodes body
  let jps : HashMap JoinId (List Var) := ns.foldl (fun m n => match n with | .jp j ps _ _ _ => m.insert j (ps.map (·.1)) | _ => m) {}
  let mut ix : BodyIndex := { defs := {}, users := {}, jmps := {}, rets := {}, lets := 0 }
  for n in ns do
    match n with
    | .let z _ _ e _ =>
      ix := { ix with defs := ix.defs.insertIfNew z e, lets := ix.lets + 1 }
      let mut seen : HashSet Var := {}
      for v in (Expr.vars e) do
        unless seen.contains v do
          seen := seen.insert v
          ix := { ix with users := ix.users.insert v ((ix.users.getD v #[]).push (z, e)) }
    | .jmp j xs =>
      for (a, q) in xs.zip (jps.getD j []) do ix := { ix with jmps := ix.jmps.insert a.var ((ix.jmps.getD a.var #[]).push q) }
    | .ret y => ix := { ix with rets := ix.rets.insert y.var }
    | .jp .. | .cases .. | .unreachable | .inc .. | .dec .. => pure ()
  return ix

private def callSite : Expr → Bool
  | .call .. | .prim .. | .op (.clo (.call _)) _ => true
  | _ => catchall% false

def retarget (to : Var → Lean.Name → Lean.Name) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ z t ct e _ k => match e with
      | .call g xs => .let z t ct (.call (to z g) xs) k
      | _ => .let z t ct e k
    cases := fun _ x alts d => .cases x alts d }) () c

inductive Access where
  | slot (s : Slot)
  | field (i : Nat)
  | variant (c i : Nat)
  | element (i : Var)
  | builder
  deriving BEq, Hashable

abbrev FlowValue := Var × List Access

def forwarded? (keys : HashMap Var Ty.Lean) (x : Var) (e : Expr) (path : List Access) : Option FlowValue := do
  let via (a : Operand) (p : List Access) : Option FlowValue :=
    if a.cast.isSome then none else some (a.var, p)
  match e, path with
  | .var y, _ => via y path
  | .conv c y, _ =>
    guard ((c.kind (keys.getD x .anyTy)) matches .box | .unbox)
    via y path
  | .proj s y, _ => via y (.slot s :: path)
  | .field i y, _ => via y (.field i :: path)
  | .vfield c i y, _ => via y (.variant c i :: path)
  | .ctor _ _ _ _ fs, .slot s :: p => via (← fs.find? (·.1.sameAt s)).2 p
  | .mk ys, .field i :: p => via (← ys[i]?) p
  | .vmk c ys, .variant c' i :: p => guard (c == c'); via (← ys[i]?) p
  | .op (.arr op _) [a, i], _ =>
    guard (op.owned == .get || op.owned == .uget)
    via a (.element i.var :: path)
  | .op (.arr op _) [_, i, v], .element j :: p =>
    guard ((op == .set || op == .uset) && i.var == j)
    via v p
  | .prim f ys, _ =>
    if isCopy f then via (← ys.getLast?) path else
    let a ← ys[← Prim.arg? f .arr]?
    match Prim.op? f with
    | some (.markLinear _) => via a path
    | some (.arr .arr op) =>
      let i ← ys[← Prim.arg? f .idx]?
      if op.owned == .get || op.owned == .uget then via a (.element i.var :: path) else
      let .element j :: p := path | none
      guard ((op == .set || op == .uset) && i.var == j)
      via (← ys[← Prim.arg? f .val]?) p
    | _ => none
  | _, _ => catchall% none

private structure CallbackFrame where
  keys : HashMap Var Ty.Lean := {}
  defs : HashMap Var (Place.TL × Expr) := {}
  jumps : HashMap Var (List Var) := {}
  results : List Var := []

private def CallbackFrame.of (d : Decl) : CallbackFrame := Id.run do
  let mut fr : CallbackFrame := { keys := d.keyMap }
  let mut joins : HashMap JoinId (List Var) := {}
  for n in d.body.nodes do
    match n with
    | .let y t _ e _ => fr := { fr with defs := fr.defs.insert y (t, e) }
    | .jp j ps _ _ _ => joins := joins.insert j (ps.map (·.1))
    | .jmp j xs =>
      for (p, arg) in (joins.getD j []).zip xs do
        fr := { fr with jumps := fr.jumps.insert p (arg.var :: fr.jumps.getD p []) }
    | .ret y => fr := { fr with results := y.var :: fr.results }
    | .cases .. | .inc .. | .dec .. | .unreachable => pure ()
  return fr

private def callbackOp (op : AOp) (arg : Prim.Role → Option Var) : Option (List Var × Option Var) := do
  match op with
  | .mkEmpty => pure ([], none)
  | .replicate => pure ([← arg .val], none)
  | .append => pure ([← arg .arr, ← arg .arr2], none)
  | .push => pure ([← arg .arr, ← arg .val], none)
  | .set | .set! | .uset => pure ([← arg .arr, ← arg .val], some (← arg .idx))
  | .get! | .getBor! => pure ([← arg .arr, ← arg .dflt], none)
  | .get | .uget | .getBor | .ugetBor | .pop | .swap | .swapIfInBounds | .reverse | .shrink | .extract =>
    pure ([← arg .arr], none)
  | .size | .usize | .small _ => none

private def callbackArray? : Expr → Option (List Var × Option Var)
  | .prim f ys => do
    let row ← Prim.row? f
    let roles := row.layout f
    let roles := if roles.length == ys.length then roles else roles.filter fun r => r != .ty && r != .prf
    guard (roles.length == ys.length)
    let get (r : Prim.Role) := (roles.idxOf? r).bind fun i => ys[i]?.map (·.var)
    match row.op with
    | .arr .arr op => callbackOp op get
    | .empty .arr => pure ([], none)
    | .setIfInBounds .arr => pure ([← get .arr, ← get .val], none)
    | _ => none
  | .op (.arr op _) xs =>
    callbackOp op fun r => do
      let i ← match r with
        | .arr => op.arrayArg
        | .idx | .arr2 => some 1
        | .val => some (if op == .push || op == .replicate then 1 else 2)
        | .dflt => some 0
        | _ => none
      return (← xs[i]?).var
  | _ => catchall% none

private def CallbackFrame.sources (fr : CallbackFrame) (x : Var) (e : Expr) : Option (List Var) := do
  if let some (xs, idx) := callbackArray? e then
    if let (a :: rest, some i) := (xs, idx) then
      if let some (old :: _, some j) := fr.defs[a]?.bind (callbackArray? ·.2) then
        if i == j then return old :: rest
    return xs
  let (y, path) ← forwarded? fr.keys x e []
  if path.isEmpty then return [y]
  let (z, []) ← forwarded? fr.keys y (← fr.defs[y]?).2 path | none
  return [z]

private def nonCallbackArray (t : Place.TL) : Bool :=
  (t.ty matches .array (.data ..) | .array .leaf | .array .scalar) &&
  t.key.elem?.any fun k =>
    k.elem?.isNone && k.spine?.any fun (h, _) =>
      h != ``lcAny && h != ``lcErased

def callbackTargets (decls : HashMap Lean.Name Decl) (d : Decl) (x : Var) : Option (List (Lean.Name × Nat)) := do
  let decl? (f : Lean.Name) := if f == d.name then some d else decls[f]?
  let mut frames : HashMap Lean.Name CallbackFrame := {}
  let mut inputs : HashMap (Lean.Name × Var) (List (Lean.Name × Var)) := {}
  let mut seen : HashSet (Lean.Name × Var) := {}
  let mut work := [(d.name, x)]
  let mut targets := []
  let mut empty := false
  while !work.isEmpty do
    let (f, y) :: rest := work | break
    work := rest
    if seen.contains (f, y) then continue
    seen := seen.insert (f, y)
    let fn ← decl? f
    if !frames.contains f then frames := frames.insert f (CallbackFrame.of fn)
    let fr ← frames[f]?
    if let some t := fn.params.lookup y then
      if f == d.name then
        guard (nonCallbackArray t)
        empty := true
      work := inputs.getD (f, y) [] ++ work
    else if let some args := fr.jumps[y]? then
      work := args.map (f, ·) ++ work
    else
      let (t, e) ← fr.defs[y]?
      match e with
      | .pap g _ n ys =>
        guard (ys.length < n)
        targets := (g, ys.length) :: targets
      | .lit (.static (.clo g _ n ys)) =>
        guard (ys.length < n)
        targets := (g, ys.length) :: targets
      | .call g ys =>
        let callee ← decl? g
        guard (callee.params.length == ys.length)
        if !frames.contains g then frames := frames.insert g (CallbackFrame.of callee)
        let returns := (← frames[g]?).results
        guard (!returns.isEmpty)
        for ((p, _), a) in callee.params.zip ys do
          if seen.contains (g, p) then work := (f, a.var) :: work
          else inputs := inputs.insert (g, p) ((f, a.var) :: inputs.getD (g, p) [])
        work := returns.map (g, ·) ++ work
      | .lit .. | .var .. | .prim .. | .ctor .. | .proj .. | .conv ..
      | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op ..
      | .reset .. | .reuse .. | .wide .. =>
        if let some ys := fr.sources y e then
          if ys.isEmpty then empty := true
          work := ys.map (f, ·) ++ work
        else
          guard (nonCallbackArray t)
          empty := true
  guard (empty || !targets.isEmpty)
  return targets.reverse.eraseDups

structure LayoutClasses where
  reps : HashMap Var Var := {}
  members : HashMap Var (Array Var) := {}
  components : List (Var × Access × Var) := []
  changed : Bool := false

def LayoutClasses.root (u : LayoutClasses) (x : Var) : Var := u.reps.getD x x

def LayoutClasses.link (u : LayoutClasses) (x y : Var) : LayoutClasses :=
  let a := u.root x
  let b := u.root y
  if a == b then u else
  let xs := u.members.getD a #[a]
  let ys := u.members.getD b #[b]
  let (a, xs, b, ys) := if xs.size < ys.size then (a, xs, b, ys) else (b, ys, a, xs)
  { u with reps := xs.foldl (fun m i => m.insert i b) u.reps
           members := (u.members.erase a).insert b (ys ++ xs), changed := true }

def LayoutClasses.component (u : LayoutClasses) (x : Var) (i : Access) (v : Var) : LayoutClasses :=
  { u with components := (x, i, v) :: u.components }

def LayoutClasses.close (u : LayoutClasses) : LayoutClasses := Id.run do
  let mut u := u
  for _ in [0:u.components.length + 1] do
    let mut atSlot : HashMap (Var × Access) Var := {}
    u := { u with changed := false }
    for (a, slot, x) in u.components do
      let addr := (u.root a, slot)
      match atSlot[addr]? with
      | none => atSlot := atSlot.insert addr x
      | some y => u := u.link x y
    unless u.changed do break
  return u

def LayoutClasses.bind (u : LayoutClasses) (keys : HashMap Var Ty.Lean) (x : Var) (e : Expr) : LayoutClasses :=
  match e with
  | .ctor _ _ _ _ fs => fs.foldl (fun u (s, v) => u.component x (.slot s) v.var) u
  | .mk ys => ys.zipIdx.foldl (fun u (a, i) => u.component x (.field i) a.var) u
  | .vmk c ys => ys.zipIdx.foldl (fun u (a, i) => u.component x (.variant c i) a.var) u
  | .op (.lb .link) [b, c, _] => (u.link b.var x).component b.var .builder c.var
  | .op (.lb .fin) [b, v] => (u.link x v.var).component b.var .builder x
  | .prim f args =>
    let atRole (r : Prim.Role) := (Prim.arg? f r).bind (args[·]?)
    match Prim.op? f, atRole .arr with
    | some (.arr .arr op), some a =>
      if op.writes || op == .extract then
        let u := u.link x a.var
        if op == .append then (atRole .arr2).elim u fun b => u.link x b.var else u
      else match forwarded? keys x e [] with
        | some (y, [i]) => u.component y i x
        | _ => u
    | some (.setIfInBounds _), some a | some (.markLinear _), some a => u.link x a.var
    | _, _ => if isCopy f then args.getLast?.elim u fun a => u.link x a.var else u
  | _ => catchall% match forwarded? keys x e [] with
    | some (y, []) => u.link x y
    | some (y, [i]) => u.component y i x
    | _ => u

def LayoutClasses.nested (u : LayoutClasses) (d : Decl) (deep : Ty → Bool) (roots : HashSet Var) : HashSet Var := Id.run do
  if u.components.isEmpty || roots.isEmpty then return roots
  let wants := d.wants
  let eligible : HashSet Var := wants.fold (fun h x t => if deep t then h.insert (u.root x) else h) {}
  let mut fields : HashMap (Var × Access) Var := {}
  let mut children : Graph Var := {}
  for (x, i, y) in u.components do
    let parent := u.root x
    if !eligible.contains parent then continue
    let child := u.root y
    fields := fields.insert (parent, i) child
    children := children.insert parent (child :: children.getD parent [])
  let variants : HashMap Var (List Var) := fields.fold (init := {}) fun m (p, i) y => match i with
    | .variant .. => if eligible.contains y then m.insert p (y :: m.getD p []) else m
    | .slot _ | .field _ | .element _ | .builder => m
  let mut parents : Graph Var := {}
  let mut need : HashMap Var Nat := {}
  for (x, t) in wants do
    let .struct _ desc := t | continue
    let parent := u.root x
    if need.contains parent || !children.contains parent then continue
    let slots := desc.fields.zipIdx.filter fun ((_, ty), _) => deep ty
    if slots.isEmpty then continue
    let some parts := slots.mapM fun ((slot, _), i) =>
      fields[(parent, Access.slot slot)]? <|> fields[(parent, Access.field i)]? | continue
    need := need.insert parent parts.length
    for y in parts do parents := parents.insert y (parent :: parents.getD y [])
  for (x, t) in wants do
    let .sum _ := t | continue
    let parent := u.root x
    if need.contains parent then continue
    let some parts := variants[parent]? | continue
    need := need.insert parent parts.length
    for y in parts do parents := parents.insert y (parent :: parents.getD y [])
  let mut all := roots
  let mut todo := roots.toList
  for _ in [0:roots.size + 2 * u.components.length] do
    let x :: rest := todo | break
    todo := rest
    for y in children.getD x [] do
      unless all.contains y do
        all := all.insert y
        todo := y :: todo
    for y in parents.getD x [] do
      if all.contains y then continue
      let n := need.getD y 0
      if n == 1 then
        all := all.insert y
        todo := y :: todo
      else need := need.insert y (n - 1)
  return all

private def LayoutClasses.rebuilt (u : LayoutClasses) (d : Decl) (ns : List Code)
    (adts : HashMap Ty.Key AdtInfo) (deep : Ty → Bool) : LayoutClasses := Id.run do
  if !ns.any (· matches .let _ _ _ (.ctor ..) _) then return u
  let wants := d.wants
  let mut fields : HashMap Var (Var × Slot) := {}
  let mut out := u
  for n in ns do
    let .let x _ _ e _ := n | continue
    match e with
    | .proj slot a =>
      if a.cast.isNone then fields := fields.insert x (a.var, slot)
    | .var a =>
      if let some origin := fields[a.var]? then
        if a.cast.isNone then fields := fields.insert x origin
    | .ctor tag _ _ _ fs =>
      let some ty@(.adt k) := wants[x]? | continue
      unless deep ty do continue
      let some desc := adts[k]?.bind (·.ctors.find? (·.cidx == tag)) | continue
      unless desc.fields.any (·.2 == ty) do continue
      for (slot, a) in fs do
        let some (y, src) := fields[a.var]? | continue
        unless a.cast.isNone && src == slot && wants[y]? == some ty do continue
        let some payload := desc.fields.lookup slot | continue
        if payload != ty && payload != slot.ty then out := out.link x y
    | _ => catchall% pure ()
  return if out.changed then out.close else out

abbrev FlatSignature := Lean.Name × (List Ty × Ty)

structure PinPaths where
  must : HashMap FlowValue Lean.Name := {}
  pending : HashSet FlowValue := {}
  witness : Option Lean.Name := none
  live : Bool := true
  deriving Inhabited

def PinPaths.merge (a b : PinPaths) : PinPaths :=
  if !a.live then b else if !b.live then a else
  { must := a.must.filter fun x _ => b.must.contains x
    pending := b.pending.fold (·.insert ·) a.pending
    witness := a.witness.or b.witness }

def PinPaths.rename (s : PinPaths) (f : FlowValue → FlowValue) : PinPaths :=
  let must := s.must.fold (fun m v n => m.insert (f v) n) ({} : HashMap FlowValue Lean.Name)
  s.pending.fold (init := { s with must, pending := {} }) fun a v =>
    let w := f v
    match must[w]? with
    | some n => { a with witness := some n }
    | none => { a with pending := a.pending.insert w }

def PinPaths.require (s : PinPaths) (x : Var) (f : Lean.Name) : PinPaths :=
  let v := (x, [])
  { s with must := s.must.insert v f, pending := s.pending.erase v
           witness := if s.pending.contains v then some f else s.witness }

def PinPaths.query (s : PinPaths) (x : Var) : PinPaths :=
  match s.must[((x, []) : FlowValue)]? with
  | some f => { s with witness := some f }
  | none => { s with pending := s.pending.insert (x, []) }

def PinPaths.call (s : PinPaths) (sig : FlatSignature) (key : Ty.Lean) (target : Ty)
    (keys : HashMap Var Ty.Lean) (z : Var) (args : List Operand) : PinPaths :=
  let (f, ps, result) := sig
  if ps.length != args.length then s else
  let req (s : PinPaths) (x : Var) (t : Ty) :=
    if t.sameStorage target && keys[x]? == some key then s.require x f else s
  (args.zip ps).foldl (fun s (a, t) => if a.cast.isSome then s else req s a.var t) (req s z result)

mutual
def pinKey : Ty.Lean → Bool
  | .app h _ args => h != ``lcAny && h != ``lcErased && pinKeys args
  | .arrow a b => pinKey a && pinKey b
  | .mdata _ t | .sized _ t | .bounded _ t => pinKey t
  | .nat _ | .var _ => true
  | .other _ => false
def pinKeys : List Ty.Lean → Bool
  | [] => true
  | t :: ts => pinKey t && pinKeys ts
end

def pinnedValue? (sig : Var → Option FlatSignature) (key : Ty.Lean) (target : Ty) (keys : HashMap Var Ty.Lean)
    (source : Var) (site : Option Var) (body : Code) (atRet : Bool := false) : Option Lean.Name := do
  guard (pinKey key && keys[source]? == some key)
  let s := Code.walk (ρ := HashMap JoinId (List Var × PinPaths)) (γ := PinPaths) (fun jps _ fc => match fc with
    | .let z _ _ e k =>
      let s := k jps
      let s := match e with
        | .call _ ys | .prim _ ys | .op (.clo (.call _)) ys => match sig z with
          | some sg => s.call sg key target keys z ys
          | none => s
        | _ => catchall% s
      let s := if site == some z && z == source then s.query source else s
      let s := if s.must.isEmpty && s.pending.isEmpty then s else s.rename fun v =>
        if v.1 != z then v else
        let next := forwarded? keys z e v.2
        match next with
        | some (y, []) => if keys[y]? == some key then (y, []) else v
        | some y => y
        | none => v
      if site == some z && z != source then s.query source else s
    | .inc _ _ k | .dec _ k => k jps
    | .jp j ps _ b k => k (jps.insert j (ps.map (·.1), b jps))
    | .jmp j xs =>
      match jps[j]? with
      | none => {}
      | some (ps, s) =>
        let subst := ps.zip xs
        s.rename fun v =>
          match subst.lookup v.1 with
          | some a => if a.cast.isNone && keys[a.var]?.any pinKey && keys[a.var]? == keys[v.1]? then (a.var, v.2) else v
          | none => v
    | .cases _ alts d =>
      alts.foldl (fun s a => s.merge (a.2 jps)) ((d.map (· jps)).getD { live := false })
    | .ret x => if atRet && x.var == source then ({} : PinPaths).query source else {}
    | .unreachable => { live := false }) {} body
  let s := if site.isNone && !atRet then s.query source else s
  guard s.pending.isEmpty
  s.witness

def allPaths (hit : Code → Bool) (jps : HashMap JoinId Bool := {}) (c : Code) : Bool := Code.walk (fun (jps : HashMap JoinId Bool) n fc => match fc with
  | .let _ _ _ _ k => hit n || k jps
  | .inc _ _ k | .dec _ k => k jps
  | .jp j _ _ b k => k (jps.insert j (b jps))
  | .cases _ alts d => alts.all (·.2 jps) && (match d with | some a => a jps | none => true)
  | .jmp j _ => jps.getD j false
  | .ret _ => false
  | .unreachable => true) jps c

def throughAll (hit : Code → Bool) (a : Var) (above : Bool := false) (jps : HashMap JoinId Bool := {}) (c : Code) : Option Bool :=
  Code.walkP (fun (r : Bool × HashMap JoinId Bool) n fc => match fc with
    | .let z _ _ _ (_, k) => if z == a then some (r.1 || allPaths hit r.2 n) else k (r.1 || hit n, r.2)
    | .inc _ _ (_, k) | .dec _ (_, k) => k r
    | .jp j _ _ (b0, b) (_, k) => (b r).orElse fun _ => k (r.1, r.2.insert j (allPaths hit r.2 b0))
    | .cases _ alts d => (alts.findSome? (·.2.2 r)).orElse fun _ =>
      match d with | some (_, c) => c r | none => none
    | .jmp .. | .ret .. | .unreachable => none) (above, jps) c

def convSites (orig : Var → Bool) (ns : List Code) (x : Var) : List Var :=
  (ns.foldl (init := (({} : HashSet Var).insert x, ([] : List Var))) fun (r, out) n => match n with
    | .let z _ _ e _ => if (Expr.vars e).any r.contains then (if orig z then (r, z :: out) else (r.insert z, out)) else (r, out)
    | _ => (r, out)
  ).2

def pinnedOnPaths (hit : Code → Bool) (orig : Var → Bool) (src : Code) (ns : List Code) (x : Var) : Bool :=
  (convSites orig ns x).all fun a => (throughAll hit a false {} src).getD true

def newSig (d : Decl) : List Ty × Ty :=
  (d.params.map fun (_, t) => t.want.getD t.lay, d.ret.want.getD d.ret.lay)

def closureStructs.papTargets (c : Code) : List Lean.Name := c.collect fun
  | .let _ _ _ (.pap g ..) _ => [g]
  | _ => []

end Hpl.Unbox
