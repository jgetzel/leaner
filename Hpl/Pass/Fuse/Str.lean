module

public import Hpl.Front.PrimSym
import Hpl.Pass.Inline
import Hpl.Front.Par
import Hpl.Front.Fresh
import Hpl.Pass.Fuse.Emit
public import Hpl.Pass.Fuse.Pred
public import Hpl.Front.IRUtil
import Hpl.Pass.Fuse.Clean
import Hpl.Front.CodeKit
import Hpl.Pass.Fuse.Walk
import Hpl.Front.WalkP
open Gear

public section

namespace Hpl.Fuse

open Std (HashMap HashSet)
def toListOf : Expr → Option Operand
  | .prim f [_, y] => if f == `Array.toList then some y else none
  | _ => none

def strOf? (defs : HashMap Var Operand) : Expr → Option Operand
  | .prim f [l] => if f == `String.ofList || f == `String.mk then defs[l.var]? else none
  | _ => none

def primName : Expr → Lean.Name
  | .prim f _ => f
  | _ => .anonymous

def feeds (l : Var) (c : Code) : Bool := c.any fun
  | .let _ _ _ e _ => match e with
      | .prim f [l'] => (f == `String.ofList || f == `String.mk) && l' == l
      | _ => false
  | .jp .. | .cases .. | .jmp .. | .ret _ | .unreachable | .inc .. | .dec .. => false

def strCode (caller : Lean.Name) (uses : HashMap Var Nat) (defs : HashMap Var Operand) (c : Code) : Code × Array Event :=
  Code.walkP (ρ := HashMap Var Operand) (γ := Code × Array Event) (fun defs c fc => match fc with
  | .let x t ct e (k, fk) =>
    match toListOf e with
    | some y =>
      if uses.getD x 0 == 1 && feeds x k then
        let r := fk (defs.insert x y)
        if !Version.mentions x r.1 && !isRet r.1 then r else (c, #[])
      else
        let r := fk defs
        (.let x t ct e r.1, r.2)
    | none =>
      let r := fk defs
      match strOf? defs e with
      | some y => (.let x t ct (.op (.fuse .strOfArr) [y]) r.1,
          r.2.push (.atSite caller x `Array.toList (some (primName e)) (.fused (some FuseOp.strOfArr.sig.name))))
      | none => (.let x t ct e r.1, r.2)
  | .jp j ps jc (_, b) (_, k) =>
    let rb := b defs
    let rk := k defs
    (.jp j ps jc rb.1 rk.1, rb.2 ++ rk.2)
  | .cases x alts d =>
    let rs := alts.map fun p => (p.1, p.2.2 defs)
    let rd := match d with | some (_, c) => some (c defs) | none => none
    (.cases x (rs.map fun r => (r.1, r.2.1)) (rd.map (·.1)), rs.foldl (fun l r => l ++ r.2.2) (#[] : Array Event) ++ (match rd with | some r => r.2 | none => #[]))
  | .inc x n (_, k) =>
    let r := k defs
    (.inc x n r.1, r.2)
  | .dec x (_, k) =>
    let r := k defs
    (.dec x r.1, r.2)
  | .jmp .. | .ret _ | .unreachable => (c, #[])) defs c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] strCode

end

def strDecl (d : Decl) : Decl × Array Event :=
  let r := strCode d.name (countUses {} d.body) {} d.body
  ({ d with body := r.1 }, r.2)

def strArr (p : Program) : Program × Array Event :=
  ((p.mapDecls fun d => (strDecl d).1), p.decls.foldl (fun l d => l ++ (strDecl d).2) #[])

def strTidy (tp : HashSet Lean.Name) (d : Decl) : Decl :=
  if (strDecl d).2.isEmpty then d else tidy tp (strDecl d).1

def strPhase (tp : HashSet Lean.Name) (p : Program) : Program := p.mapDecls (strTidy tp)

private def extractOf? : Expr → Option (Lean.Name × Operand × Operand × Operand)
  | .prim f [xs, a, b] => if Prim.op? f == some (.arr .arr .extract) && Prim.isRedArg f then some (f, xs, a, b) else none
  | _ => none

private def sliceCons? (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (defs : HashMap Var Expr) (y : Var) (g : Lean.Name)
    (xs : List Var) : Except Why (Nat × Nat × Nat) := do
  let cd ← need? decls[g]? .blank
  let asP ← need? (xs.idxOf? y) .blank
  let c ← consumer? tp {} true cd asP
  need (c.stopP != c.asP) (.text "the consumer's bound is its array's size")
  let as ← need? (cd.formals[asP]?.map (·.x)) (.text "no such parameter")
  let i ← need? (cd.formals[c.iP]?.map (·.x)) (.text "no such parameter")
  let dc := Version.lets {} cd.body
  let incs := dc.fold (init := []) fun l x _ => if incOf dc x i then x :: l else l
  need (idxOnly cd.name as i c.iP incs cd.body) (.text "the consumer reads its counter otherwise than as the array's index")
  need (xs.count y == 1) (.text "the call passes the slice twice")
  need ((xs[c.iP]?).any (isLit0 defs)) (.text "the consumer does not start at 0")
  let st ← need? xs[c.stopP]? (.text "arguments")
  let sizeOfY (v : Var) (u : Bool) := match (defs[v]?).bind isSize with | some (_, a, u') => a == y && u == u' | none => false
  need (sizeOfY st true || match defs[st]? with | some (.prim `USize.ofNat [s]) => sizeOfY s false | _ => false)
    (.text "the consumer's bound is not the slice's size")
  return (asP, c.iP, c.stopP)

private def sliceOk (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (defs : HashMap Var Expr) (y : Var) (c : Code) : Except Why Unit :=
  Code.walk (ρ := Unit) (γ := Except Why Unit) (fun _ _ fc => match fc with
  | .let _ _ _ e k => do
    if (Expr.vars e).contains y then
      match e with
      | .call g xs => discard <| sliceCons? tp decls defs y g (xs.map (·.var))
      | _ => match isSize e with
        | some (_, a, _) => need (a == y) (.text "the slice is used otherwise than by a loop over all of it and its size")
        | none => throw <| .text "the slice is used otherwise than by a loop over all of it and its size"
    k ()
  | .jp _ _ _ b k => do b (); k ()
  | .jmp _ xs => need (!xs.any (·.var == y)) (.text "the slice is passed to a join point")
  | .cases x alts d => do
    need (x != y) (.text "the slice is a branch's scrutinee")
    for p in alts do p.2 ()
    match d with | some c => c () | none => pure ()
  | .ret x => need (x != y) (.text "the slice is returned")
  | .unreachable => pure ()
  | .inc x _ k | .dec x k => do need (x != y) (.text "reference counts"); k ()) () c

private def sliceRw (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (defs : HashMap Var Expr) (y : Var) (xs : Operand) (n lo hi : Var) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => match e with
    | .call g as => match sliceCons? tp decls defs y g (as.map (·.var)) with
      | .ok (asP, iP, stopP) => .let x t ct (.call g (((as.set asP xs).set iP (Operand.of lo)).set stopP (Operand.of hi))) k
      | .error _ => .let x t ct e k
    | _ => match isSize e with
      | some (_, a, u) => .let x t ct (if a == y then (if u then .prim `USize.ofNat [Operand.of n] else .var (Operand.of n)) else e) k
      | none => .let x t ct e k }) () c

private def mapWindow? (d : Decl) (a : Var) (args : List Operand)
    (defs : HashMap Var Expr) (base stop : Operand) : Option Expr := do
  let .let test _ _ (.prim `Nat.decLt [i, hi]) (.cases tag alts dflt) := d.body | none
  guard (test == tag.var && args.length == d.formals.length)
  guard ((alts.length == 2 && dflt.isNone) || (alts.length == 1 && dflt.isSome))
  let .ret src ← alts.lookup 0 | none
  let step ← alts.lookup 1 <|> dflt
  let ps := d.formals.map (·.x)
  let ip ← ps.idxOf? i.var
  let hp ← ps.idxOf? hi.var
  let ap ← ps.idxOf? src.var
  guard ((← args[ap]?).var == a && isLit0 defs (← args[ip]?).var)
  let bound ← defs[(← args[hp]?).var]?
  guard ((isSize bound).any fun (_, y, u) => !u && y == a)
  let ds := Version.lets {} step
  let next := ds.fold (init := []) fun acc x _ => if incOf ds x i then x :: acc else acc
  let written := step.collect fun
    | .let x _ _ (.prim f (y :: z :: _)) _ =>
      if y == src && z == i && (Prim.op? f matches some (.arr .floats .set) | some (.arr .floats .set!)) then [x] else []
    | _ => []
  guard (!next.isEmpty && !written.isEmpty)
  let shifted := [src.var, i.var, hi.var] ++ next ++ written
  guard (!step.any fun c => match c with
    | .let x _ _ e k =>
      if next.contains x then false else
      match e with
      | .prim f (y :: z :: rest) =>
        if y == src && z == i && ((Prim.op? f matches some (.arr .floats .get) | some (.arr .floats .get!)) || written.contains x) then
          rest.any (shifted.contains ·.var) || (written.contains x && Version.mentions src k)
        else (Expr.vars e).any shifted.contains
      | .call g xs =>
        if g != d.name then xs.any (shifted.contains ·.var) else
          !(match k with | .ret r => r.var == x | _ => false) || xs.length != ps.length ||
            xs.zipIdx.any fun (v, j) =>
              if j == ap then !written.contains v.var
              else if j == ip then !next.contains v.var
              else if j == hp then v != hi
              else shifted.contains v.var
      | _ => catchall% (Expr.vars e).any shifted.contains
    | .ret v => !(match ds[v.var]? with | some (.call g _) => g == d.name | _ => false)
    | .cases v .. => shifted.contains v.var
    | .jmp _ xs => xs.any (shifted.contains ·.var)
    | .jp .. | .unreachable => false
    | .inc .. | .dec .. => true)
  return .call d.name ((args.set ip base).set hp stop)

private structure Window where
  owner : Operand
  base : Operand
  width : Operand

private structure RowRegion where
  out : Var
  ty : Place.TL
  direct : Code
  copied : Code
  rest : Code
  live : List (Var × Place.TL) := []

structure WindowCopies where
  modes : Bool
  used : HashSet Lean.Name
  names : HashMap (Lean.Name × Nat) Lean.Name := {}
  made : Array Decl := #[]

private structure RowSt extends Inline.St where
  copies : Option WindowCopies := none
  todo : List (Decl × Nat × Lean.Name) := []

private abbrev RowM := StateT RowSt Option

private instance : Supply .var RowSt := { get := fun s => s.next, set := fun s n => { s with next := n } }
private instance : Supply .join RowSt := { get := fun s => s.nextJ, set := fun s n => { s with nextJ := n } }

private def windowCall (d : Decl) (r : Var) (ys : List Operand) (win : Window) : RowM Expr := do
  let some plan := (← get).copies | failure
  let some i := ys.findIdx? (·.var == r) | failure
  guard (ys.length == d.formals.length && !d.keepsCode plan.modes && d.baked.isNone)
  let some p := d.formals[i]? | failure
  let row (t : Place.TL) := t.lay == .obj && t.key.spine? == some (``FloatArray, [])
  guard (row p.tl && row d.ret && !p.borrowed && !p.lent)
  let key := (d.name, i)
  let name ← match plan.names[key]? with
    | some name => pure name
    | none =>
      let (name, used) := Fresh.take plan.used ((Made.view i).name d.name)
      modify fun s => { s with
        copies := some { plan with names := plan.names.insert key name, used }
        todo := (d, i, name) :: s.todo }
      pure name
  return .call name (ys ++ [win.base, win.width])

private def shiftAccess (win : Window) (op : AOp) (i : Operand) (k : Operand → Code) : RowM Code := do
  let idx ← fresh
  if op == .uget || op == .uset then
    let base ← fresh
    return .let base .usize false (.prim `USize.ofNat [win.base]) <|
      .let idx .usize false (.prim `USize.add [.of base, i]) (k (.of idx))
  return .let idx .nat false (.prim `Nat.add [win.base, i]) (k (.of idx))

private def rowEdit (win : Window) (r : Var) (e : Expr) :
    Option (Expr × Bool × Option (AOp × Operand)) := do
  match e with
  | .var a => guard a.cast.isNone; return (e, true, none)
  | .prim f (a :: ys) =>
    guard (a.var == r)
    let some (.arr .floats op) := Prim.op? f | none
    match op with
    | .size => return (.var win.width, false, none)
    | .usize => return (.prim `USize.ofNat [win.width], false, none)
    | .get | .get! | .uget | .set | .set! | .uset =>
      return (e, op.writes, some (op, ← ys.head?))
    | _ => catchall% none
  | _ => catchall% none

private def bindEdit (win : Window) (x : Var) (t : Place.TL) (ct : Bool) (e : Expr)
    (idx : Option (AOp × Operand)) (k : Code) : RowM Code :=
  match idx, e with
  | some (op, i), .prim f ys => do
    if op == .get! || op == .set! then
      let j ← freshJ
      let ok ← fresh
      let pos ← fresh
      let hit ← fresh
      let some a := ys.head? | failure
      let arm (y : Var) (idx : Operand) := Code.let y t ct (.prim f (ys.set 1 idx)) (.jmp j [.of y])
      let miss ← if op == .set! then pure (Code.jmp j [a]) else do
        let size ← fresh
        let y ← fresh
        pure (.let size .nat false (.prim `FloatArray.size [a]) (arm y (.of size)))
      return .jp j [(x, t)] {} k <|
        .let ok .cmp false (.prim `Nat.decLt [i, win.width]) <|
          .cases (.of ok) [(0, miss),
            (1, .let pos .nat false (.prim `Nat.add [win.base, i]) (arm hit (.of pos)))] none
    shiftAccess win op i fun ix => .let x t ct (.prim f (ys.set 1 ix)) k
  | none, _ => pure (.let x t ct e k)
  | _, _ => failure

private def workerBody (decls : HashMap Lean.Name Decl) (win : Window) (c : Code) : RowM Code :=
  Code.walkP (ρ := Var × List JoinId) (γ := RowM Code) (fun (r, jps) _ fc => match fc with
    | .let x t ct e (k0, k) => do
      let vs := Expr.vars e
      if !vs.contains r then return .let x t ct e (← k (r, jps))
      guard (vs.count r == 1)
      let (e', moves, idx) ← match e with
        | .call g ys => do
          let some d := decls[g]? | failure
          pure (← windowCall d r ys win, true, none)
        | _ => catchall% do
          let some edit := rowEdit win r e | failure
          pure edit
      guard (!moves || !Version.mentions r k0)
      bindEdit win x t ct e' idx (← k (if moves then (x, []) else (r, jps)))
    | .cases v alts d => do
      guard (v.var != r)
      let branch := fun (p : Code × (Var × List JoinId → RowM Code)) => p.2 (r, jps)
      return .cases v (← alts.mapM fun (tag, b) => return (tag, ← branch b)) (← d.mapM branch)
    | .jp j ps jc (_, b) (_, k) => do
      let ctx := (r, j :: jps)
      return .jp j ps jc (← b ctx) (← k ctx)
    | .jmp j xs => do
      guard (jps.contains j && !xs.any (·.var == r))
      return .jmp j xs
    | .ret y => do guard (y.var == r && y.cast.isNone); return .ret y
    | .unreachable => pure .unreachable
    | .inc .. | .dec .. => failure) (win.owner.var, []) c

private def finishWorkers (decls : HashMap Lean.Name Decl) : RowM Unit := do
  let parent ← get
  if parent.todo.isEmpty then return
  let limit := decls.fold (fun n _ d => n + d.formals.length) 0
  for _ in [0:limit] do
    let (d, i, name) :: todo := (← get).todo | break
    set { (← get) with next := d.firstVar, nextJ := d.firstJoin, todo }
    let base ← fresh
    let width ← fresh
    let row := d.formals[i]!.x
    let body ← workerBody decls ⟨.of row, .of base, .of width⟩ d.body
    let copy := { d with
      name, made := (d.name, .view i) :: d.made, internal := true, entry := false, body, facts := none
      formals := d.formals ++ [{ x := base, tl := .nat }, { x := width, tl := .nat }] }
    modify fun s => { s with copies := s.copies.map fun p => { p with made := p.made.push copy } }
  guard (← get).todo.isEmpty
  modify fun s => { s with toSt := parent.toSt }

private def rowRegion (decls : HashMap Lean.Name Decl) (defs : HashMap Var Expr)
    (win : Window) (stop : Operand) (row : Var) (c : Code) : RowM RowRegion :=
  Code.walkP (ρ := Var) (γ := RowM RowRegion) (fun r _ fc => match fc with
    | .let x t ct e (k0, k) => do
      if let .prim `LeanerPar.setRow [a, off, w, y] := e then
        guard (a == win.owner && off == win.base && w == win.width && y.var == r)
        guard (!Version.mentions r k0 && !Version.mentions a k0)
        let tmp ← fresh
        return { out := x, ty := t, direct := .ret y, copied := .let tmp t ct e (.ret (.of tmp)), rest := k0 }
      let vs := Expr.vars e
      guard (!vs.contains win.owner.var)
      let bind (e' : Expr) (moves : Bool) (index : Option (AOp × Operand) := none) : RowM RowRegion := do
        guard (!moves || !Version.mentions r k0)
        let rest ← k (if moves then x else r)
        let live := Version.mentions x rest.rest
        guard (!live || !moves)
        let direct ← bindEdit win x t ct e' index rest.direct
        return { rest with
          direct, copied := .let x t ct e rest.copied,
          live := if live then (x, t) :: rest.live else rest.live }
      if !vs.contains r then return ← bind e false
      guard (vs.count r == 1)
      match e with
      | .call g ys => do
        let some gd := decls[g]? | failure
        let call ← match mapWindow? gd r ys defs win.base stop with
          | some call => pure call
          | none => windowCall gd r ys win
        bind call true
      | _ => catchall% do
        let some (e', moves, idx) := rowEdit win r e | failure
        bind e' moves idx
    | _ => catchall% failure) row c

private def windowCode (d : Decl) (decls : HashMap Lean.Name Decl) (defs : HashMap Var Expr)
    (x : Var) (t : Place.TL) (ct : Bool) (e : Expr) (a off w : Operand) (k : Code) : RowM Code := do
  let sz ← fresh
  let stop ← fresh
  let r ← rowRegion decls defs ⟨a, off, w⟩ (.of stop) x k
  finishWorkers decls
  let done ← freshJ
  let slow ← freshJ
  let good ← fresh
  let padded ← fresh
  let emit (ren : HashMap Var Operand) (body : Code) : RowM Code := do
    let yields := r.live.map fun (y, _) => Operand.of y
    let ended := Code.rewrite (Code.Hooks.toRewrite { ret := fun _ y => .jmp done (y :: yields) }) () body
    let (copy, st) := (Inline.copy d.shapes ren {} Code.ret ended).run (← get).toSt
    modify fun s => { s with toSt := st }
    return copy
  let direct ← emit (HashMap.ofList [(x, a)]) r.direct
  let copied ← emit {} (.let x t ct e r.copied)
  return .jp done ((r.out, r.ty) :: r.live) {} r.rest <|
    .jp slow [] {} copied <|
      .let good .bool false (.op (.excl .test) [a]) <|
      .cases (.of good) [(0, .jmp slow []), (1,
        .let sz .nat false (.prim `FloatArray.size [a]) <|
        .let stop .nat false (.prim `Nat.add [off, w]) <|
        .let padded .cmp false (.prim `Nat.decLt [.of sz, .of stop]) <|
          .cases (.of padded) [(0, direct), (1, .jmp slow [])] none)] none

private structure SlSt where
  copies : Option WindowCopies := none
  next : Var
  nextJ : JoinId
  shapes : Array (Var × ShapeFact) := #[]
  log : Array Event := #[]
  drop : HashSet Var := {}
  hit : Bool := false
  ext : HashMap Var (Operand × Operand × Operand × Bool) := {}

private abbrev SlM := StateM SlSt

private instance : Supply .var SlSt := { get := SlSt.next, set := fun s n => { s with next := n } }

private def clampLets (xs a b : Operand) (sz? : Option Var := none) (clamped : Bool := false) : SlM (List (Var × Place.TL × Expr) × Operand × Operand) := do
  if clamped then return ([], a, b)
  let (pre, sz) ← match sz? with
    | some sz => pure ([], sz)
    | none => do
      let e ← fresh
      let sz ← fresh
      pure ([(e, Place.TL.erased, Expr.lit .erased), (sz, (Place.TL.nat : Place.TL), Expr.prim `Array.size [Operand.of e, xs])], sz)
  let d1 ← fresh
  let hi ← fresh
  let d2 ← fresh
  let lo ← fresh
  return (pre ++ [(d1, Place.TL.nat, .prim `Nat.sub [b, Operand.of sz]), (hi, Place.TL.nat, .prim `Nat.sub [b, Operand.of d1]), (d2, Place.TL.nat, .prim `Nat.sub [a, Operand.of hi]),
    (lo, Place.TL.nat, .prim `Nat.sub [a, Operand.of d2])], Operand.of lo, Operand.of hi)

private def sliceCode (owner : Decl) (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (defs : HashMap Var Expr)
    (uses : HashMap Var Nat) (c : Code) : SlM Code :=
  Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ z t ct e _ k => do
    let caller := owner.name
    if let .prim `LeanerPar.getRow [a, off, w] := e then
      let k ← k
      let st ← get
      let some (body, run) := (windowCode owner decls defs z t ct e a off w k).run { next := st.next, nextJ := st.nextJ, copies := st.copies }
        | return .let z t ct e k
      set { st with
        hit := true, next := run.next, nextJ := run.nextJ, copies := run.copies, shapes := st.shapes ++ run.shapes,
        log := st.log.push (.atSite caller z `LeanerPar.getRow (some `LeanerPar.setRow) (.inPlace a.var)) }
      return body
    let some (ex, y, c, d) := extractOf? e | return .let z t ct e (← k)
    let (pre, xs, a, b, cl) ← match (← get).ext[y.var]? with
      | some (xs, a, b, cl) =>
        if uses.getD y.var 0 == 1 then do
          let (p1, lo, hi) ← clampLets xs a b (clamped := cl)
          let m ← fresh
          let (p2, lo', hi') ← clampLets y c d (some m)
          let s ← fresh
          let u ← fresh
          modify fun (st : SlSt) => { st with hit := true, drop := st.drop.insert y.var, log := st.log.push (.atSite caller z ex (some ex) (.joined xs.var)) }
          pure (p1 ++ [(m, Place.TL.nat, .prim `Nat.sub [hi, lo])] ++ p2 ++ [(s, Place.TL.nat, .prim `Nat.add [lo, lo']), (u, Place.TL.nat, .prim `Nat.add [lo, hi'])],
            xs, Operand.of s, Operand.of u, true)
        else pure ([], y, c, d, false)
      | none => pure ([], y, c, d, false)
    modify fun st => { st with ext := st.ext.insert z (xs, a, b, cl) }
    let k ← k
    let calls := (Version.lets {} k).fold (init := #[]) fun l _ e' => match e' with
      | .call g as => if as.any (·.var == z) then l.push g else l
      | _ => l
    match sliceOk tp decls defs z k with
    | .ok () =>
      let (p, lo, hi) ← clampLets xs a b (clamped := cl)
      let n ← fresh
      let lo' ← fresh
      let hi' ← fresh
      modify fun (st : SlSt) => { st with hit := true, log := st.log ++ calls.map fun g => .atSite caller z ex (some g) (.sliced xs.var) }
      return Code.wrapPlain (pre ++ p ++ [(n, Place.TL.nat, .prim `Nat.sub [hi, lo]), (lo', .usize, .prim `USize.ofNat [lo]),
        (hi', .usize, .prim `USize.ofNat [hi])]) (sliceRw tp decls defs z xs n lo' hi' k)
    | .error why =>
      unless why.isBlank || calls.isEmpty do
        modify fun (st : SlSt) => { st with log := st.log.push (.atSite caller z ex none (.kept why)) }
      return Code.wrapPlain pre (.let z t ct (.prim ex [xs, a, b]) k) }) () c

def sliceWith (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (d : Decl) (copies : Option WindowCopies) :
    (Decl × Bool × Array Event) × Option WindowCopies :=
  let (defs, uses) := d.body.defUses .defaultFirst
  let r := (sliceCode d tp decls defs uses d.body).run { next := Decl.firstVar d, nextJ := d.firstJoin, copies }
  (({ d with shapes := d.shapes ++ r.2.shapes.toList, body := Code.dropLets (fun x _ => r.2.drop.contains x) r.1 }, r.2.hit, r.2.log), r.2.copies)

def sliceDecl (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (d : Decl) : Decl × Bool × Array Event :=
  (sliceWith tp decls d none).1

end Hpl.Fuse
