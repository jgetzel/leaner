module

public import Hpl.Pass.PassM
public import Hpl.Pass.PassTypes
public import Hpl.Pass.Acc
public import Hpl.Front.IRUtil
import Hpl.Pass.Fuse.Clean
import Hpl.Front.Par
import Hpl.Spec.Fuse
import Hpl.Pass.TrmcBase
import Hpl.Front.PrimSym
open Gear

public section

namespace Hpl.Trmc
open Std Fuse

def objAt (i : Nat) : Slot → Bool
  | .obj j => j == i
  | _ => false

structure Step where
  slot : Slot
  action : Acc.Action
  arg : Operand
  out : Var

structure Site where
  pre : Code → Code
  cell : Var
  tl : Place.TL
  tag : Nat
  ctor : Var → Expr
  hole : Nat
  shape : Shape
  steps : List Step

private def reduction (actions : List Acc.Action) (projs : List (Var × Slot)) (r x : Var) (t : Place.TL)
    (g : Lean.Name) (a b : Operand) : Option Step := do
  let (slot, source, arg) ← match projs.lookup a.var, projs.lookup b.var with
    | some s, none => some (s, a, b)
    | none, some s => some (s, b, a)
    | _, _ => none
  guard (arg.var != r && source.cast.isNone)
  let action ← actions.find? fun o => o.mul == g && o.comm && o.carrier.lay == t.lay
  return { slot, action, arg, out := x }

def tail (actions : List Acc.Action) (tp : HashSet Lean.Name) (r : Var) (uses : HashMap Var Nat) (c : Code) : Option Site :=
  Code.walkP (ρ := (Code → Code) × List (Var × Slot) × Nat × List Step) (fun (pre, projs, nc, steps) _ fc => match fc with
    | .cases x [(_, (_, k))] none => if x.var == r then k (pre, projs, nc + 1, steps) else none
    | .let x t cst e (k, fk) =>
      let total (_ : Unit) := if totalExpr tp e && !(Expr.vars e).contains r then
          fk (pre ∘ .let x t cst e, projs, nc, steps) else none
      match e with
      | .proj s y => if y.var == r && uses.getD x 0 == 1 then fk (pre, (x, s) :: projs, nc, steps) else total ()
      | .prim g [a, b] =>
        if let some step := reduction actions projs r x t g a b then
          if uses.getD x 0 != 1 then none else
          let ps := projs.map fun (v, s) => (if v == a.var || v == b.var then x else v, s)
          fk (pre, ps, nc, step :: steps)
        else total ()
      | .ctor ci sz us ss fs =>
        match fs.filter (fun (_, v) => v.var == r || projs.any (·.1 == v.var)) with
        | [(.obj i, y)] =>
          let cell (z : Var) := Expr.ctor ci sz us ss (fs.map fun (s, v) => (s, if v.var == y.var then .of z else v))
          let site (shape : Shape) : Site := ⟨pre, x, t, ci, cell, i, shape, steps.reverse⟩
          match k with
          | .ret c' =>
            if x == c'.var && y.var == r && (t.lay matches .obj) && uses.getD r 0 == 1 && projs.isEmpty && nc == 0 && i < sz && i < 2 ^ 64 &&
                (fs.filter (objAt i ·.1)).length == 1 then some (site none) else none
          | .let p { lay := .obj, .. } _ (.ctor pi psz pus pss pfs) (.ret p') =>
            match projs.lookup y.var with
            | some (.obj j) =>
              if p == p'.var && t.lay == .obj && uses.getD x 0 == 1 && uses.getD r 0 == projs.length + nc && pfs.length == projs.length &&
                  i < sz && i < 2 ^ 64 && (fs.filter (objAt i ·.1)).length == 1 && !steps.any (objAt j ·.slot) &&
                  (pfs.filter (·.2.var == x)).length == 1 && (pfs.map (·.1)).eraseDups.length == pfs.length &&
                  (List.range psz).all (fun k => pfs.any (objAt k ·.1)) &&
                  pfs.all (fun (s, v) => if v.var == x then objAt j s else v.var != y.var && projs.lookup v.var == some s) then
                some (site (some (pi, psz, pus, pss, .obj j)))
              else none
            | _ => none
          | .let .. | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. | .dec .. => none
        | [] => total ()
        | _ => none
      | .lit .. | .var .. | .call .. | .prim .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => total ()
    | _ => catchall% none) (id, [], 0, []) c

attribute [irreducible] tail

structure Carry where
  slot : Slot
  action : Acc.Action
  param : Var

structure Plan where
  sites : HashMap Var Site := {}
  ctors : HashMap Var (Place.TL × Expr) := {}
  shape : Shape := none
  carries : List Carry := []

def plan (actions : List Acc.Action) (tp : HashSet Lean.Name) (d : Decl) (b : Var) : Plan :=
  let uses := countUses {} d.body
  d.body.fold (fun q c => match c with
    | .let r _ _ (.call g _) k =>
      if g != d.name then q else
      match tail actions tp r uses k with
      | none => q
      | some site =>
        let carries := site.steps.foldl (fun cs s =>
          if cs.any (·.slot == s.slot) then cs else
          cs ++ [⟨s.slot, s.action, b + 1 + cs.length⟩]) q.carries
        { q with sites := q.sites.insert r site, shape := site.shape, carries }
    | .let x t _ e@(.ctor ..) _ => { q with ctors := q.ctors.insert x (t, e) }
    | _ => catchall% q) {}

def atCall (D : Ty.Datas) (f' : Lean.Name) (b : Var) (q : Plan) (r : Var) (t : Place.TL) (as : List Operand)
    (n : Nat) (k : Code) : Option (Code × Option (Var × Nat × Nat)) := do
  let args (cs : List Carry) (builder : Var) := as ++ [.of builder] ++ cs.map (Operand.of ·.param)
  if selfTail r t.lay k then return (.let r t false (.call f' (args q.carries b)) k, none)
  let site ← q.sites[r]?
  guard (site.shape == q.shape)
  let mut cs := q.carries
  let mut pre := site.pre
  for s in site.steps do
    let a ← cs.find? (·.slot == s.slot)
    guard (a.action.mul == s.action.mul)
    pre := pre ∘ .let s.out a.action.monoid false (.prim a.action.mul [.of a.param, s.arg])
    cs := cs.map fun c => if c.slot == s.slot then { c with param := s.out } else c
  let key := (D.keyAt site.tl.key (some site.tag) (.obj site.hole)).getD t.key
  let code := pre <| .let n (.stated key .obj) false (.op (.lb .hole) []) <| .let site.cell site.tl false (site.ctor n) <|
    .let (n + 1) (.usize) false (.lit (.int .usize site.hole)) <|
    .let (n + 2) (.lbFrame) false (.op (.lb .link) [.of b, .of site.cell, .of (n + 1)]) <|
    .let (n + 3) (t.produced .obj) false (.call f' (args cs (n + 2))) (.ret (.of (n + 3)))
  return (code, some (site.cell, site.tag, site.hole))

def retPair (D : Ty.Datas) (b : Var) (q : Plan) (e : Expr) (n : Nat) (rt : Place.TL) : Option Code := do
  let some (pi, psz, pus, pss, .obj j) := q.shape | none
  let .ctor pi' psz' us ss fs := e | none
  let [(_, tl)] := fs.filter (objAt j ·.1) | none
  guard (pi == pi' && psz == psz' && us == pus && ss == pss && j < psz)
  let mut fields := fs.map fun (s, x) => (s, if objAt j s then Operand.of n else x)
  let mut pre : Code → Code := id
  for (a, i) in q.carries.zipIdx do
    let [(_, v)] := fields.filter (·.1 == a.slot) | none
    let x := n + 2 + i
    pre := pre ∘ .let x a.action.carrier false (.prim a.action.act [.of a.param, v])
    fields := fields.map fun (s, y) => (s, if s == a.slot then Operand.of x else y)
  return pre <| .let n (.stated ((D.keyAt rt.key (some pi) (.obj j)).getD rt.key) .obj) false (.op (.lb .fin) [.of b, tl]) <|
    .let (n + 1) rt false (.ctor pi psz us ss fields) (.ret (.of (n + 1)))

def loop (D : Ty.Datas) (f f' : Lean.Name) (b : Var) (q : Plan) (rk : Ty.Lean) (c : Code) : StateM St Code :=
  Code.walkP (ρ := Unit) (fun _ c fc => match fc with
    | .let r t cst e (k, fk) => do
      let s ← get
      match (match e with | .call g as => if g == f then atCall D f' b q r t as s.next k else none | _ => none) with
      | some (c, none) => return c
      | some (c, some cell) =>
        set { s with next := s.next + 4, cells := cell :: s.cells, like := if q.shape.isSome then (s.next + 3, some r) :: s.like else s.like }
        return c
      | none => return .let r t cst e (← fk ())
    | .jp j ps jc (_, body) (_, k) => do
      let body ← body ()
      return .jp j ps jc body (← k ())
    | .cases x alts d => do
      let alts' ← alts.mapM fun p => return (p.1, ← p.2.2 ())
      let d' ← match d with | some (_, a) => some <$> a () | none => pure none
      return .cases x alts' d'
    | .ret v => do
      let s ← get
      match q.shape with
      | none =>
        set { s with next := s.next + 1, like := (s.next, none) :: s.like }
        return .let s.next (.stated rk .obj) false (.op (.lb .fin) [.of b, v]) (.ret (.of s.next))
      | some _ =>
        match (q.ctors[v.var]?).bind (fun (t, e) => retPair D b q e s.next t) with
        | some c =>
          set { s with next := s.next + 2 + q.carries.length, like := (s.next, none) :: (s.next + 1, some v.var) :: s.like }
          return c
        | none =>
          set { s with bad := true }
          return .ret v
    | .inc x n (_, k) => return .inc x n (← k ())
    | .dec x (_, k) => return .dec x (← k ())
    | .jmp .. | .unreachable => pure c) () c

attribute [irreducible] loop

private def start (actions : List Acc.Action) (f : Lean.Name) (as : List Operand) (x : Var) (t : Place.TL) (k : Code) : StateM Nat Code := do
  let b ← fresh
  let init ← actions.mapM fun a => return (← fresh, a)
  return .let b .lbFrame false (.op (.lb .new) []) <|
    init.foldr (fun (v, a) c => .let v a.monoid false (.lit a.one) c) <|
    .let x t false (.call f (as ++ [.of b] ++ init.map (Operand.of ·.1))) k

def direct (fs : HashMap Lean.Name (List Acc.Action)) (c : Code) : StateM Nat Code :=
  Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ x t cst e _ k => do
    let k ← k
    if let .call g as := e then
      if let some actions := fs[g]? then return ← start actions (loopName g) as x t k
    return .let x t cst e k }) () c

def directAll (fs : HashMap Lean.Name (List Acc.Action)) (ds : List Decl) : List Decl :=
  ds.map fun d => if fs.isEmpty || fs.contains d.name then d else { d with body := ((direct fs d.body).run (Decl.firstVar d)).1 }

def entryBody (actions : List Acc.Action) (d : Decl) (f' : Lean.Name) (b : Var) : Code :=
  let r := b + 1 + actions.length
  (start actions f' (d.formals.map (Operand.of ·.x)) r (d.ret.produced .obj) (.ret (.of r))).run' b

def declLoop (actions : List Acc.Action) (modes : Bool) (p : Program) (tp : HashSet Lean.Name) (names : HashSet Lean.Name) (d : Decl) : Except (Option String) (Made × List Acc.Action) :=
  if !d.body.callsTo d.name then .error none else
  let f' := loopName d.name
  let b := Decl.firstVar d
  let q := plan actions tp d b
  if q.sites.isEmpty then .error none else
  let (body, st) := (loop p.datas d.name f' b q d.ret.key d.body).run { next := b + 2 + q.carries.length }
  let cells := st.cells
  if cells.isEmpty then .error none else
  if names.contains f' then .error (some "a function has the name of its loop") else
  let ws := d.wants
  let hint (x : Var) := ws[x]?
  let hints := (cells.map (hint ·.1)).eraseDups
  let flat := match hints with
    | [none] => q.shape.isSome || d.ret.want.isNone
    | [some (.adt n)] => (q.shape.isSome || d.ret.want == some (.adt n)) && cells.all fun (_, ci, i) =>
      p.adts.any fun a => a.name == n && a.ctors.any fun c => c.cidx == ci && c.placed.any fun fl =>
        fl.lean == .obj i && (fl.ours matches .obj _) && (fl.ty matches .adt _)
    | _ => false
  let why : Option String :=
    if body.callsTo d.name then some "another call of itself is left"
    else if st.bad then some "a path returns a pair that is not built in the function"
    else if !flat then some "the cell has hpl's layout and its hole is not an object field of one adt (or the result has another layout)"
    else if d.ret.lay != .obj || d.keepsCode modes then some "the function has a mode annotation or does not return an object"
    else none
  match why with
  | some w => .error (some w)
  | none =>
    let ws := d.annotations
    let like := st.like.filterMap fun (x, y) => ((y.orElse fun _ => cells.head?.map (·.1)).bind (ws[·]?)).map (x, ·)
    let actions := q.carries.map (·.action)
    let formals := d.formals ++ [{ x := b, tl := .lbFrame }] ++ q.carries.map fun a => { x := a.param, tl := a.action.monoid }
    .ok ({ entry := tidy tp { d with body := entryBody actions d f' b }
           loop := Decl.addAnnotations { d with name := f', made := (d.name, .trmc) :: d.made, formals, body } like
           sites := cells.length, pair := q.shape.isSome }, actions)

structure Report where
  entries : Array Lean.Name := #[]
  init : HashMap Lean.Name (List Acc.Action) := {}
  log : Array String := #[]

def transform (modes : Bool) (p : Program) (tp names : HashSet Lean.Name) (actions : List Acc.Action := Acc.late 64) : Program × Report :=
  let visit (d : Decl) : StateM Report (List Decl) := do
    match declLoop actions modes p tp names d with
    | .ok (m, init) =>
      let msg := s!"trmc\t{d.name}\t{m.loop.name}\tsites={m.sites}{if m.pair then "\tpair" else ""}"
      modify fun r => { entries := r.entries.push d.name, init := r.init.insert d.name init, log := r.log.push msg }
      return [m.entry, m.loop]
    | .error (some w) =>
      modify fun r => { r with log := r.log.push s!"trmc\t{d.name}\tkept\t{w}" }
      return [d]
    | .error none => return [d]
  (p.flatMapDeclsM visit).run {}

def loopsOf (modes : Bool) (p : Program) (tp names : HashSet Lean.Name) : List Decl := (transform modes p tp names).1.decls

def entries (modes : Bool) (p : Program) (tp names : HashSet Lean.Name) : List Lean.Name := (transform modes p tp names).2.entries.toList

def program (modes : Bool) (p : Program) (total : Lean.Name → Bool := fun _ => false) (actions : List Acc.Action := Acc.late 64) : Program × Array String :=
  let (q, r) := transform modes p (totalPrims p.exts total) (Fresh.names p) actions
  (q.withDecls (directAll r.init q.decls), r.log)

end Hpl.Trmc

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def trmc : Pass Unit Unit {} {} where
  name := "trmc"
  Params := PassCache.Facts.Index × Nat × Gates
  params c _ := (c.facts.index, c.flags.word, gates [.unique, .acc, .accLate] c)
  enabled c := !c.flags.off .trmc
  finish := .snapS
  run := fun (ix, word, g) _ p => do
    let actions := if g.off .acc || g.off .accLate then [] else Acc.late word
    return (.out (← logged (Fresh.around p (fun un q => Trmc.program (!g.off .unique) q (fun n => ix.total (un n)) actions) (fun _ l => l))), ())

end Hpl.Pipeline.Passes
