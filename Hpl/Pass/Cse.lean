module

public import Hpl.Pass.PassM
public import Hpl.Spec.PassCache
public import Hpl.Front.IRUtil
public import Hpl.Spec.Place
import Hpl.Pass.Facts
public import Hpl.Pass.Extract
import Hpl.Pass.PlaceSub
import Hpl.Pass.Place

public section

namespace Hpl.Cse
open Lean Std

private structure Key where
  tag : String
  args : List Nat
  lay : Ty
  type : Ty.Lean
  want : Option Ty
  deriving BEq, Hashable

private inductive Kind where
  | lit | tag | val | call
  deriving BEq

structure Purity where
  call : Name → Bool
  prim : Name → Bool
  const : Name → Bool
  word : Nat := 32

private def boxKind (pu : Purity) (t : Ty) : Kind :=
  if t.isWord && Target.tags pu.word (8 * t.bytesOn (pu.word / 8)) then .tag else .val

private def keyOf (pu : Purity) (key : Ty.Lean) (vn : Operand → Option Nat) : Expr → Option (Kind × String × List Nat)
  | .lit l => some (.lit, "l" ++ reprStr l, [])
  | .call g [] => if pu.const g then some (.lit, s!"k{g}", [])
    else if pu.call g then some (.call, s!"c{g}", []) else none
  | .prim g [] => if pu.const g then some (.lit, s!"k{g}", [])
    else if pu.prim g then some (.call, s!"c{g}", []) else none
  | .call g ys => if pu.call g then (ys.mapM vn).map ((.call, s!"c{g}", ·)) else none
  | .prim g ys => if pu.prim g then (ys.mapM vn).map ((.call, s!"p{g}", ·)) else none
  | .proj s y => (vn y).map fun n => (.val, "j" ++ reprStr s, [n])
  | .arith o y z => [y, z].mapM vn |>.map ((.val, "a" ++ reprStr o, ·))
  | .natCmp o y z sm => [y, z].mapM vn |>.map ((.val, s!"n{reprStr o}{sm}", ·))
  | .field i y => (vn y).map fun n => (.val, s!"f{i}", [n])
  | .vfield c i y => (vn y).map fun n => (.val, s!"v{c}.{i}", [n])
  | .conv cv y => match cv.kind key with
    | .box => (vn y).map fun n => (boxKind pu cv.held, "b" ++ reprStr cv.held, [n])
    | .unbox => (vn y).map fun n => (boxKind pu cv.held, "u" ++ reprStr cv.held, [n])
    | .natSmall => (vn y).map fun n => (.tag, "s" ++ reprStr cv.held, [n])
    | .natBox => (vn y).map fun n => (.tag, "B", [n])
    | .rebox | .retag | .reshape => none
  | .wide o ys => (ys.mapM vn).map ((.val, "w" ++ reprStr o, ·))
  | .var .. | .ctor .. | .pap .. | .ap .. | .mk .. | .vmk .. | .op .. | .reset .. | .reuse .. => none

private structure St where
  next : Var
  tab : HashMap Key Nat := {}
  nextVn : Nat := 0
  calls : HashMap Var Place.TL := {}
  literals : HashSet Nat := {}
  hit : Bool := false
  sites : HashMap JoinId (Array (List (Nat × Var))) := {}
  cands : HashSet Var := {}
  used : HashSet Var := {}
  log : Array String := #[]
  merged : HashMap Var (List Boundary.Site) := {}

private abbrev M := StateM St

private structure Ctx where
  vn : PersistentHashMap Var Nat := {}
  tys : PersistentHashMap Var Place.LTy := {}
  sub : PersistentHashMap Var Var := {}
  avail : PersistentHashMap Nat Var := {}
  tags : PersistentHashMap Nat Var := {}
  loop : Bool := false
  recJps : Std.HashSet JoinId := {}
  trail : List (Nat × Var) := []
  tlen : Nat := 0
  frames : List (JoinId × Nat) := []

private def Ctx.save (c : Ctx) (kind : Kind) (n : Nat) (x : Var) : Ctx :=
  if kind == .tag then { c with tags := c.tags.insert n x }
  else { c with avail := c.avail.insert n x }

private def Ctx.consumed (c : Ctx) (args : List Nat) : Ctx :=
  if c.loop || c.tags.isEmpty then c else
  args.foldl (fun c n => match c.tags.find? n with
    | none => c
    | some y => { c with tags := c.tags.erase n, avail := c.avail.insert n y }) c

private def freshVn (c : Ctx) (x : Var) : M Ctx :=
  modifyGet fun s => ({ c with vn := c.vn.insert x s.nextVn }, { s with nextVn := s.nextVn + 1 })

private def Ctx.ren (c : Ctx) (v : Var) : Var := (c.sub.find? v).getD v

private instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }

private def common (s : St) (sites : Array (List (Nat × Var))) : List (Nat × Array Var) :=
  let ok (v : Var) : Bool := !s.cands.contains v || s.used.contains v
  let maps : Array (HashMap Nat Var) := sites.map fun d => d.foldl (fun m (n, v) => if ok v then m.insert n v else m) {}
  match sites[0]? with
  | none => []
  | some d0 => d0.reverse.filterMap fun (n, _) =>
    let vs := maps.map (·[n]?)
    if vs.all Option.isSome then some (n, vs.map (·.getD 0)) else none

private def addArgs (j : JoinId) (extra : Array (List Var)) (c : Code) : StateM Nat Code := Code.rewriteM (ρ := Unit) (Code.Hooks.toRewrite {
  jmp := fun _ i xs => do
    if i != j then return .jmp i xs
    let n ← modifyGet fun n => (n, n + 1)
    return .jmp i (xs ++ (extra[n]?.getD []).map Operand.of)
  jp := fun _ i ps jc b k => do
    let k' ← k
    return .jp i ps jc (← b) k' }) () c

private def go (G : Place.Types) (fn : Name) (pu : Purity) (skip : Var → Bool) (c : Ctx) (code : Code) : M Code :=
  Code.walk (fun c _ fc => match fc with
  | .let x t ct e k => do
    let e := e.mapOps fun y => y.map c.ren
    let vn (y : Operand) : Option Nat := c.vn.find? y.var
    match (keyOf pu t.key vn e).filter (fun (k, _) => k == .lit || !skip x) with
    | some (kind, tag, args) =>
      let key : Key := { tag, args, lay := t.lay, type := t.key, want := t.want }
      let n ← match (← get).tab[key]? with
        | some n => pure n
        | none => modifyGet fun s => (s.nextVn, { s with
            nextVn := s.nextVn + 1
            tab := s.tab.insert key s.nextVn
            literals := if e matches .lit .. then s.literals.insert s.nextVn else s.literals })
      let kind := if kind == .tag && args.all (← get).literals.contains then Kind.val else kind
      let c := c.consumed args
      let c := { c with vn := c.vn.insert x n, tys := c.tys.insert x t.ty }
      let old := if kind == .tag then c.tags.find? n <|> (if c.loop then none else c.avail.find? n) else c.avail.find? n
      match kind, old with
      | .lit, _ => return .let x t ct e (← k c)
      | _, some y =>
        let ty := (c.tys.find? y).getD .any
        if G.le ty t.ty then
          modify fun s => { s with hit := true, used := if s.cands.contains y then s.used.insert y else s.used,
                                   log := s.log.push s!"cse\t{fn}\tx_{x}\tx_{y}\t{tag}",
                                   merged := match e with
                                     | .conv cv _ => s.merged.insert y (s.merged.getD y [] ++ cv.sites.getD [])
                                     | _ => catchall% s.merged }
          k { c with sub := c.sub.insert x y }
        else
          return .let x t ct e (← k (if G.le t.ty ty then c.save kind n x else c))
      | .val, none | .tag, none => return .let x t ct e (← k (c.save kind n x))
      | .call, none =>
        modify fun s => { s with calls := s.calls.insert x t }
        return .let x t ct e (← k { c with avail := c.avail.insert n x, trail := (n, x) :: c.trail, tlen := c.tlen + 1 })
    | none =>
      let c ← match e with
        | .var y => match c.vn.find? y.var with
          | some n => pure { c with vn := c.vn.insert x n }
          | none => freshVn c x
        | _ => freshVn c x
      return .let x t ct e (← k c)
  | .jp j ps jc fb fk => do
    let selfJump := c.recJps.contains j
    let cb ← ps.foldlM (fun cb (p, _) => freshVn cb p) c
    let k' ← fk { c with frames := (j, c.tlen) :: c.frames }
    let sites := (← get).sites.getD j #[]
    modify fun s => { s with sites := s.sites.erase j }
    let st0 ← get
    let shared := if sites.isEmpty || selfJump then [] else common st0 sites
    let mut cb := cb
    let mut added : Array (Var × Place.TL × Array Var) := #[]
    for (n, vs) in shared do
      let some t := vs[0]?.bind (st0.calls[·]?) | continue
      let incoming := vs.map fun v => st0.calls[v]?.bind (·.transfer t)
      let count := t.facts.object.bind (·.objs)
      let key := t.facts.object.bind (·.dropKey)
      let t := t.withObject (Place.ObjectFacts.of
        (count.filter fun a => incoming.all fun o => o.bind (·.objs) == some a)
        (key.filter fun a => incoming.all fun o => o.bind (·.dropKey) == some a))
      let p ← fresh
      modify fun s => { s with cands := s.cands.insert p, calls := s.calls.insert p t }
      cb := { cb with vn := cb.vn.insert p n, tys := cb.tys.insert p t.ty, avail := cb.avail.insert n p, trail := (n, p) :: cb.trail, tlen := cb.tlen + 1 }
      added := added.push (p, t, vs)
    let b' ← fb { cb with tags := {}, loop := cb.loop || selfJump }
    let st ← get
    let kept := added.filter fun (p, _) => st.used.contains p
    if kept.isEmpty then return .jp j ps jc b' k'
    for (p, _, vs) in kept do
      modify fun s => { s with log := s.log.push s!"cse-param\t{fn}\tj_{j}\tx_{p}\t{vs.size}" }
    let extra : Array (List Var) := (List.range sites.size).toArray.map fun i => kept.toList.map fun (_, _, vs) => vs[i]!
    let k'' := (addArgs j extra k').run' 0
    return .jp j (ps ++ kept.toList.map fun (p, t, _) => (p, t)) jc b' k''
  | .jmp j xs => do
    let xs := xs.map (·.map c.ren)
    if let some (_, l0) := c.frames.find? (·.1 == j) then
      modify fun s => { s with sites := s.sites.insert j ((s.sites.getD j #[]).push (c.trail.take (c.tlen - l0))) }
    return .jmp j xs
  | .cases x alts d => do
    let x := x.map c.ren
    let c := { c with tags := {} }
    let alts' ← alts.mapM fun (t, a) => return (t, ← a c)
    return .cases x alts' (← match d with | some a => some <$> a c | none => pure none)
  | .ret x => return .ret (x.map c.ren)
  | .unreachable => return .unreachable
  | .inc x n k => do return .inc (c.ren x) n (← k c)
  | .dec x k => do return .dec (c.ren x) (← k c)) c code

def declWith (G : Place.Types) (pu : Purity) (skip : Var → Bool) (d : Decl) : Decl × Array String :=
  let last := d.foldBinders (fun m x _ => max m x) d.tabMax
  let act : M Code := do
    let c ← d.params.foldlM (fun c (p, _) => freshVn c p) {}
    go G d.name pu skip { c with loop := d.body.callsTo d.name, recJps := d.body.recursiveJps } d.body
  let (body, s) := act.run { next := last + 1 }
  if !s.hit then (d, #[]) else
  let body := if s.merged.isEmpty then body else body.map { bind := fun x t ct a k => match a, s.merged[x]? with
    | .conv cv y, some more => .let x t ct (.conv { cv with sites := cv.sites.map fun l => l ++ more.filter (!l.contains ·) } y) k
    | _, _ => .let x t ct a k }
  (Check.prune { d with body }, s.log)

structure In where
  ends : List (Name × List Nat)

def program (ix : PassCache.Facts.Index) (p : Program) (skip : HashSet (Name × Var)) (word : Nat) : Program × Array String :=
  let q := Extract.Quiet.of ix p
  let G := Place.Types.ofProgram p
  let pu : Purity := { call := q.pure, prim := q.pure, const := q.constRead, word }
  let (ds, log) := p.decls.foldl (fun (ds, log) d => let (d, l) := declWith G pu (fun x => skip.contains (d.name, x)) d; (ds.push d, log ++ l)) (#[], #[])
  (p.withDecls ds.toList, log)

end Hpl.Cse

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def cse : Pass Cse.In Unit phN phN :=
  let ks : List Knob := [.cse, .unique]
  { name := "cse"
    Params := Gates × Nat × PassCache.Facts.Index
    params c _ := (gates ks c, c.flags.word, c.facts.index)
    enabled c := !c.flags.off .cse
    finish := .snapS
    run := fun (g, word, ix) i p => return (.out (← logged (Cse.program ix p (Extract.demanded p i.ends (!g.off .unique) {}) word)), ()) }

end Hpl.Pipeline.Passes
