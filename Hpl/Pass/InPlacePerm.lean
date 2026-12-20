module

import Hpl.Front.CodeKit
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
import Hpl.Pass.Imply
public import Hpl.Pass.RevPrefix
import Hpl.Front.WalkP
import Gear.Dedup
import Hpl.Front.Codec
import Hpl.Front.IRKey
open Gear (dedup)

public section

namespace Hpl.InPlacePerm

open Std (HashMap HashSet)


private inductive Atom where
  | v (x : Var)
  | size (x : Var)
  deriving BEq, Hashable, Repr, Inhabited

private def Atom.key : Atom → Nat × Nat
  | .v x => (0, x)
  | .size x => (1, x)

private def Atom.lt (a b : Atom) : Bool := a.key.1 < b.key.1 || (a.key.1 == b.key.1 && a.key.2 < b.key.2)

private structure Lin where
  c : Int := 0
  ts : List (Atom × Int) := []
  deriving BEq, Repr, Inhabited

private def mergeTs (xs ys : List (Atom × Int)) : List (Atom × Int) :=
  match xs, ys with
  | [], ys => ys
  | xs, [] => xs
  | (a, k) :: xs', (b, l) :: ys' =>
    if a == b then (if k + l == 0 then mergeTs xs' ys' else (a, k + l) :: mergeTs xs' ys')
    else if a.lt b then (a, k) :: mergeTs xs' ((b, l) :: ys')
    else (b, l) :: mergeTs ((a, k) :: xs') ys'
termination_by xs.length + ys.length

namespace Lin
private def const (n : Int) : Lin := { c := n }
private def atom (a : Atom) : Lin := { ts := [(a, 1)] }
private def add (a b : Lin) : Lin := { c := a.c + b.c, ts := mergeTs a.ts b.ts }
private def scale (k : Int) (a : Lin) : Lin := if k == 0 then const 0 else { c := k * a.c, ts := a.ts.map fun (x, l) => (x, k * l) }
private def sub (a b : Lin) : Lin := add a (scale (-1) b)
private def nonneg (a : Lin) : Bool := a.c ≥ 0 && a.ts.all (·.2 > 0)
private def key (a : Lin) : String := toString a.c ++ String.join (a.ts.map fun (x, k) => s!"|{x.key.1}.{x.key.2}*{k}")
end Lin

private structure LinI where
  ci : Int := 0
  l : Lin := {}
  deriving Inhabited

private def LinI.add (a b : LinI) : LinI := ⟨a.ci + b.ci, a.l.add b.l⟩
private def LinI.sub (a b : LinI) : LinI := ⟨a.ci - b.ci, a.l.sub b.l⟩
private def LinI.at (a : LinI) (pt : Lin) : Lin := (pt.scale a.ci).add a.l

private inductive LT where
  | ctr
  | param (k : Nat)
  | lit (n : Nat)
  | add (a b : LT)
  | sub (a b : LT)
  | size (k : Nat)
  | proj (i k : Nat)
  deriving Repr, Inhabited, BEq

private inductive Run where
  | up (stop step : LT)
  | down (zero step : LT)
  deriving Repr, Inhabited

private structure Loop where
  ctr : Nat
  acc : Nat
  arr : Nat
  run : Run
  idx : LT
  deriving Repr, Inhabited

private structure W where
  env : HashMap Var LT := {}
  cmps : HashMap Var (NumOp × Var × Var) := {}
  reads : List (Var × Var × Var) := []
  pushes : List (Var × Var × Var) := []
  exit : Option (Var × Nat × Var) := none

private def walk (f : Lean.Name) (pos : HashMap Var Nat) (w : W) (c : Code) : Option (W × List Var) := Code.walkP (fun w _ fc => match fc with
  | .let x _ _ e (k0, k) =>
    let t (y : Var) : Option LT := match pos[y]? with
      | some i => some (.param i)
      | none => w.env[y]?
    match e with
    | .lit (.nat n) => k { w with env := w.env.insert x (.lit n) }
    | .lit _ => k w
    | .proj (.obj i) y => match pos[y.var]? with
      | some j => k { w with env := w.env.insert x (.proj i j) }
      | none => none
    | .prim g [a, b] =>
      let o := Prim.numOp? .nat g
      if o == some .add then match t a, t b with
        | some ta, some tb => k { w with env := w.env.insert x (.add ta tb) }
        | _, _ => none
      else if o == some .sub then match t a, t b with
        | some ta, some tb => k { w with env := w.env.insert x (.sub ta tb) }
        | _, _ => none
      else if Prim.sizeFn? g == some .arr then match pos[b.var]? with
        | some j => k { w with env := w.env.insert x (.size j) }
        | none => none
      else if let some o := o.filter [.decLt, .decLe, .decEq].contains then k { w with cmps := w.cmps.insert x (o, a, b) }
      else none
    | .prim g [_, q, j] => if Prim.op? g == some (.arr .arr .get) then k { w with reads := (x, q, j) :: w.reads }
      else if Prim.op? g == some (.arr .arr .push) then k { w with pushes := (x, q, j) :: w.pushes } else none
    | .prim g [_, _, q, j] => if Prim.op? g == some (.arr .arr .get!) then k { w with reads := (x, q, j) :: w.reads } else none
    | .call g args => match k0 with
      | .ret r => if g == f && r.var == x then some (w, args.map (·.var)) else none
      | _ => none
    | .var .. | .ctor .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .prim .. | .proj .. => none
  | .cases y [(_, (_, a))] none => if pos.contains y then a w else none
  | .cases c [(_, (.ret r, _)), (t1, (_, b))] none => if w.cmps.contains c && w.exit.isNone then b { w with exit := some (c, t1, r) } else none
  | .cases c [(t0, (_, b)), (_, (.ret r, _))] none => if w.cmps.contains c && w.exit.isNone then b { w with exit := some (c, t0, r) } else none
  | .cases c [(t0, (.ret r, _))] (some (_, b)) => if w.cmps.contains c && w.exit.isNone then b { w with exit := some (c, 1 - t0, r) } else none
  | .cases c [(t0, (_, b))] (some (.ret r, _)) => if w.cmps.contains c && w.exit.isNone then b { w with exit := some (c, t0, r) } else none
  | _ => catchall% none) w c

private def LT.withCtr (k : Nat) : LT → LT
  | .param j => if j == k then .ctr else .param j
  | .add a b => .add (a.withCtr k) (b.withCtr k)
  | .sub a b => .sub (a.withCtr k) (b.withCtr k)
  | t => t

private def LT.hasCtr : LT → Bool
  | .ctr => true
  | .add a b | .sub a b => a.hasCtr || b.hasCtr
  | _ => false

private def loop? (d : Decl) : Option Loop := do
  let ps := d.formals.map (·.x)
  let pos : HashMap Var Nat := ps.zipIdx.foldl (fun m (x, i) => m.insert x i) {}
  let (w, args) ← walk d.name pos {} d.body
  guard (args.length == ps.length && w.reads.length == 1 && w.pushes.length == 1)
  let (c, cont, r) ← w.exit
  let (pv, accV, v) ← w.pushes.head?
  let (rv, q, j) ← w.reads.head?
  guard (v == rv)
  let acc ← pos[accV]?
  let arr ← pos[q]?
  guard (r == accV && args[acc]? == some pv && args[arr]? == some q)
  let vary := (List.range ps.length).filter fun k => args[k]? != ps[k]?
  let ctr ← (vary.filter (· != acc)).head?
  guard (vary.length == 2 && ctr != arr)
  let ctrV ← ps[ctr]?
  let t (y : Var) : Option LT := (match pos[y]? with | some i => some (LT.param i) | none => w.env[y]?).map (LT.withCtr ctr ·)
  let next ← t (← args[ctr]?)
  let (g, a, b) ← w.cmps[c]?
  let ta ← t a
  let tb ← t b
  let idx ← t j
  let run ← match next with
    | .add .ctr s | .add s .ctr =>
      if g == .decLt && ta == .ctr && cont == 1 then some (Run.up tb s)
      else if g == .decLe && tb == .ctr && cont == 0 then some (Run.up ta s)
      else if g == .decLe && ta == .ctr && cont == 1 then some (Run.up (.add tb (.lit 1)) s)
      else if g == .decLt && tb == .ctr && cont == 0 then some (Run.up (.add ta (.lit 1)) s)
      else none
    | .sub .ctr s =>
      if g == .decEq && cont == 0 && (ta == .ctr || tb == .ctr) then some (Run.down (if ta == .ctr then tb else ta) s) else none
    | _ => none
  let inv := match run with | .up s st | .down s st => !s.hasCtr && !st.hasCtr
  guard (inv && idx.hasCtr && ctrV != accV)
  return { ctr, acc, arr, run, idx }

private def lin (defs : HashMap Var Expr) : Nat → Var → Lin × List Lin
  | 0, x => (.atom (.v x), [])
  | f + 1, x => match defs[x]? with
    | some (.lit (.nat n)) => (.const n, [])
    | some (.prim g [a, b]) =>
      if Prim.numOp? .nat g == some .add then let (la, ca) := lin defs f a; let (lb, cb) := lin defs f b; (la.add lb, ca ++ cb)
      else if Prim.numOp? .nat g == some .sub then let (la, ca) := lin defs f a; let (lb, cb) := lin defs f b; (la.sub lb, la.sub lb :: ca ++ cb)
      else if Prim.sizeFn? g == some .arr then (.atom (.size b), [])
      else (.atom (.v x), [])
    | none | some (.lit ..) | some (.var ..) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.proj ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk ..) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => (.atom (.v x), [])

private def resolve (defs : HashMap Var Expr) (args : List Var) : LT → Option (LinI × List LinI)
  | .ctr => some (⟨1, {}⟩, [])
  | .lit n => some (⟨0, .const n⟩, [])
  | .param k => do let (l, cs) := lin defs (defs.size + 1) (← args[k]?); return (⟨0, l⟩, cs.map (⟨0, ·⟩))
  | .size k => do return (⟨0, .atom (.size (← args[k]?))⟩, [])
  | .proj i k => do
    let x ← args[k]?
    let .ctor _ _ _ _ fs ← defs[x]? | none
    let y ← fs.lookup (.obj i)
    let (l, cs) := lin defs (defs.size + 1) y
    return (⟨0, l⟩, cs.map (⟨0, ·⟩))
  | .add a b => do let (fa, ca) ← resolve defs args a; let (fb, cb) ← resolve defs args b; return (fa.add fb, ca ++ cb)
  | .sub a b => do let (fa, ca) ← resolve defs args a; let (fb, cb) ← resolve defs args b; return (fa.sub fb, fa.sub fb :: ca ++ cb)

private inductive Seg where
  | slice (lo hi : Lin) (rev : Bool)
  | get (j : Lin)
  deriving Inhabited

private def loopSeg (defs : HashMap Var Expr) (args : List Var) (L : Loop) (p : Var) : Except String (Seg × List Lin) := do
  let some (i0, c0) := resolve defs args (.param L.ctr) | throw "counter start"
  let some (ix, ci) := resolve defs args L.idx | throw "index"
  unless ix.ci == 1 || ix.ci == -1 do throw s!"index coefficient {ix.ci}"
  let one := Lin.const 1
  let (n, first, lo, hi, dir, cs) ← match L.run with
    | .up stop step => do
      let some (st, cst) := resolve defs args stop | throw "stop"
      let some (sp, csp) := resolve defs args step | throw "step"
      unless sp.ci == 0 && sp.l == one && st.ci == 0 do throw "step is not 1"
      let n := st.l.sub i0.l
      pure (n, i0.l, i0.l, (i0.l.add n).sub one, ix.ci, n :: (cst ++ csp).map (·.l))
    | .down zero step => do
      let some (z, cz) := resolve defs args zero | throw "zero"
      let some (sp, csp) := resolve defs args step | throw "step"
      unless sp.ci == 0 && sp.l == one && z.ci == 0 && z.l == .const 0 do throw "not down to 0 by 1"
      pure (i0.l, i0.l, one, i0.l, -ix.ci, (cz ++ csp).map (·.l))
  let atPt (f : LinI) : Lin := f.at (if f.ci ≥ 0 then lo else hi)
  let bound : LinI := ⟨-ix.ci, ((Lin.atom (.size p)).sub one).sub ix.l⟩
  let conds := cs ++ (c0 ++ ci ++ [bound]).map atPt
  let f := ix.at first
  let seg := if dir == 1 then Seg.slice f (f.add n) false else Seg.slice ((f.add one).sub n) (f.add one) true
  return (seg, conds)

private structure S where
  next : Var := 0
  nextJ : JoinId := 0
  log : Array String := #[]

private abbrev M := StateM S

private instance : Supply .var S := { get := S.next, set := fun s n => { s with next := n } }
private instance : Supply .join S := { get := S.nextJ, set := fun s n => { s with nextJ := n } }

private structure E where
  lets : Array (Var × Place.TL × Expr) := #[]
  memo : HashMap String Var := {}

private abbrev EM := StateT E (ExceptT String M)

private def bind (key : String) (t : Place.TL) (e : Expr) : EM Var := do
  if let some x := (← get).memo[key]? then return x
  let x ← liftM (m := M) fresh
  modify fun s => { s with lets := s.lets.push (x, t, e), memo := s.memo.insert key x }
  return x

private def erased : EM Var := bind "erased" .erased (.lit .erased)
private def natLit (n : Nat) : EM Var := bind s!"nat {n}" Place.TL.nat (.lit (.nat n))

private def atomVar : Atom → EM Var
  | .v x => pure x
  | .size x => do let e ← erased; bind s!"size {x}" Place.TL.nat (.prim `Array.size [Operand.of e, Operand.of x])

private def sumVar (ts : List (Atom × Nat)) (c : Nat) : EM Var := do
  let key := s!"sum {c}" ++ String.join (ts.map fun (a, k) => s!"|{a.key.1}.{a.key.2}*{k}")
  if let some x := (← get).memo[key]? then return x
  let xs ← ts.flatMapM fun (a, k) => do
    if k > 4 then throw s!"coefficient {k}"
    let v ← atomVar a
    pure (List.replicate k v)
  let xs ← if c == 0 then pure xs else do pure (xs ++ [← natLit c])
  match xs with
  | [] => natLit 0
  | x :: rest => do
    let mut acc := x
    let mut i := 0
    for y in rest do
      i := i + 1
      acc ← bind s!"{key}#{i}" Place.TL.nat (.prim `Nat.add [Operand.of acc, Operand.of y])
    return acc

private def pos (l : Lin) : List (Atom × Nat) × Nat := (l.ts.filterMap fun (a, k) => if k > 0 then some (a, k.toNat) else none, l.c.toNat)
private def neg (l : Lin) : List (Atom × Nat) × Nat := (l.ts.filterMap fun (a, k) => if k < 0 then some (a, (-k).toNat) else none, (-l.c).toNat)

private def linVar (l : Lin) : EM Var := do
  let (pt, pc) := pos l
  let (nt, nc) := neg l
  let p ← sumVar pt pc
  if nt.isEmpty && nc == 0 then return p
  let n ← sumVar nt nc
  bind s!"lin {l.key}" Place.TL.nat (.prim `Nat.sub [Operand.of p, Operand.of n])

private def failVar (l : Lin) : EM Var := do
  let (pt, pc) := pos l
  let (nt, nc) := neg l
  let p ← sumVar pt pc
  let n ← sumVar nt nc
  bind s!"fail {l.key}" (.cmp) (.prim `Nat.decLt [Operand.of p, Operand.of n])

private inductive Node where
  | loop (x : Var) (L : Loop) (args : List Var)
  | get (x v q j : Var)

private def pureE : Expr → Bool
  | .lit _ | .var _ | .ctor .. | .proj .. => true
  | .prim g _ => (Prim.numOp? .nat g).any [.add, .sub, .decLt, .decLe, .decEq].contains || Prim.sizeFn? g == some .arr || Prim.emptyOf? g == some .arr
  | .call .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false

private structure Cx where
  ops : Prim.Operations
  types : Thunk (HashMap Var Place.TL)
  fn : Lean.Name
  loops : HashMap Lean.Name Loop
  prims : List ExtFn
  utys : List (Var × Ty)
  guard : Bool
  params : List Var

private def chain (cx : Cx) (blk : HashMap Var Expr) : Nat → Var → Except String (Var × List Node)
  | 0, _ => throw "chain too long"
  | f + 1, x => match blk[x]? with
    | some (.call g args) => match cx.loops[g]? with
      | some L => do
        let some a := args[L.acc]? | throw "arity"
        let (r, ns) ← chain cx blk f a
        return (r, ns ++ [.loop x L (args.map (·.var))])
      | none => throw "a call of a function that is no push loop"
    | some (.prim g [_, a, v]) =>
      if Prim.op? g != some (.arr .arr .push) then throw "not a push" else
      match blk[v.var]? with
      | some (.prim h [_, _, q, j]) => if Prim.op? h == some (.arr .arr .get!) then do
          let (r, ns) ← chain cx blk f a
          return (r, ns ++ [.get x v.var q.var j.var])
        else throw "a pushed element not read from the array"
      | some (.prim h [_, q, j]) => if Prim.op? h == some (.arr .arr .get) then do
          let (r, ns) ← chain cx blk f a
          return (r, ns ++ [.get x v.var q.var j.var])
        else throw "a pushed element not read from the array"
      | _ => throw "a pushed element not read from the array"
    | some (.prim g _) => if Prim.emptyOf? g == some .arr then pure (x, []) else throw "the chain does not start at an empty array"
    | some (.op (.clo (.call _)) ys) => throw (if ys.length == 3 then "not a push" else "the chain does not start at an empty array")
    | none | some (.lit ..) | some (.var ..) | some (.ctor ..) | some (.proj ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk ..) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => catchall% throw (if cx.params.contains x then "param" else "the chain does not start at an empty array in this block")

private def site (cx : Cx) (outer : List Code) (defs : HashMap Var Expr) (ls : List (Var × Place.TL × Expr)) (tail : Code) (r : Var) :
    ExceptT String M (List (Var × Place.TL × Expr) × Code) := do
  let some m := ls.findIdx? (·.1 == r) | throw "internal: no let"
  let pre := ls.take m
  let some (_, rt, re) := ls[m]? | throw "internal: no let"
  let k := Code.wrapPlain (ls.drop (m + 1)) tail
  let blk : HashMap Var Expr := (ls.take (m + 1)).foldl (fun s (x, _, e) => s.insert x e) {}
  let (root, nodes) ← chain cx blk (m + 2) r
  let loops := nodes.filter (· matches .loop ..)
  if loops.isEmpty then throw "no loop"
  let arrs := nodes.map fun | .loop _ L args => args[L.arr]?.getD 0 | .get _ _ q _ => q
  let some p := arrs.head? | throw "no leaf"
  unless arrs.all (· == p) do throw "leaves of two arrays"
  let chainVs : List Var := root :: (nodes.flatMap fun | .loop x .. => [x] | .get x v .. => [x, v])
  let interior := chainVs.filter (· != r)
  let uses (x : Var) : Nat := (pre ++ [(r, rt, re)]).foldl (fun n (_, _, e) => n + ((Expr.vars e).filter (· == x)).length) 0
  for x in interior do
    if uses x != 1 || Version.mentions x k || outer.any (Version.mentions x) then throw s!"x_{x} is used outside the chain"
  if chainVs.contains p || Version.mentions p k || outer.any (Version.mentions p) then throw s!"x_{p} is live after the chain"
  let mut moved : HashSet Var := chainVs.foldl (·.insert ·) {}
  for (x, _, e) in pre.reverse do
    if moved.contains x || !pureE e || Version.mentions x k || outer.any (Version.mentions x) then continue
    let users := (pre ++ [(r, rt, re)]).filter fun (_, _, e') => (Expr.vars e').contains x
    if !users.isEmpty && users.all (moved.contains ·.1) then moved := moved.insert x
  let firstEff := pre.findIdx? fun (x, _, e) => moved.contains x && !pureE e
  if let some i := firstEff then
    if (pre.drop i).any fun (x, _, e) => !moved.contains x && !pureE e then throw "an effect between the loops"
  let mut segs : List Seg := []
  let mut conds : List Lin := []
  for nd in nodes do
    match nd with
    | .loop _ L args => match loopSeg defs args L p with
      | .ok (s, cs) => segs := segs ++ [s]; conds := conds ++ cs
      | .error e => throw e
    | .get _ _ _ j =>
      let (l, cs) := lin defs (defs.size + 1) j
      segs := segs ++ [.get l]; conds := conds ++ cs ++ [((Lin.atom (.size p)).sub (.const 1)).sub l]
  let guard := (conds.filter (!·.nonneg)).foldl (fun (acc : List Lin) c => if acc.any (·.key == c.key) then acc else acc ++ [c]) []
  if guard.any fun c => c.ts.isEmpty && c.c < 0 then throw "never in bounds"
  let atoms := (segs.flatMap fun | .slice lo hi _ => lo.ts ++ hi.ts | .get j => j.ts) ++ guard.flatMap (·.ts)
  for (a, _) in atoms do
    let x := match a with | .v x | .size x => x
    if moved.contains x then throw s!"x_{x} is computed by the moved code"
  if segs.length > RevPrefix.maxLeaves then throw "too many leaves"
  let run : EM (List Var × List RevPrefix.Leaf) := do
    let fails ← if cx.guard then guard.mapM failVar else pure []
    let ls ← segs.mapM fun
      | .slice lo hi rev => do return RevPrefix.Leaf.slice p (← linVar lo) (← linVar hi) rev
      | .get j => do let jv ← linVar j; return RevPrefix.Leaf.get p jv jv
    return (fails, ls)
  let ((fails, leaves), e) ← (run.run {} : ExceptT String M _)
  let args := dedup (p :: leaves.flatMap fun | .slice _ lo hi _ => [lo, hi] | .get _ i _ => [i] | .elem y => [y])
  if args.length > 9 then throw "more than 9 arguments"
  let types := Thunk.mk fun _ => e.lets.foldl (fun m (x, t, _) => m.insert x t) cx.types.get
  let scope := e.lets.foldl (init := ({} : RevPrefix.Scope)) fun s (x, t, e) => s.bind cx.ops types x t false e
  let o := RevPrefix.catOp true args leaves (RevPrefix.fast? scope leaves)
  let jK ← freshJ
  let jF ← freshJ
  let rf ← fresh
  let rc ← fresh
  let fallback := Code.wrapPlain (pre.filter (moved.contains ·.1)) (Code.let rf rt false re (.jmp jK [Operand.of rf]))
  let mut guarded : Code := .let rc rt false (.op (.cat o) (args.map Operand.of)) (.jmp jK [Operand.of rc])
  for c in fails.reverse do guarded := .cases (Operand.of c) [(0, guarded), (1, .jmp jF [])] none
  let fastC := Code.wrapPlainArr e.lets guarded
  let kept := pre.filter (!moved.contains ·.1)
  modify fun s => { s with
    log := s.log.push s!"inplace-perm\t{cx.fn}\tx_{r}\tloops={loops.length}\tleaves={leaves.length}\tguards={fails.length}{RevPrefix.fastLog o}" }
  return (kept, .jp jK [(r, rt)] {} k (.jp jF [] {} fallback fastC))

private def ends (cx : Cx) (ls : List (Var × Place.TL × Expr)) : List Var :=
  let accOf : Expr → Option Var
    | .call g args => (cx.loops[g]?).bind fun L => args[L.acc]?.map (·.var)
    | .prim g [_, a, _] => if Prim.op? g == some (.arr .arr .push) then some a.var else none
    | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .prim .. => none
  let accs := ls.filterMap fun (_, _, e) => accOf e
  ls.filterMap fun (x, _, e) => match e with
    | .call g _ => if cx.loops.contains g && !accs.contains x then some x else none
    | .prim g _ => if Prim.op? g == some (.arr .arr .push) && !accs.contains x then some x else none
    | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none

private def block (cx : Cx) (outer : List Code) (defs : HashMap Var Expr) : Nat → List (Var × Place.TL × Expr) → Code → M Code
  | 0, ls, tail => pure (Code.wrapPlain ls tail)
  | fuel + 1, ls, tail => do
    let rec go : List Var → M Code
      | [] => pure (Code.wrapPlain ls tail)
      | r :: rs => do
        match ← (site cx outer defs ls tail r).run with
        | .ok (kept, tail') => block cx outer defs fuel kept tail'
        | .error why =>
          if why != "param" && !cx.loops.contains cx.fn && (ls.find? (·.1 == r)).any fun (_, _, e) => e matches .call .. then
            modify fun s => { s with log := s.log.push s!"inplace-perm-refused\t{cx.fn}\tx_{r}\t{why}" }
          go rs
    go (ends cx ls).reverse

private def code (cx : Cx) (outer : List Code) (defs : HashMap Var Expr) (blk : Array (Var × Place.TL × Expr)) (c : Code) : M Code :=
  Code.walk (ρ := List Code × HashMap Var Expr × Array (Var × Place.TL × Expr)) (fun (outer, defs, blk) c fc => match fc with
    | .let x t _ e k => k (outer, defs.insert x e, blk.push (x, t, e))
    | .jp j ps jc b k => do
      let b ← b (outer, defs, #[])
      let k ← k (b :: outer, defs, #[])
      block cx outer defs blk.size blk.toList (.jp j ps jc b k)
    | .cases x alts d => do
      let alts ← alts.mapM fun (t, a) => return (t, ← a (outer, defs, #[]))
      let d ← d.mapM (· (outer, defs, #[]))
      block cx outer defs blk.size blk.toList (.cases x alts d)
    | .jmp .. | .ret .. | .unreachable | .inc .. | .dec .. => block cx outer defs blk.size blk.toList c) (outer, defs, blk) c

def program (p : Program) (prims : List ExtFn) (guard : Bool) : Program × Array String := Id.run do
  let loops : HashMap Lean.Name Loop := p.decls.foldl (fun m d => match loop? d with | some L => m.insert d.name L | none => m) {}
  if loops.isEmpty then return (p, #[])
  let ops := Prim.Operations.ofProgram p
  let mut s : S := {}
  let mut decls := #[]
  for d in p.decls do
    if !Imply.fresh ((Decl.binders d).map (·.1)) {} then decls := decls.push d; continue
    let cx : Cx := { fn := d.name, ops, types := Thunk.mk fun _ => d.tlMap, loops, prims, utys := d.wants.toList, guard, params := d.formals.map (·.x) }
    let (body, s') := (code cx [] {} #[] d.body).run { s with next := Decl.firstVar d, nextJ := d.firstJoin }
    s := s'
    decls := decls.push { d with body }
  let need := Prim.namesOf [.num .nat .add, .num .nat .sub, .num .nat .decLt, .arr .arr .size]
  if !s.log.any (·.startsWith "inplace-perm\t") then return (p, s.log)
  let missing := prims.filter fun e => need.contains e.name
  return ((p.withDecls decls.toList).addExtDefaults missing, s.log)

end Hpl.InPlacePerm

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure InPlacePermP where
  on : Bool
  fexts : List ExtFn
  guard : Bool

def inplacePerm : Pass Unit Unit {} {} where
  name := "inplace-perm"
  Params := InPlacePermP
  params c t := { on := c.flags.on .inplacePerm, fexts := c.pre.fexts, guard := t.mutantPerm != some .noguard }
  finish := .snapS
  run prm _ p := if !prm.on then pure (.skip, ()) else do
    let (q, log) := InPlacePerm.program p prm.fexts (guard := prm.guard)
    tell log
    return (.out (← logged (RevPrefix.perms q)), ())

end Hpl.Pipeline.Passes
