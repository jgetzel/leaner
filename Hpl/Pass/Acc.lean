module

import Hpl.Front.CodeKit
import Gear.Fix
import Gear.Graph
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
import Hpl.Front.IRKey
import Hpl.Front.Analysis
import Hpl.Front.Par
import Hpl.Front.WalkP
public import Hpl.Front.Codec
open Gear

public section

namespace Hpl.Acc
open Std

inductive Side where
  | left
  | right
  deriving BEq, Inhabited

structure Action where
  carrier : Place.TL
  monoid : Place.TL
  one : Lit
  mul : Lean.Name
  act : Lean.Name
  side : Side := .left
  comm : Bool
  gens : List Lean.Name := []
  inPlace : Bool := false
  ty : Lean.Name

private def litEq : Lit → Lit → Bool
  | .nat a, .nat b => a == b
  | .str a, .str b => a == b
  | .int t a, .int u b => t == u && a == b
  | _, _ => catchall% false

private def Action.pair (o : Action) (a y : Operand) : List Operand :=
  match o.side with
  | .left => [a, y]
  | .right => [y, a]

private def Action.order {α} (o : Action) (xs : List α) : List α :=
  match o.side with
  | .left => xs
  | .right => xs.reverse

private def Action.ext (o : Action) (g : Lean.Name) : Bool := o.side == .left && o.gens.contains g

private def Action.fits (o : Action) (d : Decl) : Bool := o.carrier.lay != .obj || d.retHead == o.ty

def lay? : Num → Option Ty
  | .nat => some .obj | .u8 => some .u8 | .u16 => some .u16 | .u32 => some .u32 | .u64 => some .u64 | .usize => some .usize
  | .i8 | .i16 | .i32 | .i64 | .isize | .f32 => none

def monoids (word : Nat) : List (Num × NumOp × Nat) :=
  ([Num.nat, .u8, .u16, .u32, .u64, .usize].flatMap fun n => [(n, .add, 0), (n, .mul, 1), (n, .lor, 0), (n, .xor, 0)]) ++
  [Num.u8, .u16, .u32, .u64, .usize].filterMap fun n => (lay? n).map fun t => (n, .land, t.maxOn word)

def unit (n : Num) (t : Ty) (one : Nat) : Lit := if n == .nat then .nat one else .int t one

def num (n : Num) (o : NumOp) (one : Nat) : Option Action := do
  let f ← Prim.nameOf? (.num n o)
  let t ← lay? n
  let tl : Place.TL := if n == .nat then Place.TL.nat else .stated (.const n.name) t
  pure { carrier := tl, monoid := tl, one := unit n t one, mul := f, act := f, comm := true, ty := n.name }

private def string : Option Action := do
  let m ← Prim.nameOf? (.str .append)
  let p ← Prim.nameOf? (.str .push)
  let a : Action := { carrier := .string, monoid := .string, one := .str "", mul := m, act := m, comm := false, gens := [p], inPlace := true, ty := `String }
  pure a

def late (word : Nat) : List Action := (monoids word).filterMap fun (n, o, one) => num n o one

def early : List Action := string.toList

private inductive Def where
  | call (g : Lean.Name) (arg : Option Var)
  | add (a b : Var)
  | ext (a : Var)
  | arg
  | param (j : JoinId) (i : Nat)
  deriving Inhabited

private inductive Cand where
  | arg (n : Nat)
  | copy (g : Lean.Name)
  deriving Inhabited

private structure Info where
  defs : HashMap Var Def := {}
  scope : HashMap Var Code := {}
  jps : HashMap JoinId (List (Var × Place.TL)) := {}
  cands : HashMap Lean.Name Cand := {}
  ones : HashSet Var := {}
  params : HashSet Var := {}
  spans : HashMap Var (Nat × Nat) := {}
  earlyAt : HashMap Var (List (Var × Var)) := {}
  earlyFor : HashSet Var := {}

private abbrev PM := StateM (Nat × HashMap Var (Nat × Nat))

private def tick : PM Nat := modifyGet fun (n, m) => (n, (n + 1, m))

private def spanOf (c : Code) : PM Unit :=
  Code.walkM (ρ := Unit) (fun _ _ fc => match fc with
    | .let x _ _ _ k => do
      let a ← tick
      k ()
      modify fun (n, m) => (n, m.insert x (a, n))
    | .jp _ ps _ b k => do
      let a ← tick
      b ()
      modify fun (n, m) => (n, ps.foldl (fun m (p, _) => m.insert p (a, n)) m)
      k ()
    | .cases _ alts d => do
      alts.forM fun p => p.2 ()
      match d with | some c => c () | none => pure ()
    | .inc _ _ k | .dec _ k => k ()
    | .jmp .. | .ret _ | .unreachable => pure ()) () c

private def Info.start (cands : HashMap Lean.Name Cand) (d : Decl) : Info :=
  { cands, params := d.params.foldl (fun s p => s.insert p.1) {}, spans := ((spanOf d.body).run (0, {})).2.2 }

private def Info.inScope (i : Info) (y v : Var) : Bool :=
  i.params.contains y || match i.spans[y]?, i.spans[v]? with
    | some (a, b), some (c, _) => a < c && c < b
    | _, _ => false

private def scan (o : Action) (f : Lean.Name) (i : Info) (c : Code) : Info := c.fold (fun i c => match c with
  | .let x t _ e k => match e with
    | .call g as =>
      if (g == f || i.cands.contains g) && t.lay == o.carrier.lay then
        let arg := match i.cands[g]? with | some (.arg n) => (as[n]?).map (·.var) | _ => none
        { i with defs := i.defs.insert x (.call g arg), scope := i.scope.insert x k }
      else i
    | .prim g [a, b] =>
      if t.lay != o.carrier.lay then i
      else if g == o.mul then { i with defs := i.defs.insert x (.add a.var b.var), scope := i.scope.insert x k }
      else if o.ext g then { i with defs := i.defs.insert x (.ext a.var), scope := i.scope.insert x k }
      else i
    | .lit l => if litEq o.one l && t.lay == o.carrier.lay then { i with ones := i.ones.insert x } else i
    | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .prim .. => i
  | .jp j ps _ b _ =>
    let i := { i with jps := i.jps.insert j ps }
    ps.zipIdx.foldl (fun i ((p, t), n) =>
      if t.lay == o.carrier.lay then { i with defs := i.defs.insert p (.param j n), scope := i.scope.insert p b } else i) i
  | .cases .. | .inc .. | .dec .. | .jmp .. | .ret _ | .unreachable => i) i

private def plus : Option (Option Nat) → Option (Option Nat) → Option (Option Nat)
  | some (some a), some (some b) => some (some (a + b))
  | some none, some _ | some _, some none => some none
  | _, _ => none

private def both : Option (Option Nat) → Option (Option Nat) → Option (Option Nat)
  | some none, r | r, some none => r
  | some (some a), some (some b) => if a == b then some (some a) else none
  | _, _ => none

private def summand (o : Action) (i : Info) (x : Var) (n : Nat) : Expr → Bool
  | .prim g [a, b] => g == o.mul || (o.ext g && a.var == x && b.var != x)
  | .call g as => n == 1 && (match i.cands[g]? with | some (.arg m) => (as[m]?).map (·.var) == some x | _ => false)
  | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .prim .. => false

private def adds (o : Action) (i : Info) (s : HashSet Var) (x : Var) (env : HashMap JoinId (Option (Option Nat))) (c : Code) : Option (Option Nat) :=
  Code.walk (ρ := HashMap JoinId (Option (Option Nat))) (γ := Option (Option Nat)) (fun env _ fc => match fc with
    | .let y _ _ e k =>
      let n := (Expr.vars e).count x
      if n == 0 then k env else
      if s.contains y && summand o i x n e then plus (some (some n)) (k env) else none
    | .jp j _ _ b k => k (env.insert j (b env))
    | .jmp j ys =>
      let ps := i.jps.getD j []
      if ps.length == ys.length && (ps.zip ys).all (fun ((p, _), y) => y.var != x || s.contains p) then
        plus (some (some ((ys.map (·.var)).count x))) (env.getD j (some (some 0)))
      else none
    | .cases y alts d =>
      if y.var == x then none else
      let r := alts.foldl (fun r p => both r (p.2 env)) (some none)
      match d with | some c => both r (c env) | none => r
    | .ret y => some (some (if y.var == x then 1 else 0))
    | .unreachable => some none
    | .inc y _ k | .dec y k => if y == x then none else k env) env c

private def Info.first (o : Action) (i : Info) (s : HashSet Var) : Nat → Var → Option Var
  | 0, _ => none
  | n + 1, w => match i.defs[w]? with
    | some (.add a b) =>
      if s.contains a then i.first o s n a
      else if s.contains b && o.side == .left then i.first o s n b
      else some w
    | some (.ext a) => if s.contains a then i.first o s n a else some w
    | some (.call _ (some a)) => if s.contains a then i.first o s n a else some w
    | some (.call _ none) => some w
    | some .arg | some (.param ..) | none => none

private def Info.early (o : Action) (i : Info) (s : HashSet Var) (x : Var) : Option (Var × Var) :=
  if o.comm || o.side != .left then none else
  match i.defs[x]? with
  | some (.add l r) =>
    if s.contains r && !s.contains l && !i.ones.contains l then
      (i.first o s (i.defs.size + 1) r).bind fun v => if i.inScope l v then some (v, l) else none
    else none
  | _ => none

private def Info.inOrder (o : Action) (i : Info) (s : HashSet Var) (x : Var) : Bool :=
  o.comm || match i.defs[x]? with
    | some (.add a b) => match o.order [a, b] with
      | [l, r] => !(s.contains r && !s.contains l && !i.ones.contains l) || (i.early o s x).isSome
      | _ => true
    | _ => true

private def Info.summed (o : Action) (i : Info) (s : HashSet Var) (x : Var) : Bool :=
  i.inOrder o s x && match i.scope[x]? with
  | some c => adds o i s x {} c == some (some 1)
  | none => false

private def summedSet (o : Action) (i : Info) : HashSet Var :=
  Fix.shrink (·.size) (fun s => s.fold (fun t x => if i.summed o s x then t.insert x else t) {}) (i.defs.fold (fun s x _ => s.insert x) {})

private def Info.withEarly (o : Action) (i : Info) (s : HashSet Var) (c : Code) : Info :=
  (c.letList.map (·.1)).foldl (fun i x => if !s.contains x then i else match i.early o s x with
    | some (v, l) => { i with earlyAt := i.earlyAt.insert v ((x, l) :: i.earlyAt.getD v []), earlyFor := i.earlyFor.insert x }
    | none => i) i

private def combine (s ones : HashSet Var) (st xs : List Var) : Option (List Var) :=
  let xs := xs.filter (!ones.contains ·)
  let pre := xs.takeWhile s.contains
  if (xs.drop pre.length).any s.contains then none else
  if st.drop (st.length - pre.length) == pre then some (st.take (st.length - pre.length)) else none

private def ordered (o : Action) (i : Info) (s : HashSet Var) : Analysis (Analysis.T Id (List Var)) (List Var) (List Var) Bool where
  node st _ fc := match fc with
    | .let x _ _ e (_, k) =>
      if !s.contains x then k st else
      let st := st ++ (i.earlyAt.getD x []).map (·.1)
      let ops : List Var := match i.defs[x]?, e with
        | some (.add a b), _ => if i.earlyFor.contains x then [x, b] else o.order [a, b]
        | some (.ext a), _ => [a]
        | some (.call _ a), _ => a.toList
        | _, _ => []
      match combine s i.ones st ops with
      | some st => k (st ++ [x])
      | none => return false
    | .cases _ alts d => do
      let rs ← alts.mapM fun p => p.2.2 st
      let r ← match d with | some (_, c) => c st | none => pure true
      return r && rs.all id
    | .ret v => return if s.contains v.var then st == [v.var] else st.isEmpty
    | .unreachable | .jp .. | .jmp .. => return true
    | .inc _ _ (_, k) | .dec _ (_, k) => k st
  jump st j ys prev :=
    let pairs := o.order (((i.jps.getD j []).zip ys).filter (s.contains ·.1.1))
    match combine s i.ones st (pairs.map (·.2.var)) with
    | none => pure (prev, false)
    | some st =>
      let st := st ++ pairs.map (·.1.1)
      match prev with
      | some p => pure (prev, p == st)
      | none => pure (some st, true)
  jp st _ k b := do
    let (rk, e) ← k st none
    if !rk then return false
    match e with
    | some st' => return (← b st' e).1
    | none => return true

private def Info.ordered (o : Action) (i : Info) (s : HashSet Var) (st : List Var) (c : Code) : Bool :=
  o.comm || (Acc.ordered o i s).eval st c

private def hasOp (o : Action) (c : Code) : Bool :=
  (Version.lets {} c).fold (fun r _ e => r || match e with
    | .prim g _ => g == o.mul || o.ext g
    | .lit .. | .var .. | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false) false

private def sumParam (o : Action) (modes : Bool) (g : Decl) : Option Nat :=
  if g.ret.lay != o.carrier.lay || modes && g.moded || !hasOp o g.body then none else
  g.params.zipIdx.findSome? fun ((p, t), n) =>
    if t.lay != o.carrier.lay then none else
    let i := scan o g.name (Info.start (({} : HashMap Lean.Name Cand).insert g.name (.arg n)) g) g.body
    let i := { i with defs := i.defs.insert p .arg, scope := i.scope.insert p g.body }
    let s := summedSet o i
    let i := i.withEarly o s g.body
    if s.contains p && i.ordered o s [p] g.body then some n else none

private abbrev M := StateM Nat


private def absorb (o : Action) (z : HashSet Var) (a : Var) (y : Operand) (k : Var → M Code) : M Code := do
  if z.contains y.var then k a else
  let n ← fresh
  return .let n o.monoid false (.prim o.mul (o.pair (Operand.of a) y)) (← k n)

private def absorbAll (o : Action) (z : HashSet Var) (a : Var) (k : Var → M Code) : List Operand → M Code
  | [] => k a
  | y :: ys => absorb o z a y fun a => absorbAll o z a k ys

private def body (o : Action) (f' : Lean.Name) (cands : HashMap Lean.Name Cand) (s z : HashSet Var) (jps : HashMap JoinId (List (Var × Place.TL)))
    (ea : HashMap Var (List (Var × Var))) (ef : HashSet Var) (a : Var) (c : Code) : M Code :=
  Code.walkM (ρ := Var) (fun a _ fc => match fc with
    | .let x t ct e k =>
      if s.contains x then
        absorbAll o z a (fun a => match e with
        | .call g as => match cands[g]? with
          | some (.arg n) => absorb o z a (as.getD n (Operand.of a)) fun a => do
              return .let x t false (.call g (as.set n (Operand.of a))) (← k x)
          | some (.copy g') => return .let x t false (.call g' (as ++ [Operand.of a])) (← k x)
          | none => return .let x t false (.call f' (as ++ [Operand.of a])) (← k x)
        | .prim g [y, w] =>
          if g == o.mul then absorbAll o z a k (if ef.contains x then [w] else o.order [y, w])
          else absorb o z a y fun a => do return .let x t false (.prim g [Operand.of a, w]) (← k x)
        | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .prim .. => return .let x t ct e (← k a))
          ((ea.getD x []).map (Operand.of ·.2))
      else return .let x t ct e (← k a)
    | .jp j ps jc b k => do
      let acc ← fresh
      let b ← b acc
      return .jp j (ps.filter (!s.contains ·.1) ++ [(acc, o.monoid)]) jc b (← k a)
    | .jmp j ys =>
      let ps := jps.getD j []
      let pairs := ps.zip ys
      absorbAll o z a (fun a => pure (.jmp j ((pairs.filter (!s.contains ·.1.1)).map (·.2) ++ [Operand.of a])))
        (o.order ((pairs.filter (s.contains ·.1.1)).map (·.2)))
    | .cases x alts d => do
      let alts ← alts.mapM fun pa => return (pa.1, ← pa.2 a)
      let d ← match d with | some c => some <$> c a | none => pure none
      return .cases x alts d
    | .ret x =>
      if z.contains x.var then pure (.ret (Operand.of a)) else do
      let n ← fresh
      return .let n o.carrier false (.prim o.act (o.pair (Operand.of a) x)) (.ret (Operand.of n))
    | .unreachable => pure .unreachable
    | .inc x n k => return .inc x n (← k a)
    | .dec x k => return .dec x (← k a)) a c

private def accName (f : Lean.Name) : Lean.Name := Made.acc.name f

private structure Plan where
  info : Info
  summed : HashSet Var
  calls : Nat
  inner : Nat
  all : Bool
  inOrder : Bool

private def plan (o : Action) (cands : HashMap Lean.Name Cand) (d : Decl) (flat := false) : Option Plan :=
  if d.ret.lay != o.carrier.lay || !hasOp o d.body then none else
  let i := scan o d.name (Info.start (cands.erase d.name) d) d.body
  let i := if flat then { i with defs := i.defs.filter fun _ df => !(df matches .call ..) } else i
  let s := summedSet o i
  let i := i.withEarly o s d.body
  let self (df : Option Def) : Bool := match df with | some (.call g _) => g == d.name | _ => false
  let calls := s.fold (fun n x => if self i.defs[x]? then n + 1 else n) 0
  let adds := s.fold (fun n x => match i.defs[x]? with | some (.add ..) | some (.ext ..) => n + 1 | _ => n) 0
  let inner := s.fold (fun n x => match self i.defs[x]?, i.scope[x]? with | true, some (.ret y) => if y.var == x then n else n + 1 | true, _ => n + 1 | _, _ => n) 0
  if adds == 0 then none else
  some { info := i, summed := s, calls, inner, all := i.defs.fold (fun n _ df => if self (some df) then n + 1 else n) 0 == calls,
         inOrder := i.ordered o s [] d.body }

private def Plan.recursive (q : Plan) : Bool := q.calls > 0 && q.inner > 0

private def build (o : Action) (cands : HashMap Lean.Name Cand) (d : Decl) (q : Plan) : Decl :=
  let a := Decl.firstVar d
  let z := q.info.ones.fold (·.insert ·) q.summed
  let (b, _) := (body o (accName d.name) (cands.erase d.name) q.summed z q.info.jps q.info.earlyAt q.info.earlyFor a d.body).run (a + 1)
  { d with name := accName d.name, made := (d.name, .acc) :: d.made, formals := d.formals ++ [{ x := a, tl := o.monoid }], body := b }

private def entry (o : Action) (d : Decl) : Decl :=
  let a := Decl.firstVar d
  { d with body := .let a o.monoid false (.lit o.one) (.let (a + 1) (d.ret.produced o.carrier.lay) false
      (.call (accName d.name) (d.params.map (fun p => Operand.of p.1) ++ [Operand.of a])) (.ret (Operand.of (a + 1)))) }

private def passes (q : Plan) : List (Lean.Name × Cand) :=
  (q.summed.fold (fun l x => match q.info.defs[x]? with
    | some (.call g _) => match q.info.cands[g]? with | some c => (g, c) :: l | none => l
    | _ => l) []).reverse

private def Cand.show : Cand → String
  | .arg n => s!"sum-arg={n}"
  | .copy g => s!"copy={g}"

private structure Site where
  caller : Lean.Name
  a : Var
  g : Lean.Name
  appended : Option Cand

private def Site.render (s : Site) : String :=
  match s.appended with
  | none => s!"acc\t{s.caller}\tx_{s.a}\t{s.g}\tkept\tthe result has another use"
  | some cd => s!"acc\t{s.caller}\tx_{s.a}\t{s.g}\tappended\t{cd.show}"

private abbrev SM := StateM (Nat × Array Site)

private def sites (o : Action) (cands : HashMap Lean.Name Cand) (caller : Lean.Name) (c : Code) : SM Code :=
  Code.walkP (ρ := Bool) (fun drop c fc => match fc with
    | .let r t ct (.call g ys) (.let a ta ct2 (.prim m [u, v]) k0, k) => do
      let (acc, r') := match o.side with | .left => (u, v) | .right => (v, u)
      let cd := if m == o.mul && r'.var == r && acc.var != r && t.lay == o.carrier.lay then cands[g]? else none
      match cd with
      | none => return .let r t ct (.call g ys) (.let a ta ct2 (.prim m [u, v]) (← k true))
      | some cd =>
        if Version.mentions r k0 then
          modify fun (n, l) => (n, l.push { caller, a, g, appended := none })
          return .let r t ct (.call g ys) (.let a ta ct2 (.prim m [u, v]) (← k true))
        modify fun (n, l) => (n, l.push { caller, a, g, appended := some cd })
        match cd with
        | .copy g' => return .let a ta false (.call g' (ys ++ [acc])) (← k true)
        | .arg n =>
          let (fv, l) ← get
          set (fv + 1, l)
          return .let fv o.monoid false (.prim o.mul (o.pair acc (ys.getD n acc)))
            (.let a ta false (.call g (ys.set n (Operand.of fv))) (← k true))
    | .let x t ct e (_, k) => if drop then k false else return .let x t ct e (← k false)
    | .jp j ps jc (_, b) (_, k) => return .jp j ps jc (← b false) (← k false)
    | .cases x alts d => do
      let alts ← alts.mapM fun pa => return (pa.1, ← pa.2.2 false)
      return .cases x alts (← d.mapM (·.2 false))
    | .inc x n (_, k) => return .inc x n (← k false)
    | .dec x (_, k) => return .dec x (← k false)
    | .jmp .. | .ret _ | .unreachable => pure c) false c

private def reach (decls : List Decl) (copies : HashSet Lean.Name) : HashSet Lean.Name :=
  let calls (d : Decl) : List Lean.Name := d.body.calls.map (·.1) |>.filter copies.contains
  let g : Graph Lean.Name := decls.foldr (fun d g => if copies.contains d.name then g.insert d.name (calls d) else g) {}
  Graph.reach g (decls.filter (!copies.contains ·.name) |>.flatMap calls)

private inductive Out where
  | same
  | loop (q : Plan) (cs : HashMap Lean.Name Cand)
  | copy (q : Plan) (cs : HashMap Lean.Name Cand) (why : Option String)
  | kept (why : Option String)

private def programOne (o : Action) (modes : Bool) (p : Program) : Program × Array String :=
  let names := Fresh.names p
  let sumArg := p.decls.foldl (fun m d => match sumParam o modes d with | some n => m.insert d.name (Cand.arg n) | none => m) ({} : HashMap Lean.Name Cand)
  let copyable : List (Decl × Plan) := if !o.inPlace then [] else p.decls.filterMap fun d =>
    if sumArg.contains d.name || names.contains (accName d.name) || d.keepsCode modes then none else
    (plan o sumArg d).bind fun q => if q.inOrder then some (d, q) else (plan o sumArg d (flat := true)).bind fun q => if q.inOrder then some (d, q) else none
  let cands := copyable.foldl (fun m (d, _) => m.insert d.name (.copy (accName d.name))) sumArg
  let copyOf : HashMap Lean.Name Plan := copyable.foldl (fun m (d, q) => m.insert d.name q) {}
  let decide (d : Decl) : Out :=
    let full := plan o cands d
    let (q, cs) := match full.filter (fun q => q.inOrder || !copyOf.contains d.name), copyOf[d.name]? with
      | some q, _ => (some q, cands)
      | none, some q => (some q, sumArg)
      | none, none => (none, cands)
    match q with
    | none => .same
    | some q =>
      let why : Option String :=
        if (full.map fun f => f.recursive && !f.inOrder).getD false then some "a summand is added out of order"
        else if !q.recursive then none
        else if !q.all then some "a call of itself is used other than added into the result"
        else if names.contains (accName d.name) then some "a function has the name of its copy"
        else if d.keepsCode modes then some "the function has a mode annotation or is a runtime operation"
        else none
      match q.recursive && o.fits d, why, copyOf.contains d.name && q.inOrder with
      | true, none, _ => .loop q cs
      | _, w, true => .copy q cs w
      | _, w, false => .kept w
  let rs := p.decls.map fun d => (d, decide d)
  let log : Array String := rs.foldl (fun l (d, r) => match r with
    | .loop q _ => l.push s!"acc\t{d.name}\t{accName d.name}\tcalls={q.calls}\t{o.mul}" ++
        (passes q).toArray.map fun (g, c) => s!"acc\t{accName d.name}\t{g}\t{c.show}"
    | .copy _ _ (some w) | .kept (some w) => l.push s!"acc\t{d.name}\tkept\t{w}"
    | .copy _ _ none | .kept none | .same => l) #[]
  let decls := rs.flatMap fun (d, r) => match r with
    | .loop q cs => [entry o d, build o cs d q]
    | .copy q cs _ => [d, build o cs d q]
    | .kept _ | .same => [d]
  let copies : HashSet Lean.Name := rs.foldl (fun s (d, r) => match r with | .copy .. => s.insert (accName d.name) | _ => s) {}
  if !o.inPlace then (p.withDecls decls, log) else
  let (decls, slog) := decls.foldl (fun (ds, l) d =>
    let (b, (_, l)) := (sites o cands d.name d.body).run (Decl.firstVar d, l)
    (ds ++ [{ d with body := b }], l)) (([] : List Decl), (#[] : Array Site))
  let live := reach decls copies
  let decls := decls.filter fun d => !copies.contains d.name || live.contains d.name
  let slog := slog.filter fun s => !(copies.contains s.caller && !live.contains s.caller)
  (p.withDecls decls, log ++ slog.map Site.render)

def introduced : List Lean.Name := Prim.namesOf [.str .append]

def program (os : List Action) (modes : Bool) (p : Program) (exts : List ExtFn := []) : Program × Array String :=
  let (p, log) := os.foldl (fun (p, log) o => let (q, l) := programOne o modes p; (q, log ++ l)) (p, #[])
  (p.addUsedExtDefaults (exts.filter fun e => introduced.contains e.name), log)

end Hpl.Acc

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure AccP where
  exts : List ExtFn
  word : Nat
  gates : Gates

def acc (w : When) : Pass Unit Unit {} {} where
  name := match w with | .early => "acc-early" | .late => "acc-late"
  Params := AccP
  params c _ := { exts := c.pre.sexts, word := c.flags.word, gates := gates [.unique] c }
  enabled c := !c.flags.off .acc && !c.flags.off (match w with | .early => .accEarly | .late => .accLate)
  finish := .snapS
  run prm _ p := do
    let q ← match w with
      | .early => logged (Acc.program Acc.early (!prm.gates.off .unique) p prm.exts)
      | .late => logged (Fresh.around p (fun _ q => Acc.program (Acc.late prm.word) (!prm.gates.off .unique) q prm.exts) (fun _ l => l))
    return (.out q, ())

end Hpl.Pipeline.Passes
