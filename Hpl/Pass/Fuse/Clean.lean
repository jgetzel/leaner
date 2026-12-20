module

public import Hpl.Front.Counter
import Hpl.Spec.Fuse
import Hpl.Pass.Fuse.Emit
import Hpl.Pass.LayoutEnv
import Hpl.Pass.Inline
import Hpl.Pass.PlaceSub
public import Hpl.Spec.Place
import Hpl.Front.CodeKit
import Hpl.Front.DeclEq
public import Hpl.Front.Again
import Hpl.Front.WalkP
import Gear.Dedup
public import Hpl.Pass.RCDefs
open Gear (dedup)

public section

namespace Hpl.Fuse

open Std (HashMap HashSet)
private def totalThen (tp : HashSet Lean.Name) (c : Code) : Option (List (Var × Expr) × List (Var × Nat) × Code) :=
  Code.walkP (ρ := Unit) (γ := Option (List (Var × Expr) × List (Var × Nat) × Code)) (fun _ c fc => match fc with
    | .ret _ | .jmp .. => some ([], [], c)
    | .let x _ _ e (_, k) => if totalExpr tp e then (k ()).map fun (ls, cs, r) => ((x, e) :: ls, cs, r) else none
    | .cases y [(t, _, k)] none => (k ()).map fun (ls, cs, r) => (ls, (y.var, t) :: cs, r)
    | _ => catchall% none) () c

private def callThen (tp : HashSet Lean.Name) (c : Code) : Option (Var × Lean.Name × List Var × List (Var × Expr) × List (Var × Nat) × Code) :=
  Code.walkP (ρ := Unit) (γ := Option (Var × Lean.Name × List Var × List (Var × Expr) × List (Var × Nat) × Code)) (fun _ _ fc => match fc with
    | .let x _ _ (.call g xs) (k, _) => (totalThen tp k).map fun (ls, cs, t) => (x, g, xs.map (·.var), ls, cs, t)
    | .let _ _ _ e (_, k) => if totalExpr tp e then k () else none
    | _ => none) () c

private def coversAll (size usize ssize : Nat) (fs : List Slot) : Bool :=
  let objs := fs.filterMap fun | .obj i => some i | _ => none
  let words := fs.filterMap fun | .usize i => some i | _ => none
  let scal := fs.filterMap fun | .scalar _ off ty => some (off, (Ty.cellField .lp64 ty).size) | _ => none
  objs.length == size && (List.range size).all objs.contains && words.length == usize && (List.range usize).all words.contains &&
    (dedup (scal.map (·.1))).length == scal.length && (scal.map (·.2)).sum == ssize &&
    objs.length + words.length + scal.length == fs.length

private def sameAfter (defs : HashMap Var Expr) (tags : HashMap Var Nat) (ls : List (Var × Expr)) (r v w z : Var) : Bool :=
  let sub := fun x => if x == r then v else x
  if sub z == w then true else
  match ls.lookup z with
  | some (.ctor c size usize ssize fs) =>
    tags[w]? == some c && coversAll size usize ssize (fs.map (·.1)) &&
      fs.all fun (s, f) => match defs[sub f]? with
        | some (.proj s' w') => w' == w && s' == s
        | _ => false
  | some (.proj s y) =>
    match defs[sub y.var]? with
    | some (.ctor _ _ _ _ fs) => (fs.lookup s).any (·.var == w)
    | _ => catchall% false
  | _ => catchall% false

private def flatTerm (tp : HashSet Lean.Name) (c : Code) : Option (List (Var × Expr) × Code) :=
  Code.walkP (ρ := Unit) (γ := Option (List (Var × Expr) × Code)) (fun _ c fc => match fc with
    | .ret _ | .jmp .. => some ([], c)
    | .let x _ _ e (_, k) => if totalExpr tp e then (k ()).map fun pa => ((x, e) :: pa.1, pa.2) else none
    | .cases _ [(_, _, a)] none => a ()
    | _ => catchall% none) () c

def sameTerm (defs : HashMap Var Expr) (tags : HashMap Var Nat) (jps : HashMap JoinId (List Var × Code)) (tp : HashSet Lean.Name)
    (ls : List (Var × Expr)) (r v : Var) (a : Code) : Nat → Code → Bool
  | fuel, term =>
    let here := match a, term with
      | .ret w, .ret z => sameAfter defs tags ls r v w.var z.var
      | .jmp j ws, .jmp j' zs => j == j' && ws.length == zs.length && (ws.zip zs).all fun (w, z) => sameAfter defs tags ls r v w.var z.var
      | _, _ => catchall% false
    if here then true else
    match fuel, term with
    | fuel + 1, .jmp j zs =>
      match jps[j]? with
      | some (ps, body) =>
        let ren : HashMap Var Var := (ps.zip zs).foldl (fun m (p, x) => m.insert p x.var) {}
        match flatTerm tp (Code.mapVars (.uses fun y => ren.getD y y) body) with
        | some (ls', term') => sameTerm defs tags jps tp (ls ++ ls') r v a fuel term'
        | none => false
      | none => false
    | _, _ => catchall% false

private def endTest (tp : HashSet Lean.Name) (c : Code) : Option (Operand × Operand × Code) :=
  Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
    | .jp _ _ _ _ (_, k) => k ()
    | .let e _ _ (.prim op [i, stop]) (.cases e' alts none, _) => do
      guard (e == e'.var)
      let tag ← match Prim.numOp? .usize op with | some .decEq => some 1 | some .decLt => some 0 | _ => none
      return (i, stop, ← alts.lookup tag)
    | .let _ _ _ e (_, k) => if e.vars.isEmpty && totalExpr tp e then k () else none
    | _ => catchall% none) () c

private def sameEntry (G : Place.Types) (tp : HashSet Lean.Name) (k : Code) (j : JoinId) (d : Decl) (xs : List Operand) : Bool := Id.run do
  let locals := k.foldTL (fun s x _ => s.insert x) ({} : HashSet Var)
  if xs.any (fun a => locals.contains a.var || a.cast.isSome) then return false
  let ren := (d.params.zip xs).foldl (fun (m : HashMap Var Operand) (p, a) => m.insert p.1 a) {}
  let st : Inline.St := { next := k.fold (Code.useStep max) (Code.maxVar k) + 1, nextJ := k.maxJoin + 1 }
  let copy (ren : HashMap Var Operand) (out : Operand → Code) (body : Code) :=
    let body := (Code.dce (fun _ e => totalExpr tp e) body).1
    (Inline.copy [] ren {} out body).run' st
  let actual := copy {} Code.ret k
  let expected := copy ren (fun v => .jmp j [v]) d.body
  let marked (c : Code) := c.any (· matches .let _ _ true _ _ | .inc .. | .dec ..)
  let compatible (a b : Place.TL) := G.leStrict a.ty b.ty && Place.TL.beq { a with ty := b.ty } b
  return !marked actual && !marked expected && Code.beqWith (· == ·) compatible actual expected

private def loopEntry (G : Place.Types) (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) : Code → Option Code
  | .let x t ct e k => do
    guard (totalExpr tp e)
    return .let x t ct e (← loopEntry G tp decls k)
  | .jp j [(x, t)] jc b k => do
    guard (jc == {} && !b.jumpsTo j)
    let (i, stop, .jmp j' [v]) ← endTest tp k | none
    guard (j == j')
    k.calls.findSome? fun (g, ys) => do
      guard (ys.contains stop)
      let d ← decls[g]?
      guard (d.tvars.isEmpty && d.formals.length == ys.length)
      guard (d.ret.key == t.key && d.ret.lay == t.lay && G.leStrict d.ret.ty t.ty)
      let (ip, sp, .ret vp) ← endTest tp d.body | none
      let ps := d.formals.map (·.x)
      guard (ys[← ps.idxOf? sp.var]? == some stop)
      let xs := (ys.set (← ps.idxOf? ip.var) i).set (← ps.idxOf? vp.var) v
      guard (sameEntry G tp k j d xs)
      return .let x t false (.call g xs) b
  | _ => catchall% none

def zeroSame (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (jps : HashMap JoinId (List Var × Code)) (defs : HashMap Var Expr) (tags : HashMap Var Nat) (s : Var) (a b : Code) : Bool := Id.run do
  let some (r, g, xs, ls, cs, term) := callThen tp b | return false
  let some cd := decls[g]? | return false
  let some (i, stop, .ret p) := endTest tp cd.body | return false
  let ps := cd.formals.map (·.x)
  let (some iP, some stopP, some bP) := (ps.idxOf? i.var, ps.idxOf? stop.var, ps.idxOf? p.var) | return false
  let defs := Version.lets defs b
  unless (xs[iP]?).any (fun x => isLit0 defs x || match defs[x]? with | some (.prim g [z]) => Prim.convOp? g == some (.nat, .usize) && isLit0 defs z.var | _ => false) do return false
  unless (match (xs[stopP]?).bind (defs[·]?) with | some (.prim g [s']) => Prim.convOp? g == some (.nat, .usize) && s'.var == s | _ => false : Bool) do return false
  let some v := xs[bP]? | return false
  let defs := ls.foldl (fun m (x, e) => m.insert x e) defs
  let tagOf (y : Var) : Option Nat := match defs[y]? with | some (.ctor c ..) => some c | _ => tags[y]?
  unless cs.all (fun (y, c) => tagOf (if y == r then v else y) == some c) do return false
  return sameTerm defs tags jps tp ls r v a 4 term

abbrev DownC := Counter.DownC

def upEntry? (pd : Decl) (args : List Var) : Option DownC := Counter.upEntry? (· == pd.name) pd args

private def pushOnce (f : Lean.Name) (accP : Nat) (acc : Var) (pushed : Option Var) (c : Code) : Bool :=
  Code.walkP (ρ := Option Var) (γ := Bool) (fun pushed _ fc => match fc with
    | .let x _ _ e (k0, k) =>
      let reads (v : Var) := (Expr.vars e).contains v
      match isPush e, e with
      | some (0, a, v), _ => a == acc && v != acc && pushed.isNone && k (some x)
      | _, .call g ys =>
        if g == f then pushed.isSome && (ys[accP]?).map (·.var) == pushed && !((ys.eraseIdx accP).any fun v => v.var == acc || some v.var == pushed)
          && (match k0 with | .ret r => r == x | _ => false)
        else !reads acc && !(pushed.any reads) && k pushed
      | _, _ => !reads acc && !(pushed.any reads) && k pushed
    | .cases x alts d => x.var != acc && some x.var != pushed && alts.all (·.2.2 pushed) && d.all (·.2 pushed)
    | .jp .. | .jmp .. | .ret _ | .unreachable | .inc .. | .dec .. => false) pushed c

private def doneRet (acc : Var) (c : Code) : Bool := Code.walk (ρ := Unit) (γ := Bool) (fun _ _ fc => match fc with
  | .let _ _ _ e k => !(Expr.vars e).contains acc && k ()
  | .ret r => r == acc
  | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. | .dec .. => false) () c

private def aliasRoot (defs : HashMap Var Expr) : Nat → Var → Var
  | 0, x => x
  | f + 1, x => match defs[x]? with | some (.var y) => aliasRoot defs f y.var | _ => x

def countedSize? (pd : Decl) (args : List Operand) (defs : HashMap Var Expr) : Option Operand := do
  let dc ← upEntry? pd (args.map (·.var))
  let ok (q : Nat) : Bool := Id.run do
    let some (acc, _) := pd.params[q]? | return false
    unless q != dc.cP && q != dc.nP && (args[q]?.bind (defs[·.var]?)).any (isEmpty · == some 0) do return false
    return !dc.pre.any (fun (_, _, e) => (Expr.vars e).contains acc) && doneRet acc dc.done && pushOnce pd.name q acc none dc.step
  guard ((List.range args.length).any ok)
  args[dc.nP]?

private def sameSize (defs : HashMap Var Expr) (a b : Var) : Bool :=
  match defs[a]?, defs[b]? with
  | some (.prim g [_, y]), some (.prim g' [_, y']) => Prim.op? g == some (.arr .arr .size) && Prim.op? g' == some (.arr .arr .size) && y.var == y'.var
  | _, _ => false

def norm (G : Place.Types) (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (jps : HashMap JoinId (List Var × Code)) (defs : HashMap Var Expr) (vals : HashMap Var Nat) (c : Code) : Code :=
  Code.walkP (ρ := HashMap JoinId (List Var × Code) × HashMap Var Expr × HashMap Var Nat) (γ := Code) (fun r c fc => let (jps, defs, vals) := r; match fc with
    | .let x t ct e (_, k) =>
      let vals := match e with
        | .prim g [a, b] => if Prim.numOp? .nat g == some NumOp.decLe && (a.var == b.var || sameSize defs a.var b.var) then vals.insert x 1 else vals
        | _ => vals
      let (e, ct) := match e with
        | .prim sz [_, y] => match Prim.op? sz, defs[aliasRoot defs 8 y.var]? with
          | some (.arr .arr .size), some (.call g args) => match (decls[g]?).bind (countedSize? · args defs) with | some n => (.var n, ct) | none => (e, ct)
          | _, _ => (e, ct)
        | _ => (e, ct)
      .let x t ct e (k (jps, defs.insert x e, vals))
    | .jp j ps jc (b0, b) (_, k) => .jp j ps jc (b r) (k (jps.insert j (ps.map (·.1), b0), defs, vals))
    | .cases x alts d =>
      match (vals[x.var]?).bind fun v => alts.lookup v <|> d with
      | some (_, a) => a r
      | none =>
        let alts' := alts.map fun pa => (pa.1, pa.2.2 (jps, defs, vals.insert x.var pa.1))
        let guard? := match defs[x.var]?, d with
          | some (.prim lt [z, s]), none =>
            match Prim.numOp? .nat lt, defs[z.var]?, alts'.lookup 0, alts'.lookup 1 with
            | some .decLt, some (.lit (.nat 0)), some a, some b => do
              let same := zeroSame tp decls jps defs vals s.var a
              if same b then return b
              let (raw, _) ← alts.lookup 1
              (loopEntry G tp decls raw).filter same
            | _, _, _, _ => none
          | _, _ => none
        guard?.getD (.cases x alts' (d.map (·.2 r)))
    | .inc x n (_, k) => .inc x n (k r)
    | .dec x (_, k) => .dec x (k r)
    | .jmp .. | .ret _ | .unreachable => c) (jps, defs, vals) c

def jumpCount (j : JoinId) (c : Code) : Nat := c.fold (fun n c => match c with
  | .jmp j' _ => if j == j' then n + 1 else n
  | _ => n) 0

private def refines (keys : Thunk (HashMap Var Ty.Lean)) (t : Place.TL) (a : Operand) : Bool :=
  t.lay == .obj && t.key.explicit && Id.run do
    let src := keys.get.getD a.var .anyTy
    return src.refineRead (some t.key) != src

def substJ (j : JoinId) (ps : List (Var × Place.TL)) (b : Code) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite {
    jmp := fun _ j' xs =>
      if j == j' then
        (ps.zip xs).foldr (fun ((x, t), a) k => .let x t false (.var a) k) b
      else .jmp j' xs }) () c

def inlineJps (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite {
    jp := fun _ j ps jc b k => if jumpCount j k == 1 then substJ j ps b k else .jp j ps jc b k }) () c

private def aliasOp (box : Bool) (ren : HashMap Var Operand) (boxes : HashMap Var Layout.BoxSource)
    (key : Ty.Lean) : Expr → Option Operand
  | .var y => some (Version.substOp ren y)
  | .conv c y => do
    guard box
    let a := Version.substOp ren y
    let src ← Layout.unboxSource? c key boxes[a.var]?
    return a.subst fun _ => src
  | _ => catchall% none

def unaliasCode (box : Bool) (c : Code) : Code :=
  let keys := Thunk.mk fun _ => c.keyMap []
  Code.walk (ρ := HashMap Var Operand × HashMap Var Layout.BoxSource) (γ := Code) (fun r _ fc => let (ren, boxes) := r; match fc with
    | .let x t ct e k =>
      match (aliasOp box ren boxes t.key e).filter (!refines keys t ·) with
      | some a => k (ren.insert x { var := a.var, cast := if ct then some t.ty else a.cast }, boxes)
      | none =>
        let e := Version.substExpr ren e
        let boxes := match Layout.boxSource? e t.key with
          | some b => boxes.insert x b
          | none => boxes
        .let x t ct e (k (ren, boxes))
    | .jp j ps jc b k => .jp j ps jc (b r) (k r)
    | .cases x alts d => .cases (Version.substOp ren x) (alts.map fun p => (p.1, p.2 r)) (d.map (· r))
    | .jmp j xs => .jmp j (xs.map (Version.substOp ren))
    | .ret x => .ret (Version.substOp ren x)
    | .inc x n k => .inc (Version.substOp ren (.of x)).var n (k r)
    | .dec x k => .dec (Version.substOp ren (.of x)).var (k r)
    | .unreachable => .unreachable) ({}, {}) c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] unaliasCode

end

def unalias (c : Code) : Code := unaliasCode true c

def clean (tp : HashSet Lean.Name) (c : Code) : Code := (Code.dce (fun _ e => totalExpr tp e) (unalias c)).1

private def jumpTags (j : JoinId) (p : Nat) (ps : List (Var × Place.TL)) (keys : Thunk (HashMap Var Ty.Lean))
    (ctors : HashMap Var (Nat × List (Slot × Operand))) (c : Code) : Option (List Nat) :=
  Code.walk (ρ := HashMap Var (Nat × List (Slot × Operand))) (γ := Option (List Nat)) (fun ctors _ fc => match fc with
    | .let x _ _ e k => k (match e with | .ctor c _ _ _ fs => ctors.insert x (c, fs) | _ => ctors)
    | .jp _ _ _ b k => do pure ((← b ctors) ++ (← k ctors))
    | .cases _ alts d => do
      let ts ← alts.mapM fun pa => pa.2 ctors
      let td ← match d with | some c => c ctors | none => pure []
      pure (ts.flatten ++ td)
    | .inc _ _ k | .dec _ k => k ctors
    | .jmp j' xs => do
      if j != j' then return []
      let (tag, _) ← ctors[(← xs[p]?).var]?
      guard (!(ps.zip xs).any fun ((_, t), a) => refines keys t a)
      return [tag]
    | .ret _ | .unreachable => some []) ctors c

def cancelM : Code.Measure := .collect fun
  | .jp j .. => [j]
  | .let .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => []

private def spliceArms (j : JoinId) (pi : Nat) (ps : List Var) (b : Code) (ctors : HashMap Var (Nat × List (Slot × Operand))) (c : Code) : Code :=
  Code.walk (ρ := HashMap Var (Nat × List (Slot × Operand))) (γ := Code) (fun ctors c fc => match fc with
    | .let x t ct e k => .let x t ct e (k (match e with | .ctor cn _ _ _ fs => ctors.insert x (cn, fs) | _ => ctors))
    | .jp j' ps' jc b' k => .jp j' ps' jc (b' ctors) (k ctors)
    | .cases x alts d => .cases x (alts.map fun pa => (pa.1, pa.2 ctors)) (d.map (· ctors))
    | .inc x n k => .inc x n (k ctors)
    | .dec x k => .dec x (k ctors)
    | .jmp j' xs =>
      if j != j' then c else
      let σ : HashMap Var Operand := ps.zip xs |>.foldl (fun m (p, x) => m.insert p x) {}
      let arm := match b, (xs[pi]?).bind (ctors[·.var]?) with
        | .cases _ alts d, some (t, _) => (alts.lookup t <|> d).getD b
        | _, _ => catchall% b
      Code.mapVars { use := fun _ => Version.substOp σ } arm
    | .ret _ | .unreachable => c) ctors c

def cancelCode (ctors : HashMap Var (Nat × List (Slot × Operand))) (c : Code) : Code :=
  let keys := Thunk.mk fun _ => c.keyMap []
  Code.rewriteAgain cancelM (fun ctors c rec => match cancelM.out c with
    | .let x t ct e k =>
      match e with
      | .ctor cn _ _ _ fs => .let x t ct e (rec (ctors.insert x (cn, fs)) k)
      | .proj s y => match (ctors[y.var]?).bind fun (_, fs) => fs.lookup s with
        | some f => .let x t ct (.var f) (rec ctors k)
        | none => .let x t ct e (rec ctors k)
      | .lit _ | .var _ | .call .. | .prim .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => .let x t ct e (rec ctors k)
    | .jp j ps jc b k =>
      let b := rec ctors b
      let spliced : Option Code := match b with
        | .cases p alts _ => do
          let pi ← (ps.map (·.1)).idxOf? p.var
          let ts ← jumpTags j pi ps keys ctors k.1
          let arms := ts.map fun t => if alts.any (·.1 == t) then some t else none
          guard ((dedup arms).length == arms.length)
          pure (spliceArms j pi (ps.map (·.1)) b ctors k.1)
        | _ => none
      match spliced with
      | some c' => if h : cancelM.key c' < cancelM.key c then rec ctors ⟨c', .left _ _ h⟩ else .jp j ps jc b (rec ctors k)
      | none => .jp j ps jc b (rec ctors k)
    | .cases x alts d =>
      match (ctors[x.var]?).bind fun (cn, _) => (alts.lookup cn) <|> d with
      | some a => rec ctors a
      | none => .cases x (alts.map fun (t, a) => (t, rec ctors a)) (d.map (rec ctors))
    | .inc x n k => .inc x n (rec ctors k)
    | .dec x k => .dec x (rec ctors k)
    | .jmp .. | .ret _ | .unreachable => c) ctors c

def tidy (tp : HashSet Lean.Name) (d : Decl) : Decl :=
  { d with body := clean tp d.body }

def upStep (f name : Lean.Name) (cP : Nat) (n dec one k k1 : Var) (ones al : HashSet Var) (c : Code) : Code :=
  Code.walk (ρ := HashSet Var) (γ := Code) (fun al c fc => match fc with
    | .let x t ct e kk =>
      if x == dec then
        let nOp := match e with | .prim _ (a :: _) => if a.var == n then a else Operand.of n | _ => Operand.of n
        .let k1 t false (.prim `Nat.add [Operand.of k, Operand.of one]) (.let x t ct (.prim `Nat.sub [nOp, Operand.of k1]) (kk al))
      else match e with
        | .prim g [a, b] =>
          if Prim.numOp? .nat g != some NumOp.sub then .let x t ct e (kk al)
          else if a.var == n && b.var == dec then .let x t ct (.var (Operand.of k1)) (kk (al.insert x))
          else if al.contains a.var && ones.contains b.var then .let x t ct (.var (Operand.of k)) (kk al)
          else .let x t ct e (kk al)
        | .call g ys => if g == f then .let x t ct (.call name (ys.set cP (Operand.of k1))) (kk al) else .let x t ct e (kk al)
        | .lit _ | .var _ | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => .let x t ct e (kk al)
    | .jp j ps jc b kk => .jp j ps jc (b al) (kk al)
    | .cases x alts d => .cases x (alts.map fun pa => (pa.1, pa.2 al)) (d.map (· al))
    | .inc x m kk => .inc x m (kk al)
    | .dec x kk => .dec x (kk al)
    | .jmp .. | .ret _ | .unreachable => c) al c

def upOf (tp : HashSet Lean.Name) (d : Decl) (dc : DownC) (name : Lean.Name) : Decl :=
  let b0 := Decl.firstVar d
  let (k, k1, lt) := (b0, b0 + 1, b0 + 2)
  let (c, cty) := (d.params[dc.cP]?).getD (0, Place.TL.nat)
  let n := (d.formals[dc.nP]?.map (·.x)).getD 0
  let ones : HashSet Var := (Version.lets {} d.body).fold (init := {}) fun s x e => if e matches .lit (.nat 1) then s.insert x else s
  let step := upStep d.name name dc.cP n dc.dec dc.one k k1 ones {} dc.step
  let pre := dc.pre.map fun (x, t, e) => if x == dc.test then (x, t, .prim `Nat.decEq [Operand.of k, Operand.of n]) else (x, t, e)
  let ms := letMarks {} d.body
  let body := Code.let c cty false (.prim `Nat.sub [Operand.of n, Operand.of k]) (pre.foldr (fun (x, t, e) r => .let x t (ms.getD x false) e r)
    (.let lt (.cmp) false (.prim `Nat.decLt [Operand.of k, Operand.of n]) (.cases (Operand.of lt) [(1, step), (0, dc.done)] none)))
  Decl.keepWants { d with name, formals := d.formals.set dc.cP { x := k, tl := { cty with facts := { cty.facts with nat := true } } }, body := clean tp body } fun x _ => x != c

end Hpl.Fuse
