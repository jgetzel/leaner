module

public import Hpl.Front.WalkP
public import Gear.Fix
import Gear.Graph
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl

def Inline.bodyCost (c : Code) : Nat := c.fold (fun n node => match node with
  | .let _ _ _ (.var _) _ | .let _ _ _ (.lit .erased) _ => n
  | _ => catchall% (n + 1)) 0

inductive Supply.Kind where
  | var
  | join

class Supply (k : Supply.Kind) (σ : Type) where
  get : σ → Nat
  set : σ → Nat → σ
  get_set : ∀ s n, get (set s n) = n := by intros; rfl
  set_get : ∀ s, set s (get s) = s := by intros; rfl
  set_set : ∀ s a b, set (set s a) b = set s b := by intros; rfl

@[expose, inline] def Supply.take (k : Supply.Kind) {σ : Type} {m : Type → Type} [MonadState σ m] [Supply k σ] : m Nat :=
  modifyGet fun s => (Supply.get k s, Supply.set k s (Supply.get k s + 1))

@[inline] def Supply.takeN (k : Supply.Kind) {σ : Type} {m : Type → Type} [MonadState σ m] [Supply k σ] (n : Nat) : m Nat :=
  modifyGet fun s => (Supply.get k s, Supply.set k s (Supply.get k s + n))

abbrev fresh {σ : Type} {m : Type → Type} [MonadState σ m] [Supply .var σ] : m Var := Supply.take .var

abbrev freshJ {σ : Type} {m : Type → Type} [MonadState σ m] [Supply .join σ] : m JoinId := Supply.take .join

instance : Supply k Nat := { get := id, set := fun _ n => n }

def Slot.Of.mapTy (f : Ty → Ty) : Slot → Slot
  | .scalar w o t => .scalar w o (f t)
  | .obj i => .obj i
  | .usize i => .usize i

def Lit.mapTy (f : Ty → Ty) : Lit → Lit
  | .int t n => .int (f t) n
  | .boxed t b => .boxed (f t) b
  | l@(.bool _) | l@(.f64 _) | l@(.f32 _) | l@(.nat _) | l@.erased | l@(.str _) | l@(.static _) => l

def FlatSig.mapTy (f : Ty → Ty) (s : FlatSig) : FlatSig := { s with params := s.params.map f, ret := f s.ret }

def Conversion.Edge.mapTy (f : Ty → Ty) : Conversion.Edge → Conversion.Edge
  | .field i s => .field i (s.mapTy f)
  | a => catchall% a

def Conv.mapTy (f : Ty → Ty) (c : Conv) : Conv :=
  let c : Conv := { c with edge := c.edge.map (Conversion.Edge.mapTy f) }
  { c with src := if c.src == Ty.obj then c.src else f c.src, dst := if c.dst == Ty.obj then c.dst else f c.dst }

def Expr.mapTy (f : Ty → Ty) : Expr → Expr
  | .lit l => .lit (l.mapTy f)
  | .ctor c s u ss fs => .ctor c s u ss (fs.map fun (sl, a) => (sl.mapTy f, a))
  | .proj s x => .proj (s.mapTy f) x
  | .conv c x => .conv (c.mapTy f) x
  | .op (.arr o t) xs => .op (.arr o (f t)) xs
  | .op (.clo (.test (.sig s) k)) xs => .op (.clo (.test (.sig (s.mapTy f)) k)) xs
  | .op (.clo (.call s)) xs => .op (.clo (.call (s.mapTy f))) xs
  | .reuse tok c s u ss st fs => .reuse tok c s u ss st (fs.map fun (sl, a) => (sl.mapTy f, a))
  | .wide (.toWord t) xs => .wide (.toWord (f t)) xs
  | e => catchall% e

def Conversion.mapTy (f : Ty → Ty) (c : Conversion) : Conversion :=
  { c with src := { c.src with lay := f c.src.lay }, dst := { c.dst with lay := f c.dst.lay }, edge := c.edge.mapTy f }

def Place.TL.mapTy (f : Ty → Ty) (t : Place.TL) : Place.TL :=
  let t := t.relay (f t.lay)
  { t with annotation := t.annotation.map f, facts := { t.facts with inPlace := t.facts.inPlace.map fun (s, y) => (s.mapTy f, y) } }

def Code.mapTy (f : Ty → Ty) (c : Code) : Code := c.map {
  bind := fun x t ct e k => .let x (t.mapTy f) ct (e.mapTy f) k
  jp := fun j ps jc b k => .jp j (ps.map fun (y, t) => (y, t.mapTy f)) jc b k }

def Decl.JoinDriver.mapTy (f : Ty → Ty) : Decl.JoinDriver → Decl.JoinDriver
  | .drv j0 r0 j1 b bf => .drv j0 r0 j1 (b.mapTy f) bf
  | .refused why => .refused why

def Decl.Facts.mapTy (f : Ty → Ty) (fa : Decl.Facts) : Decl.Facts :=
  { fa with slot := fa.slot.map (fun s => { s with ty := f s.ty, io := s.io.map fun (g, i, t) => (g, i, f t) }), join := fa.join.map (·.mapTy f) }

def Decl.mapTy (f : Ty → Ty) (d : Decl) : Decl :=
  { d with formals := d.formals.map (fun p => { p with tl := p.tl.mapTy f }), ret := d.ret.mapTy f, body := d.body.mapTy f, writes := d.writes.mapExpr (fun _ => Expr.mapTy f), facts := d.facts.map (·.mapTy f) }

def CArg.mapTy (f : Ty → Ty) : CArg → CArg
  | .val n t sg => .val n (f t) sg
  | .arr n t sg c => .arr n (f t) sg c
  | .sarr n t c => .sarr n (f t) c
  | .ref n t sg => .ref n (f t) sg
  | .out n t sg => .out n (f t) sg
  | .cell n t sg => .cell n (f t) sg
  | .ring n t sg k => .ring n (f t) sg k
  | a@(.unit _) | a@(.str _) | a@(.fn ..) => a

def CRet.mapTy (f : Ty → Ty) : CRet → CRet
  | .val t sg => .val (f t) sg
  | .io r => .io (r.mapTy f)
  | .outs r os => .outs (r.map fun (t, sg) => (f t, sg)) (os.map fun (i, t, sg) => (i, f t, sg))
  | r@.unit | r@(.inplace _) | r@(.fn _) => r

def ExtKind.mapTy (f : Ty → Ty) : ExtKind → ExtKind
  | .hpl s ps r => .hpl s (ps.map f) (f r)
  | .static s e vs => .static s (f e) vs
  | .cffi s g args r nl => .cffi s g (args.map (·.mapTy f)) (r.mapTy f) nl
  | k@(.standard _) | k@(.inline _) | k@(.lean _) | k@(.const ..) => k

def ExtFn.mapTy (f : Ty → Ty) (e : ExtFn) : ExtFn :=
  { e with kind := e.kind.mapTy f, params := e.params.map (fun x => { x with ty := f x.ty }), ret := f e.ret }

def Callback.mapTy (f : Ty → Ty) (cb : Callback) : Callback :=
  { cb with state := cb.state.map (fun (t, sg) => (f t, sg)), args := cb.args.map (·.mapTy f), ret := cb.ret.mapTy f, rty := f cb.rty,
            lps := cb.lps.map (fun x => { x with ty := f x.ty }), lret := f cb.lret }

def AdtInfo.mapTy (f : Ty → Ty) (a : AdtInfo) : AdtInfo :=
  { a with ctors := a.ctors.map fun r => { r with fields := r.fields.map fun (s, t) => (s.mapTy f, f t) } }

def Program.mapTys (f : Ty → Ty) (p : Program) : Program :=
  let q := ((p.mapDecls (·.mapTy f)).withExts (p.exts.map (·.mapTy f))).withAdts (p.adts.map (·.mapTy f))
  { q with
    flats := p.flats.map (·.mapTy f),
    cstructs := p.cstructs.map f, callbacks := p.callbacks.map (·.mapTy f) }

private def Program.usedPrims (p : Program) : Thunk (Std.HashSet Lean.Name) :=
  Thunk.mk fun _ => p.decls.foldl (init := {}) fun s d =>
    d.body.fold (fun s c => match c with
      | .let _ _ _ (.prim g _) _ => s.insert g
      | _ => s) s

def Program.addUsedExtDefaults (p : Program) (es : List ExtFn) : Program :=
  let used := p.usedPrims
  p.addExtDefaults es fun n => used.get.contains n

def Program.keepUsedExts (p : Program) (keep : Lean.Name → Bool) : Program :=
  let used := p.usedPrims
  p.withExts (p.exts.filter fun e => keep e.name || used.get.contains e.name)

def plainStruct : Ty → Bool
  | t@(.struct _ { fields := fs, .. }) => t.cAbi?.isNone && fs.all fun f => plainStruct f.2
  | _ => true

def Decl.semantic (d : Decl) : Decl := { d.mapTL (fun _ t => t.semantic) with facts := none }

def Decl.mapFacts (f : Var → Place.Facts → Place.Facts) (d : Decl) : Decl := d.mapTL fun x t => { t with facts := f x t.facts }

def Decl.setSrcs (m : Std.HashMap Var Src) (d : Decl) : Decl := d.mapFacts fun x f => { f with src := m[x]? }

def Code.foldTL (f : β → Var → Place.TL → β) (b : β) (c : Code) : β := c.fold (fun b c => match c with
  | .let x t .. => f b x t
  | .jp _ ps .. => ps.foldl (fun b p => f b p.1 p.2) b
  | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => b) b

attribute [irreducible] Code.foldTL

section
set_option linter.unusedSimpArgs false

def Code.maxVar (c : Code) : Nat := Code.para (fun _ fc => match fc with
  | .let x _ _ _ k => max x k
  | .jp _ ps _ b k => max (ps.foldl (fun m (p, _) => max m p) 0) (max b k)
  | .cases _ alts d => alts.foldl (fun m p => max m p.2) (match d with | some c => c | none => 0)
  | .inc _ _ k | .dec _ k => k
  | .jmp .. | .ret _ | .unreachable => 0) c

attribute [irreducible] Code.maxVar

def Code.maxJoin (c : Code) : Nat := Code.para (fun _ fc => match fc with
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k
  | .jp j _ _ b k => max j (max b k)
  | .jmp j _ => j
  | .cases _ alts d => alts.foldl (fun m p => max m p.2) (match d with | some a => a | none => 0)
  | .ret .. | .unreachable .. => 0) c

attribute [irreducible] Code.maxJoin

end

def Decl.firstVar (d : Decl) : Nat := max (max (d.params.foldl (fun m (p, _) => max m p) 0) (Code.maxVar d.body)) d.tabMax + 1

def Decl.firstJoin (d : Decl) : Nat := d.body.maxJoin + 1

end Hpl
namespace Hpl.Version
open Std (HashMap HashSet)
section
set_option linter.unusedSimpArgs false

def lets (m : HashMap Var Expr) (c : Code) : HashMap Var Expr := Code.walk (fun m _ fc => match fc with
  | .let x _ _ e k => k (m.insert x e)
  | .jp _ _ _ b k => k (b m)
  | .cases _ alts d => alts.foldl (fun m p => p.2 m) (match d with | some c => c m | none => m)
  | .inc _ _ k | .dec _ k => k m
  | .jmp .. | .ret _ | .unreachable => m) m c

attribute [irreducible] lets

def mentions (x : Var) (c : Code) : Bool := c.any fun
  | .let _ _ _ e _ => (Expr.vars e).contains x
  | .jmp _ xs => xs.any (·.var == x)
  | .cases y .. | .ret y => y.var == x
  | .inc y .. | .dec y .. => y == x
  | .jp .. | .unreachable => false

attribute [irreducible] mentions

end
end Hpl.Version
namespace Hpl.Fresh
open Lean
def names (p : Program) : Std.HashSet Name := p.decls.foldl (·.insert ·.name) {}
end Hpl.Fresh
namespace Hpl.Fuse
open Std (HashMap HashSet)
section
set_option linter.unusedSimpArgs false

def countUses (m : HashMap Var Nat) (c : Code) : HashMap Var Nat := Code.walk (fun m _ fc => match fc with
  | .let _ _ _ e k => k ((Expr.vars e).foldl (fun m y => m.insert y (m.getD y 0 + 1)) m)
  | .jp _ _ _ b k => k (b m)
  | .jmp _ xs => xs.foldl (fun m y => m.insert y.var (m.getD y.var 0 + 1)) m
  | .cases x alts d =>
    let m := m.insert x.var (m.getD x.var 0 + 1)
    alts.foldl (fun m p => p.2 m) (match d with | some c => c m | none => m)
  | .ret x => m.insert x.var (m.getD x.var 0 + 1)
  | .unreachable => m
  | .inc x _ k | .dec x k => k (m.insert x (m.getD x 0 + 1))) m c

attribute [irreducible] countUses

def countUse (x : Var) (c : Code) : Nat := Code.walk (fun n _ fc => match fc with
  | .let _ _ _ e k => k ((Expr.vars e).foldl (fun n y => if y == x then n + 1 else n) n)
  | .jp _ _ _ b k => k (b n)
  | .jmp _ xs => xs.foldl (fun n y => if y.var == x then n + 1 else n) n
  | .cases y alts d =>
    let n := if y.var == x then n + 1 else n
    alts.foldl (fun n p => p.2 n) (match d with | some c => c n | none => n)
  | .ret y => if y.var == x then n + 1 else n
  | .unreachable => n
  | .inc y _ k | .dec y k => k (if y == x then n + 1 else n)) 0 c

end
end Hpl.Fuse
namespace Hpl
open Std (HashSet)
section
set_option linter.unusedSimpArgs false

@[inline] def Code.dceMap (replace : Var → Expr → Expr) (dead : Var → Expr → Bool) (c : Code) : Code × HashSet Var := Code.para (fun _ fc => match fc with
  | .let x t ct e r =>
    let e := replace x e
    if dead x e && !r.2.contains x then r
    else (.let x t ct e r.1, (Expr.vars e).foldl (·.insert ·) r.2)
  | .jp j ps jc rb rk =>
    let (big, small) := if rb.2.size ≥ rk.2.size then (rb.2, rk.2) else (rk.2, rb.2)
    (.jp j ps jc rb.1 rk.1, small.fold (·.insert ·) big)
  | .jmp j xs => (.jmp j xs, xs.foldl (·.insert ·.var) {})
  | .cases x rs rd =>
    let (big, rest) := (rs.map (·.2.2) ++ (match rd with | some r => [r.2] | none => [])).foldl
      (fun (big, rest) s => if s.size > big.size then (s, big :: rest) else (big, s :: rest)) (({} : HashSet Var), ([] : List (HashSet Var)))
    let u := rest.foldl (fun u s => s.fold (·.insert ·) u) big
    (.cases x (rs.map fun r => (r.1, r.2.1)) (match rd with | some r => some r.1 | none => none), u.insert x.var)
  | .ret x => (.ret x, ({} : HashSet Var).insert x.var)
  | .unreachable => (.unreachable, {})
  | .inc x n r => (.inc x n r.1, r.2.insert x)
  | .dec x r => (.dec x r.1, r.2.insert x)) c

def Code.dce (dead : Var → Expr → Bool) (c : Code) : Code × HashSet Var :=
  c.dceMap (fun _ e => e) dead

attribute [irreducible] Code.dce

def Code.dropLets (drop : Var → Expr → Bool) (c : Code) : Code := Code.rewrite (ρ := Unit) { node := fun _ c fc => match fc with
  | .let x t ct e k => if drop x e then k else .let x t ct e k
  | .jp j ps jc b k => .jp j ps jc b k
  | .cases x alts d => .cases x alts d
  | .inc x n k => .inc x n k
  | .dec x k => .dec x k
  | .jmp .. | .ret _ | .unreachable => c } () c

attribute [irreducible] Code.dropLets

end
end Hpl

namespace Hpl

def Code.joins (c : Code) : List (JoinId × List (Var × Place.TL)) := c.collect fun
  | .jp j ps _ _ _ => [(j, ps)]
  | _ => []

def Code.rets (c : Code) : List Var := c.collect fun
  | .ret x => [x.var]
  | _ => []

section
set_option linter.unusedSimpArgs false

attribute [irreducible] Code.rets

end

def Code.firstAlt? : List (Nat × Code × (Unit → Option Code)) → Option (List (Nat × Code))
  | (t, a, f) :: as => match f () with
    | some a' => some ((t, a') :: as.map fun (t, a, _) => (t, a))
    | none => (Code.firstAlt? as).map ((t, a) :: ·)
  | [] => none

@[inline] def Code.rewriteLets (f : Var → Expr → Option Expr) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => match f x e with
    | some e' => .let x t false e' k
    | none => .let x t ct e k }) () c

@[inline] def Code.rewriteFirst? (p : Code → Option Code) (c : Code) : Option Code :=
  Code.walkP (ρ := Unit) (fun _ c fc => (p c).orElse fun _ => match fc with
    | .let x t ct e (_, k) => (k ()).map (.let x t ct e ·)
    | .jp j ps jc (b, fb) (k, fk) => match fb () with
      | some b' => some (.jp j ps jc b' k)
      | none => (fk ()).map (.jp j ps jc b ·)
    | .cases x alts d => match Code.firstAlt? alts with
      | some alts' => some (.cases x alts' (d.map (·.1)))
      | none => (d.bind (·.2 ())).map fun d' => .cases x (alts.map fun (t, a, _) => (t, a)) (some d')
    | .inc x n (_, k) => (k ()).map (.inc x n ·)
    | .dec x (_, k) => (k ()).map (.dec x ·)
    | .jmp .. | .ret _ | .unreachable => none) () c

end Hpl

namespace Hpl

end Hpl

namespace Hpl
open Std (HashMap HashSet)

def Code.usedBesidesRet (c : Code) : HashSet Var :=
  let (direct, jps, jmps) := c.fold (fun (s, jps, jmps) c => match c with
    | .let _ _ _ e _ => ((Expr.vars e).foldl (·.insert ·) s, jps, jmps)
    | .jp j ps _ _ _ => (s, jps.insert j (ps.map (·.1)), jmps)
    | .jmp j xs => (s, jps, (j, xs.map (·.var)) :: jmps)
    | .cases x _ _ => (s.insert x.var, jps, jmps)
    | .inc x _ _ | .dec x _ => (s.insert x, jps, jmps)
    | .ret _ | .unreachable => (s, jps, jmps)) (({} : HashSet Var), ({} : HashMap JoinId (List Var)), ([] : List (JoinId × List Var)))
  let into : HashMap Var (List Var) := jmps.foldl (fun m (j, xs) => (xs.zip (jps.getD j [])).foldl (fun m (a, p) => m.insert a (p :: m.getD a [])) m) {}
  Graph.reachBack into direct.toList

end Hpl
