module

public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
import Hpl.Pass.ArrayExtent

public section

namespace Hpl.Imply

open Std (HashMap)

structure F where
  bits : Nat
  al : HashMap Var Var := {}
  ub : HashMap Var Nat := {}
  ex : HashMap Var Nat := {}
  rel : List (Bool × Var × Var) := []
  cmp : HashMap Var (Bool × Var × Var) := {}
  eqs : HashMap Var (Var × Var) := {}
  subs : HashMap Var (Var × Var) := {}

def F.c (f : F) (x : Var) : Var := f.al.getD x x
def F.setUb (f : F) (x : Var) (n : Nat) : F :=
  let x := f.c x
  { f with ub := f.ub.insert x (match f.ub[x]? with | some m => min m n | none => n) }

def F.ubOf (f : F) (a : Var) : Option Nat :=
  ([f.ub[a]?] ++ f.rel.filterMap fun (_, a', b) => if a' == a then some f.ub[b]? else none).filterMap id |>.min?

def F.small (f : F) (a : Var) : Bool := (f.ubOf a).any (· ≤ Narrow.smallMaxOn f.bits)

def F.decided (f : F) (g : Var) : Bool :=
  match f.cmp[g]? with
  | none => match f.eqs[g]? with
    | some (a, b) => (match f.ex[a]?, f.ex[b]? with | some u, some v => u == v | _, _ => false)
    | none => false
  | some (strict, a, b) =>
    ((f.rel.any fun (s, a', b') => a' == a && b' == b && (s || !strict)) && f.small a && f.small b) ||
    (a == b && !strict) ||
    (match f.ubOf a, f.ex[b]? with
     | some u, some e => if strict then u < e else u ≤ e
     | _, _ => false)

def F.notTaken (f : F) (g : Var) : F :=
  match f.cmp[g]? with
  | some (true, a, b) =>
    let f := { f with rel := (false, b, a) :: f.rel }
    match f.subs[a]?, f.ex[b]? with
    | some (p, q), some m => if m ≥ 1 then { f with rel := (false, q, p) :: f.rel } else f
    | _, _ => f
  | _ => f

def F.taken (f : F) (g : Var) : F :=
  match f.cmp[g]? with
  | none => f
  | some (strict, a, b) =>
    let f := { f with rel := (strict, a, b) :: f.rel }
    match f.ub[b]?, f.ex[b]? with
    | some u, _ => if strict then (if u == 0 then f else f.setUb a (u - 1)) else f.setUb a u
    | _, _ => f

def F.sub (f : F) (x : Var) (a b : Operand) : F :=
  let f := { f with subs := f.subs.insert x (f.c a, f.c b) }
  match f.ubOf (f.c a) with | some u => f.setUb x u | none => f

def F.succ (f : F) (x a : Var) : F :=
  { f with rel := f.rel.filterMap (fun (st, a', s) => if st && a' == a then some (false, x, s) else none) ++ f.rel }

def F.add (f : F) (x : Var) (a b : Operand) : F :=
  let f := match f.ex[f.c a]?, f.ex[f.c b]? with
    | _, some 1 => f.succ x (f.c a)
    | some 1, _ => f.succ x (f.c b)
    | _, _ => f
  match f.ub[f.c a]?, f.ub[f.c b]? with
  | some u, some v => if u + v < 2 ^ f.bits then f.setUb x (u + v) else f
  | _, _ => f

private def F.extent (f : F) (x : Var) (op : AOp) (el : Ty) : F :=
  match op with
  | .size => f.setUb x (el.arraySizeBound f.bits)
  | .usize => f.setUb x (el.arrayExtent f.bits)
  | _ => catchall% f

def F.bind (f : F) (ck : Option Conv.Kind) (x : Var) : Expr → F
  | .lit (.int ty n) => if n ≤ ty.maxOn f.bits then { f with ex := f.ex.insert x n, ub := f.ub.insert x n } else f
  | .lit (.nat n) => if n ≤ Narrow.smallMaxOn f.bits then { f with ex := f.ex.insert x n, ub := f.ub.insert x n } else f
  | .var y => { f with al := f.al.insert x (f.c y) }
  | .conv c y =>
    match ck with
    | some .natBox | some .retag => { f with al := f.al.insert x (f.c y) }
    | some .natSmall => if c.held == .usize || c.held == .u64 then { f with al := f.al.insert x (f.c y) } else f
    | some .box | some .unbox | some .rebox | some .reshape | none => f
  | .prim g xs =>
    match Prim.op? g, xs with
    | some (.num .nat .sub), [a, b] => f.sub x a b
    | some (.num .nat .add), [a, b] => f.add x a b
    | some (.str .length), [_] => f.setUb x (2 ^ (f.bits - 3))
    | some (.arr c op), _ => f.extent x op c.element
    | _, _ => f
  | .op (.arr op el) _ => f.extent x op el
  | .arith .sub a b | .arith .subx a b => f.sub x a b
  | .arith .add a b => f.add x a b
  | .arith .lt a b => { f with cmp := f.cmp.insert x (true, f.c a, f.c b) }
  | .arith .le a b => { f with cmp := f.cmp.insert x (false, f.c a, f.c b) }
  | .arith .eq a b | .natCmp .eq a b _ => { f with eqs := f.eqs.insert x (f.c a, f.c b) }
  | .natCmp .lt a b _ => { f with cmp := f.cmp.insert x (true, f.c a, f.c b) }
  | .natCmp .le a b _ => { f with cmp := f.cmp.insert x (false, f.c a, f.c b) }
  | .call .. | .ctor .. | .proj .. | .pap .. | .ap .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .arith .. | .natCmp .. | .lit (.bool ..) | .lit (.f64 ..) | .lit (.f32 ..) | .lit (.erased ..) | .lit (.str ..) | .lit (.boxed ..) | .lit (.static ..) => f

def go (f : F) (c : Code) : Code := Code.walk (fun f _ fc => match fc with
  | .let x t ct e k => .let x t ct e (k (f.bind (e.conv?.map fun (cv, _) => cv.kind t.key) x e))
  | .jp j ps jc b k => .jp j ps jc (b f) (k f)
  | .cases g alts d =>
    if f.decided g then
      match alts.lookup 1 <|> d with
      | some a => a (f.taken g)
      | none => .unreachable
    else
      .cases g (alts.map fun p => (p.1, p.2 (if p.1 == 1 then f.taken g else f.notTaken g)))
        (d.map fun a => a (if (alts.lookup 1).isSome && (alts.lookup 0).isNone then f.notTaken g else f))
  | .inc x n k => .inc x n (k f)
  | .dec x k => .dec x (k f)
  | .jmp j xs => .jmp j xs
  | .ret x => .ret x
  | .unreachable => .unreachable) f c

def fresh : List Var → Std.HashSet Var → Bool
  | [], _ => true
  | x :: xs, s => !s.contains x && fresh xs (s.insert x)

private abbrev Immediate := HashMap Var (Option Nat)

private def bindImmediate (bits : Nat) (s : Immediate) (x : Var) (t : Place.TL) (e : Expr) : Immediate :=
  let bounded (n : Option Nat) := match n with
    | some u => if u ≤ Narrow.smallMaxOn bits then s.insert x (some u) else s
    | none => s
  let mark (y : Var) := s.insertIfNew y none
  match e with
  | .lit (.boxed ..) | .op (.arr .size _) _ => mark x
  | .lit (.nat n) => bounded (some n)
  | .var y => match s[y.var]? with | some n => s.insert x n | none => s
  | .prim f ys =>
    if RcCheck.sizePrims.contains f then mark x
    else bounded (Ownership.primBound (m := Id) bits (fun y => s[y]?.join) f (ys.map (·.var)))
  | .conv c y => match c.kind t.key with
    | .natSmall => mark y
    | .natBox => mark x
    | .box | .unbox | .rebox | .retag | .reshape => s
  | .natCmp _ a b r => mark (if r then b else a)
  | _ => catchall% s

private def dropImmediate (bits : Nat) (d : Decl) (c : Code) : Code :=
  let s := d.formals.foldl (init := ({} : Immediate)) fun s p =>
    match p.bound with
    | some b => if p.tl.lay == .obj && b ≤ Narrow.smallMaxOn bits then s.insert p.x (some b) else s
    | none => s
  Code.rewrite (Code.Hooks.toRewrite (sc := { letK := bindImmediate bits }) {
    inc := fun s x n k => if s.contains x then k else .inc x n k
    dec := fun s x k => if s.contains x then k else .dec x k }) s c

def decl (bits : Nat) (d : Decl) : Decl :=
  if fresh ((Decl.binders d).map (·.1)) {} then
    let f : F := d.bounds.foldl (fun f (x, b) => f.setUb x b) { bits }
    { d with body := dropImmediate bits d (go f d.body) }
  else d

def program (bits : Nat) (p : Program) : Program := p.mapDecls (decl bits)

end Hpl.Imply

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def imply : Pass Unit Unit phC phC :=
  withJpContracts {
    name := "imply"
    Params := Nat
    params c _ := c.flags.word
    enabled c := !c.flags.off .imply
    finish := .snapS
    run bits _ p := do return (.out (Imply.program bits p), ()) }

end Hpl.Pipeline.Passes
