module

public import Hpl.Front.IR
import Hpl.Front.Analysis
import Hpl.Front.CodeKit
public import Hpl.Spec.Place
public import Hpl.Front.CatchAll

public section

namespace Hpl.Known

open Std (HashMap)

structure Env where
  tags : HashMap Var Nat := {}
  slots : HashMap Var (List (Slot × Operand)) := {}

abbrev Sites := HashMap JoinId (List (List (Option Nat)))

def Env.tag (v : Env) (a : Operand) : Option Nat := v.tags[a.var]?

def Env.refine (v : Env) (x : Var) (t : Nat) : Env := { v with tags := v.tags.insert x t }

def Env.bind (v : Env) (x : Var) : Expr → Env
  | .ctor c _ _ _ fs => { tags := v.tags.insert x c, slots := v.slots.insert x fs }
  | .vmk c fs => { tags := v.tags.insert x c, slots := v.slots.insert x (fs.zipIdx.map fun (y, i) => (.obj i, y)) }
  | .mk fs => { v with slots := v.slots.insert x (fs.zipIdx.map fun (y, i) => (.obj i, y)) }
  | .lit (.bool b) => v.refine x (if b then 1 else 0)
  | .lit (.int _ n) => v.refine x n
  | .var y =>
    { tags := (v.tags[y.var]?).elim v.tags (v.tags.insert x ·)
      slots := (v.slots[y.var]?).elim v.slots (v.slots.insert x ·) }
  | _ => catchall% v

def Env.slot (v : Env) (s : Slot) (y : Operand) : Option Operand :=
  (v.slots[y.var]?).bind fun fs => (fs.find? (Place.sameCell ·.1 s)).map (·.2)

def Env.read (v : Env) : Expr → Option Operand
  | .proj s y => v.slot s y
  | .field i y => v.slot (.obj i) y
  | .vfield c i y => if v.tag y == some c then v.slot (.obj i) y else none
  | _ => catchall% none

def merge (a b : Sites) : Sites := b.fold (fun m j l => m.insert j (l ++ m.getD j [])) a

def meet : List (Option Nat) → Option Nat
  | [] => none
  | t :: ts => t.filter fun t => ts.all (· == some t)

def projects (x : Var) (c : Code) : Bool :=
  c.letList.any fun (_, _, _, e) => match e with
    | .proj _ y | .field _ y | .vfield _ _ y => y.var == x
    | _ => catchall% false

def step (recs : Std.HashSet JoinId) (v : Env) (c : Code) : Code.F (Env → Code × Sites) → Code × Sites
  | .let x t ct e k =>
    let e := ((v.read e).map Expr.var).getD e
    let (k, s) := k (v.bind x e)
    (.let x t ct e k, s)
  | .jp j ps jc b k =>
    let (k, ks) := k v
    match ks[j]? with
    | none => (k, ks)
    | some sites =>
      let vb := if recs.contains j || jc != {} then v else
        ps.zipIdx.foldl (fun v ((p, _), i) => ((meet (sites.map (·[i]?.join))).map (v.refine p)).getD v) v
      let (b, bs) := b vb
      (.jp j ps jc b k, merge (ks.erase j) (bs.erase j))
  | .jmp j xs => (.jmp j xs, ({} : Sites).insert j [xs.map v.tag])
  | .cases x alts d =>
    let taken : Option Code := match c with
      | .cases _ as0 d0 => (v.tag x).bind fun t => as0.lookup t <|> d0
      | _ => catchall% none
    let fold := v.slots.contains x.var || !taken.any (projects x.var)
    match if fold then (v.tag x).bind fun t => alts.lookup t <|> d else none with
    | some a => a v
    | none =>
      let alts := alts.map fun (t, a) => (t, a (v.refine x.var t))
      let d := d.map (· v)
      (.cases x (alts.map fun (t, a) => (t, a.1)) (d.map (·.1)),
        (alts.map (·.2.2) ++ (d.map (·.2)).toList).foldl merge {})
  | .ret x => (.ret x, {})
  | .unreachable => (.unreachable, {})
  | .inc x n k => let (k, s) := k v; (.inc x n k, s)
  | .dec x k => let (k, s) := k v; (.dec x k, s)

def simp (c : Code) : Code := (Code.walk (step c.recursiveJps) {} c).1

end Hpl.Known
