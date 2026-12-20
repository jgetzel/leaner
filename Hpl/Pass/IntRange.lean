module

public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
import Hpl.Front.Analysis
import Hpl.Front.PrimSym

public section

namespace Hpl.IntRange

open Std (HashMap)

private structure Env where
  iv : HashMap Var (Int × Int) := {}
  lits : HashMap Var Nat := {}
  bools : HashMap Var Bool := {}
  cmps : HashMap Var (ArithOp × Var × Var) := {}

private def lim : Int := 2 ^ 62
private def inRange (lo hi : Int) : Bool := -lim ≤ lo && hi < lim

private def Env.meet (e : Env) (x : Var) (lo hi : Int) : Env :=
  match e.iv[x]? with
  | some (l, h) => { e with iv := e.iv.insert x (max l lo, min h hi) }
  | none => e

private def Env.learn (e : Env) (g : Var) (tag : Nat) : Env :=
  match e.cmps[g]? with
  | none => e
  | some (op, a, b) =>
    match e.iv[a]?, e.iv[b]? with
    | some (la, ha), some (lb, hb) =>
      match op, tag with
      | .lt, 1 => ((e.meet a (-lim) (hb - 1)).meet b (la + 1) lim)
      | .lt, _ => ((e.meet b (-lim) ha).meet a lb lim)
      | .le, 1 => ((e.meet a (-lim) hb).meet b la lim)
      | .le, _ => ((e.meet b (-lim) (ha - 1)).meet a (lb + 1) lim)
      | .eq, 1 => ((e.meet a lb hb).meet b la ha)
      | _, _ => e
    | _, _ => e

private def Env.cmp (e : Env) (op : ArithOp) (a b : Var) : Option Bool :=
  match e.iv[a]?, e.iv[b]? with
  | some (la, ha), some (lb, hb) =>
    match op with
    | .lt => if ha < lb then some true else if lb ≤ la && hb ≤ la then some false else none
    | .le => if ha ≤ lb then some true else if hb < la then some false else none
    | _ => if la == ha && lb == hb then some (la == lb) else if ha < lb || hb < la then some false else none
  | _, _ => none

private abbrev Ivs := Option (List (Int × Int))

private def joinIv : (Int × Int) → (Int × Int) → (Int × Int) := fun (a, b) (c, d) => (min a c, max b d)

private def code (cname : Lean.Name → Option String) : Analysis (Analysis.T Id Ivs) Env Ivs Code where
  node e _ fc := match fc with
    | .let x ty ct ex (_, k) =>
      let keep (e : Env) : Analysis.T Id Ivs Code := return Code.let x ty ct ex (← k e)
      match ex with
      | .lit (.nat n) => keep { e with lits := e.lits.insert x n }
      | .prim f args =>
        match (cname f).bind Prim.intOp?, args with
        | some .ofNat, [a] =>
          match e.lits[a.var]? with
          | some n => keep (if n < 2 ^ 62 then { e with iv := e.iv.insert x ((n : Int), (n : Int)) } else e)
          | none => keep e
        | some .negSucc, [a] =>
          match e.lits[a.var]? with
          | some n => keep (if n < 2 ^ 62 then { e with iv := e.iv.insert x (-(n : Int) - 1, -(n : Int) - 1) } else e)
          | none => keep e
        | some o, [a, b] =>
          match e.iv[a.var]?, e.iv[b.var]? with
          | some (la, ha), some (lb, hb) =>
            let arith (op : ArithOp) (lo hi : Int) : Analysis.T Id Ivs Code :=
              if inRange lo hi then
                return Code.let x ty false (.arith op a b) (← k { e with iv := e.iv.insert x (lo, hi) })
              else keep e
            let cmp (op : ArithOp) : Analysis.T Id Ivs Code :=
              match e.cmp op a.var b.var with
              | some v => return Code.let x ty false (.lit (.bool v)) (← k { e with bools := e.bools.insert x v })
              | none => return Code.let x ty false (.arith op a b) (← k { e with cmps := e.cmps.insert x (op, a.var, b.var) })
            match o with
            | .add => arith .add (la + lb) (ha + hb)
            | .sub => arith .sub (la - hb) (ha - lb)
            | .mul =>
              let ps := [la * lb, la * hb, ha * lb, ha * hb]
              arith .mul (ps.foldl min (la * lb)) (ps.foldl max (la * lb))
            | .decLt => cmp .lt
            | .decLe => cmp .le
            | .decEq => cmp .eq
            | _ => keep e
          | _, _ => keep e
        | _, _ => keep e
      | .var .. | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. | .lit (.bool ..) | .lit (.int ..) | .lit (.f64 ..) | .lit (.f32 ..) | .lit (.erased ..) | .lit (.str ..) | .lit (.boxed ..) | .lit (.static ..) => keep e
    | .cases x alts d =>
      match e.bools[x.var]? with
      | some v =>
        match alts.lookup (if v then 1 else 0) <|> d with
        | some (_, a) => a e
        | none => pure .unreachable
      | none => do
        let alts' ← alts.mapM fun ta => return (ta.1, ← ta.2.2 (e.learn x.var ta.1))
        let d' ← d.mapM (·.2 (e.learn x.var (if alts.any (·.1 == 1) then 0 else 1)))
        return .cases x alts' d'
    | .inc x n (_, k) => do if e.iv.contains x then k e else return .inc x n (← k e)
    | .dec x (_, k) => do if e.iv.contains x then k e else return .dec x (← k e)
    | .ret x => pure (.ret x)
    | .unreachable => pure .unreachable
    | .jp j ps jc (_, b) (_, k) => return .jp j ps jc (← b e) (← k e)
    | .jmp j args => pure (.jmp j args)
  jump e j args old :=
    let now := args.map (e.iv[·.var]?)
    pure (some (match old with
      | none => if now.all Option.isSome then some (now.filterMap id) else none
      | some none => none
      | some (some old) => if now.all Option.isSome && old.length == now.length then some (old.zip (now.filterMap id) |>.map fun (a, b) => joinIv a b) else none), .jmp j args)
  jp := Analysis.once
    (fun e p _ ivs =>
      let loops := p.body.any fun
        | .jmp j' _ => j' == p.j
        | .let .. | .jp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => false
      pure (some (match ivs.getD none with
        | some l => if !loops && l.length == p.ps.length then { e with iv := (p.ps.zip l).foldl (fun m ((q, _), v) => m.insert q v) e.iv } else e
        | none => e)))
    (fun _ p k' b' => pure (.jp p.j p.ps p.ct (b'.getD p.body) k'))

def program (p : Program) : Program :=
  let cname (f : Lean.Name) : Option String :=
    (p.ext? f).bind fun e => if e.int then (match e.kind with | .standard c => some c | _ => none) else none
  p.mapDecls fun d => { d with body := (code cname).eval {} d.body }

end Hpl.IntRange

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def rc : Pass Unit Unit phC phC :=
  let ks : List Knob := [.intrange]
  withJpContracts {
    name := "rc"
    Params := Bool × Gates
    params c _ := (c.unbox, gates ks c)
    finish := .snapS
    run := fun (unbox, g) _ p => do return (.out (if g.off .intrange || !unbox then p else IntRange.program p), ()) }

end Hpl.Pipeline.Passes
