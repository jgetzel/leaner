import Std.Data.HashMap
open Lean (Name)

namespace ElemsOpenLib

inductive Sh where
  | dot | box (w h : Nat) | tri (a b c : Nat)

@[noinline] def area (s : Sh) : Nat := match s with
  | .dot => 7
  | .box w h => w * h
  | .tri a b c => a + b + c

@[noinline] def boxArea (w : Nat) : Nat := area (.box w (w + 1))

@[noinline] def total (ss : List Sh) : Nat := ss.foldl (fun n s => n + area s) 0


inductive E where
  | lit (n : Nat) | var (x : Nat) | call (g : Name) (xs : List Nat) | prim (g : Name) (xs : List Nat)

inductive C where
  | let (x : Nat) (t : Nat) (e : E) (k : C)
  | inc (x n : Nat) (k : C)
  | dec (x : Nat) (k : C)
  | jp (j : Nat) (ps : List Nat) (b k : C)
  | cases (x : Nat) (alts : List (Nat × C)) (d : Option C)
  | ret (x : Nat)

structure D where
  name : Name
  nats : List Nat
  body : C

partial def natVars : C → List Nat
  | .let _ _ (.prim g xs) k => (if [`Nat.add, `Nat.sub, `Nat.mul, `Nat.decLt, `Nat.decLe, `Nat.decEq].contains g then xs else []) ++ natVars k
  | .let _ _ _ k | .inc _ _ k | .dec _ k => natVars k
  | .jp _ _ b k => natVars b ++ natVars k
  | .cases _ alts d => alts.flatMap (natVars ·.2) ++ (d.map natVars).getD []
  | _ => []

partial def natArgs (np : Std.HashMap Name (List Nat)) : C → List Nat
  | .let _ _ (.call g xs) k => (np.getD g []).filterMap (xs[·]?) ++ natArgs np k
  | .let _ _ _ k | .inc _ _ k | .dec _ k => natArgs np k
  | .jp _ _ b k => natArgs np b ++ natArgs np k
  | .cases _ alts d => alts.flatMap (natArgs np ·.2) ++ (d.map (natArgs np)).getD []
  | _ => []

def natParams (ds : List D) : Std.HashMap Name (List Nat) := Id.run do
  let own : Std.HashMap Name (List Nat) := ds.foldl (init := {}) fun m d => m.insert d.name (d.nats ++ natVars d.body)
  let mut np : Std.HashMap Name (List Nat) := {}
  for _ in [0:ds.length + 1] do
    let mut changed := false
    for d in ds do
      let cur := np.getD d.name []
      let ps := (own.getD d.name []).filter fun i => !cur.contains i
      unless ps.isEmpty do
        np := np.insert d.name (cur ++ ps)
        changed := true
    if !changed then break
  return np

def natArrays (ds : List D) : Std.HashMap Name (List Nat) := Id.run do
  let np := natParams ds
  let nvs : Std.HashMap Name (List Nat) := ds.foldl (init := {}) fun m d => m.insert d.name (natVars d.body ++ natArgs np d.body)
  let mut na : Std.HashMap Name (List Nat) := {}
  for _ in [0:ds.length + 1] do
    let mut changed := false
    for d in ds do
      let nv := nvs.getD d.name []
      let cur := na.getD d.name []
      let ps := nv.filter fun i => !cur.contains i && i % 2 == 0
      unless ps.isEmpty do
        na := na.insert d.name (cur ++ ps)
        changed := true
    if !changed then break
  return na

@[noinline] def mk (n : Nat) : C :=
  (List.range n).foldl (fun c i =>
    if i % 4 == 0 then .jp i [i] (.let i 0 (.prim `Nat.mul [i, i + 2]) (.ret i)) c
    else if i % 4 == 1 then .let i 0 (.prim (if i % 3 == 0 then `Nat.add else `foo.bar) [i, i + 1]) c
    else if i % 4 == 2 then .let i 0 (.call `f [i, 7]) (.cases i [(0, c), (1, .inc i 1 (.ret i))] (some (.dec i (.ret 0))))
    else .let i 0 (.lit i) c) (.ret 0)

@[noinline] def sum3 (xs : Array UInt32) (i : Nat) (acc : UInt32) (suffix : Array α) : UInt32 :=
  if i < xs.size then sum3 xs (i + 1) (acc * 3 + xs[i]!) suffix else acc + xs.size.toUInt32 + suffix.size.toUInt32
termination_by xs.size - i

@[noinline] def useSum3 (n : UInt32) : UInt32 := sum3 #[n, n + 1, n + 2] 0 1 #[n]

end ElemsOpenLib
