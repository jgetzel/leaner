def P : Nat := 1000003

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

inductive Expr where
  | num : Nat → Expr
  | x : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | pow : Expr → Nat → Expr

open Expr

def powmod (c k : Nat) : Nat := (List.range k).foldl (fun acc _ => acc * c % P) 1

def simp : Expr → Expr
  | add a b =>
    match simp a, simp b with
    | num 0, e => e
    | e, num 0 => e
    | num p, num q => num ((p + q) % P)
    | a', b' => add a' b'
  | mul a b =>
    match simp a, simp b with
    | num 0, _ => num 0
    | _, num 0 => num 0
    | num 1, e => e
    | e, num 1 => e
    | num p, num q => num (p * q % P)
    | a', b' => mul a' b'
  | pow e k =>
    match simp e with
    | num c => num (powmod c k)
    | e' => if k == 0 then num 1 else if k == 1 then e' else pow e' k
  | e => e

def deriv : Expr → Expr
  | num _ => num 0
  | x => num 1
  | add a b => add (deriv a) (deriv b)
  | mul a b => add (mul (deriv a) b) (mul a (deriv b))
  | pow e k => mul (mul (num k) (pow e (k - 1))) (deriv e)

def size : Expr → Nat
  | add a b => size a + size b + 1
  | mul a b => size a + size b + 1
  | pow e _ => size e + 1
  | _ => 1

def eval (v : Nat) : Expr → Option Nat
  | num c => some c
  | x => some v
  | add a b => do let p ← eval v a; let q ← eval v b; pure ((p + q) % P)
  | mul a b => do let p ← eval v a; let q ← eval v b; pure (p * q % P)
  | pow e k => if k > 8 then none else (eval v e).map (powmod · k)

def gen : Nat → UInt64 → Expr × UInt64
  | 0, s =>
    let s1 := lcg s
    if (s1 >>> 33).toNat % 3 == 0 then (num ((s1 >>> 40).toNat % 10), s1) else (x, s1)
  | d + 1, s =>
    let s1 := lcg s
    match (s1 >>> 33).toNat % 4 with
    | 0 => let (a, s2) := gen d s1; let (b, s3) := gen d s2; (add a b, s3)
    | 1 => let (a, s2) := gen d s1; let (b, s3) := gen d s2; (mul a b, s3)
    | 2 => let (a, s2) := gen d s1; (pow a ((s1 >>> 40).toNat % 4), s2)
    | _ => let (a, s2) := gen d s1; let (b, s3) := gen d s2; (add a b, s3)

def run (n : Nat) : Nat × Nat :=
  let step := fun (st : UInt64 × Nat × Nat) (_ : Nat) =>
    let (s, acc, tot) := st
    let (e, s') := gen 5 s
    let d2 := simp (deriv (simp (deriv e)))
    let v := (eval 3 d2).getD 0
    (s', (acc * 31 + size d2 * 7 + v) % P, tot + size e)
  let (_, acc, tot) := (List.range n).foldl step (0x9E3779B97F4A7C15, 0, 0)
  (acc, tot)

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 2000
  let (acc, tot) := run n
  IO.println s!"{acc} {tot}"
  return 0
