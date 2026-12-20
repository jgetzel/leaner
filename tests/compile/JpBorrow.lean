import Leaner.Annot.Expect
inductive E where
  | val : Int → E
  | var : String → E
  | add : E → E → E
  | mul : E → E → E
  | ln : E → E

@[expect decl] def count : E → Nat
  | .val _ => 1
  | .var _ => 1
  | .add f g => count f + count g
  | .mul f g => count f + count g
  | .ln f => count f

@[expect decl] def mixed (e : @& E) (n : Nat) : Nat :=
  let t := match e with
    | .add f _ => f
    | .mul _ g => g
    | _ => .ln (.var (toString n))
  count t + n

@[expect decl] def consts : E → E
  | .val _ => .val 0
  | .var _ => .val (-1)
  | .ln _ => .val (-2147483648)
  | e => .add e (.val 1)

@[expect decl] def valOf : E → Int
  | .val n => n * 3
  | .add _ g => valOf g
  | _ => 7

@[expect decl] def grow : Nat → E → E
  | 0, e => e
  | n + 1, e => grow n (if n % 3 == 0 then .add e e else if n % 3 == 1 then .mul (.ln e) (.var "y") else .mul e (.val n))

@[noinline] def leaf : E := .var "leaf"

@[noinline, expect decl] def pick (e : @& E) (n : Nat) : E × Nat :=
  match e with
  | .add f _ => (f, n + 1)
  | .mul _ g => (g, n + 2)
  | .ln f => (f, n + 3)
  | _ => (leaf, n)

@[noinline, expect decl] def unread (e : @& E) (n : Nat) : Nat :=
  (pick e n).2 * 2

@[noinline, expect decl] def pickIO (e : @& E) (n : Nat) : IO E := do
  if n == 0 then throw (IO.userError "zero")
  match e with
  | .add f _ => pure f
  | .mul _ g => pure g
  | .ln f => pure f
  | _ => pure leaf

@[noinline, expect decl] def unreadIO (e : @& E) (n : Nat) : IO Nat := do
  discard <| pickIO e n
  return n + 1

inductive S where
  | tip : S
  | bin : Nat → Nat → S → S → S

def S.size : S → Nat
  | .tip => 0
  | .bin n .. => n

@[expect decl] def S.ins (x : Nat) : S → S
  | .tip => .bin 1 x .tip .tip
  | .bin n k l r =>
    if x ≤ k then .bin n k l r else
    match S.ins x r with
    | .bin rn rk rl rr =>
      if 3 * l.size < rn then
        let m := match rl with
          | .bin ln .. => ln
          | .tip => 0
        .bin (1 + l.size + rn) rk (.bin (1 + l.size + m) k l rl) rr
      else .bin (1 + l.size + rn) k l (.bin rn rk rl rr)
    | .tip => .bin (1 + l.size) k l .tip

def S.sum : S → Nat
  | .tip => 0
  | .bin _ k l r => k + l.sum + r.sum

@[expect run, flags "--runtime" "lean",
  noc "lean_inc|(lean|hpl)_dec_ref|(lean|hpl)_dec\\(x_0\\)" in "count(\\._hpl)?$",
  c "hpl_dec" in "mixed(\\._hpl)?(\\._hpl_fast)?$",
  c "(lean|hpl)_alloc_ctor" in "consts(\\._hpl)?$" × 1,
  c "static const struct" in "consts(\\._hpl)?$" × 3,
  c "x_[0-9]+ = hpl_l_[A-Za-z0-9_]*___hpl__closed__[0-9a-f]+\\(\\);" in "consts(\\._hpl)?$" × 1,
  c "^static const struct \\{ lean_object h; lean_object\\* f\\[1\\]; \\} (hpl_once_[0-9a-f]+_[0-9]+) = .*UINT64_C\\(3\\)\\)\\}\\};$" "…" "\\(void\\) \\{$" "^return \\(\\(lean_object\\*\\)&\\1\\);$" "^\\}$" in "\\._hpl_closed_[0-9a-f]+$",
  c "^(x_[0-9]+) = l_S_ins___hpl__fast\\(" "…" "lean_nat_dec_lt" in "S\\.ins\\._hpl_fast(\\._hpl)?$",
  c "^(x_[0-9]+) = l_S_ins___hpl__fast\\(" "…" "^x_[0-9]+ = lean_ctor_get\\(\\1, " "…" "^x_[0-9]+ = lean_ctor_get\\(\\1, " "…" "^x_[0-9]+ = lean_ctor_get\\(\\1, " "…" "^x_[0-9]+ = lean_ctor_get\\(\\1, " in "S\\.ins\\._hpl_fast(\\._hpl)?$",
  noc "^(x_[0-9]+) = l_S_ins___hpl__fast\\(" "…" "^(x_[0-9]+) = lean_ctor_get\\(\\1, " "…" "lean_(inc|dec)\\(\\2\\)" in "S\\.ins\\._hpl_fast(\\._hpl)?$" from "^x_[0-9]+ = l_S_ins___hpl__fast\\(" until "lean_nat_dec_lt" "^return ",
  oracle "^oracle\tsummary\t.*\tfailures=0\t.*\tout_of_fuel=[1-9]"]
def main : IO Unit := do
  let e := grow 12 (.var "x")
  IO.println s!"{count e} {mixed e 3} {mixed (.var "z") 4} {mixed (.mul e (.ln e)) 5}"
  let cs := [E.val 5, .var "v", .ln e, e].map consts
  IO.println s!"{cs.map valOf} {cs.map count}"
  IO.println s!"{valOf (consts (consts (.val 9)))} {count (consts (consts (.var "w")))} {(List.range 5).map fun i => valOf (consts (.val (Int.ofNat i)))}"
  let r ← IO.rand 0 0
  let v (i : Nat) : E := .var (toString (r + i))
  let t : E := .mul (v 0) (.add (.add (v 1) (.mul (v 2) (v 3))) (.ln (v 4)))
  let mut k := 0
  let mut held := #[]
  for i in [0:50] do
    k := k + unread t i + (← unreadIO t (i + 1)) + unread (.var "u") i
    held := held.push (.add (.var (toString i)) (.ln (.var "h")))
  IO.println s!"{k} {count t} {count (pick t 0).1} {held.foldl (· + count ·) 0} {(← (unreadIO t 0).toBaseIO) matches .error _}"
  let s := (List.range 40).foldl (fun s i => s.ins (i * 3 % 7 + i)) S.tip
  let s2 := (List.range 10).foldl (fun s i => s.ins (100 + i)) s
  IO.println s!"{s.size} {s.sum} {s2.size} {s2.sum}"
