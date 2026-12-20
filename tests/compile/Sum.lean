import Leaner.Annot.Expect
inductive Shape where
  | empty
  | circ (r : UInt64)
  | rect (w h : UInt64)
  | named (s : String) (n : UInt64)

@[noinline, expect decl, oracle "^oracle\tsum\t.*\tcounted=box,cases,dec,inc,unbox,vfield,vmk$", c "typedef struct \\{ uint64_t tag; union", c "switch \\(x_[0-9]*\\.tag\\)", c "_unboxm\\(x_", c "hpl_dec\\(x_[0-9]*\\.u\\.c", noc "typedef struct \\{ uint64_t tag; union" under "-Z disable=sum", variant "-Z disable=sum"] def find (a : Array UInt64) (k : UInt64) : Option UInt64 := Id.run do
  for i in [0:a.size] do
    if a[i]! == k then return some i.toUInt64
  return none

@[noinline, expect decl] def useFind (a : Array UInt64) (k : UInt64) : UInt64 :=
  match find a k with
  | some i => i + 1
  | none => 0

@[noinline, expect decl] def mk (i : UInt64) : Shape :=
  match i % 4 with
  | 0 => .empty
  | 1 => .circ i
  | 2 => .rect i (i + 1)
  | _ => .named s!"s{i}" i

@[noinline, expect decl] def area (s : Shape) : UInt64 :=
  match s with
  | .empty => 0
  | .circ r => 3 * r * r
  | .rect w h => w * h
  | .named s n => s.length.toUInt64 + n

@[noinline, expect decl,
  c "switch \\(lean_obj_tag\\(x_[0-9]+\\)\\)" in "^bump$",
  noc "hpl_v[0-9]" in "^bump$",
  c "^(static|LEAN_EXPORT) (hpl_v[0-9]+) hpl_l_bump\\(\\2 x_[0-9]+\\)" "…" "switch \\(x_[0-9]+\\.tag\\)" "…" "= \\(\\2\\)\\{\\.tag = 2, " "…" "= \\(\\2\\)\\{\\.tag = 3, " in "^bump\\._hpl$",
  noc "_alloc_ctor\\(|hpl_v[0-9]+_(box|unbox)" in "^bump\\._hpl$"]
def bump (s : Shape) : Shape :=
  match s with
  | .rect w h => .rect h (w + 1)
  | .named s n => .named (s ++ "!") (n + 1)
  | s => s

@[noinline, expect decl,
  c "switch \\(lean_obj_tag\\(x_[0-9]+\\)\\)" in "^bump2$",
  noc "hpl_v[0-9]" in "^bump2$",
  c "^(static|LEAN_EXPORT) (hpl_v[0-9]+) hpl_l_bump2\\(\\2 x_[0-9]+\\)" "…" "switch \\(x_[0-9]+\\.tag\\)" "…" "= \\(\\2\\)\\{\\.tag = 1, " "…" "= \\(\\2\\)\\{\\.tag = 3, " in "^bump2\\._hpl$",
  noc "_alloc_ctor\\(|hpl_v[0-9]+_(box|unbox)" in "^bump2\\._hpl$"]
def bump2 (s : Shape) : Shape :=
  match s with
  | .circ r => .circ (r + 2)
  | .named s n => .named s (n + 2)
  | s => s

@[noinline, expect decl] def twice (s : Shape) : UInt64 := area s + area (bump s) + area (bump2 s)

@[noinline, expect decl] def chain (i : UInt64) : UInt64 := area (mk i) + area (mk (i + 1))

@[noinline, expect decl] def exc (i : UInt64) : Except String UInt64 :=
  if i % 3 == 0 then .error s!"bad {i}" else .ok (i * 2)

@[noinline, expect decl] def useExc (i : UInt64) : String :=
  match exc i with
  | .ok v => toString v
  | .error e => e

@[noinline, expect decl] def optF (x : Float) : Option Float := if x < 0 then none else some (x.sqrt)

@[noinline, expect decl] def useOptF (x : Float) : Float :=
  match optF x with
  | some y => y + 1
  | none => -1

structure P where
  x : UInt64
  y : UInt64

@[noinline, expect decl] def optP (i : UInt64) : Option P := if i % 3 == 0 then none else some ⟨i, i * 2⟩
@[noinline, expect decl] def exP (i : UInt64) : Except String (UInt64 × UInt64) :=
  if i % 4 == 0 then .error s!"e{i}" else .ok (i, i + 7)
@[noinline, expect decl] def optS (i : UInt64) : Option String := if i % 2 == 0 then none else some s!"v{i}"
@[noinline, expect decl] def exS (i : UInt64) : Except String String :=
  if i % 5 == 0 then .error "five" else .ok (toString i ++ "!")
@[noinline, expect decl] def nest (i : UInt64) : Except String (Option UInt64) :=
  if i % 3 == 0 then .error "three" else if i % 3 == 1 then .ok none else .ok (some i)

@[noinline, expect decl] def useAll (i : UInt64) : String :=
  let a := match optP i with | some p => s!"{p.x}+{p.y}" | none => "-"
  let b := match exP i with | .ok (u, v) => s!"{u * v}" | .error e => e
  let c := match optS i with | some s => s ++ s | none => "none"
  let d := match exS i with | .ok s => s | .error e => e
  let e := match nest i with | .ok (some v) => s!"s{v}" | .ok none => "n" | .error e => e
  a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e

@[noinline, expect decl] def libFind (l : List UInt64) (k : UInt64) : UInt64 :=
  match l.find? (· > k) with
  | some v => v
  | none => 0

@[noinline, expect decl] def libIdx (a : Array String) (k : String) : Nat :=
  match a.findIdx? (· == k) with
  | some i => i + 1
  | none => 0

@[noinline, expect decl] def viaLoop (n : UInt64) : UInt64 := Id.run do
  let mut best : Option UInt64 := none
  for i in [0:n.toNat] do
    match best with
    | none => best := some i.toUInt64
    | some b => if (i.toUInt64 * 7) % 11 > b % 11 then best := some i.toUInt64
  return best.getD 0

structure Pair where
  s : Shape
  n : UInt64

@[noinline, expect decl] def mkPair (i : UInt64) : Pair := ⟨mk i, i⟩
@[noinline, expect decl] def usePair (p : Pair) : UInt64 := area p.s + p.n
@[noinline, expect decl] def twicePair (p : Pair) : UInt64 := usePair p + usePair { p with n := p.n + 1 }
@[noinline, expect decl] def pairLoop (n : UInt64) : UInt64 := Id.run do
  let mut t : UInt64 := 0
  for i in [0:n.toNat] do t := t + twicePair (mkPair i.toUInt64)
  return t

@[noinline, expect decl] def refMatch (x : UInt64) (r : IO.Ref (Except String (Option UInt64))) : IO (Except String (Option UInt64)) := do
  for _ in [0:(x % 12).toNat] do
    r.modify fun acc =>
      let sh := match (Except.ok none : Except String (Option UInt64)) with
        | .ok none => (match acc with | .ok none => acc | _ => acc)
        | sh => sh
      match sh with
      | .ok none => (match acc with | .ok none => .error "none" | _ => acc)
      | _ => sh
  r.get

@[expect run] def main : IO Unit := do
  for (x, v) in [(0, Except.ok none), (5, .ok none), (5, .ok (some 3)), (5, .error "e")] do
    IO.println s!"refMatch {x} = {repr (← refMatch x (← IO.mkRef v))}"
  for n in [0, 3, 40] do IO.println s!"pairLoop {n} = {pairLoop n.toUInt64}"

  for i in [0:9] do IO.println s!"twice {i} = {twice (mk i.toUInt64)} {area (bump (mk i.toUInt64))}"
  let a : Array UInt64 := #[5, 7, 9, 11]
  for k in [4:12] do IO.println s!"find {k} = {useFind a k.toUInt64}"
  for i in [0:9] do IO.println s!"chain {i} = {chain i.toUInt64}"
  for i in [0:7] do IO.println s!"exc {i} = {useExc i.toUInt64}"
  for x in [-1.0, 0.0, 2.0, 9.0] do IO.println s!"optF {x} = {useOptF x}"
  for i in [0:11] do IO.println s!"useAll {i} = {useAll i.toUInt64}"
  IO.println s!"libFind {libFind [1, 5, 9] 4} {libFind [1, 5, 9] 9} libIdx {libIdx #["a", "b"] "b"} {libIdx #["a"] "z"}"
  for n in [0, 1, 5, 20] do IO.println s!"viaLoop {n} = {viaLoop n.toUInt64}"
