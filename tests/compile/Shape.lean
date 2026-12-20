import Leaner.Annot.Expect
import Std.Data.HashMap
open Std

@[expect decl] def hmLoop (n : Nat) : UInt64 := Id.run do
  let mut m : HashMap UInt64 UInt64 := {}
  let mut s : UInt64 := n.toUInt64 + 7
  for i in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    let k := (s >>> 40) &&& 0xFFF
    m := m.insert k (m.getD k 0 + i.toUInt64)
    if i % 3 == 2 then m := m.erase k
  let mut sum : UInt64 := m.size.toUInt64
  for (k, v) in m do
    sum := sum + k * 31 + v
  return sum

@[expect decl] def firstBig (xs : Array UInt64) (t : UInt64) : Option UInt64 := xs.find? (· > t)

inductive PL (α : Type) where
  | nil
  | cons (h : α) (t : PL α)

@[expect decl] def build (n : Nat) (acc : PL UInt64) : PL UInt64 :=
  match n with
  | 0 => acc
  | n + 1 => build n (.cons (n.toUInt64 * 3) acc)

@[expect decl] def sumPL (l : PL UInt64) (acc : UInt64) : UInt64 :=
  match l with
  | .nil => acc
  | .cons h t => sumPL t (acc * 7 + h)

@[noinline, expect decl,
  c "(lean|hpl)_alloc_ctor\\(1, 1, 8\\)" in "^scorePL$",
  noc "hpl_t[0-9]+_(box|unbox)" in "^(build|sumPL|scorePL)$"]
def scorePL (n : Nat) (v : UInt64) : UInt64 :=
  let l := build n (.cons v .nil)
  sumPL l v + sumPL l (v + 1)

@[expect decl] def schedule (seed : UInt32) : UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [0:16] do
    w := w.set! i (seed * (i.toUInt32 + 1))
  for i in [16:64] do
    w := w.set! i (w[i-16]! + (w[i-7]! >>> 3) + w[i-2]!)
  let mut s : UInt32 := 0
  for x in w do s := s ^^^ x
  return s

@[expect run,
  c "^/\\* Std\\.DHashMap\\.Internal\\.AssocList UInt64 UInt64, hpl's layout \\*/$",
  c "(lean|hpl)_alloc_ctor\\(1, 1, 16\\)" in "^Std\\.DHashMap\\.Internal\\.Raw₀\\.insert\\._at_\\.hmLoop\\.spec_1\\._redArg\\._hpl_r$",
  noc "(lean|hpl)_alloc_ctor\\(1, 3, 0\\)|lean_box_uint64" in "^Std\\.DHashMap\\.Internal\\.Raw₀\\.insert\\._at_\\.hmLoop\\.spec_1\\._redArg\\._hpl_r$",
  c "(lean|hpl)_alloc_ctor\\(1, 1, 16\\)|HPL_RESET_COPY\\(x_[0-9]*, 1, 1, 16\\)" in "^Std\\.DHashMap\\.Internal\\.AssocList\\.replace\\._at_\\.Std\\.DHashMap\\.Internal\\.Raw₀\\.insert\\._at_\\.hmLoop\\.spec_1\\.spec_4\\._redArg\\._hpl_r\\._hpl_trmc$",
  noc "_alloc_ctor\\(1, 3, 0\\)|HPL_RESET_COPY\\(x_[0-9]*, 1, 3, 0\\)" in "^Std\\.DHashMap\\.Internal\\.AssocList\\.replace\\._at_\\.Std\\.DHashMap\\.Internal\\.Raw₀\\.insert\\._at_\\.hmLoop\\.spec_1\\.spec_4\\._redArg\\._hpl_r\\._hpl_trmc$",
  c "hpl_lbf?_link\\(" in "^Std\\.DHashMap\\.Internal\\.AssocList\\.replace\\._at_\\.Std\\.DHashMap\\.Internal\\.Raw₀\\.insert\\._at_\\.hmLoop\\.spec_1\\.spec_4\\._redArg\\._hpl_r\\._hpl_trmc$",
  noc "lean_box_uint64|lean_unbox_uint64" in "^Std\\.DHashMap\\.Internal\\.AssocList\\.replace\\._at_\\.Std\\.DHashMap\\.Internal\\.Raw₀\\.insert\\._at_\\.hmLoop\\.spec_1\\.spec_4\\._redArg\\._hpl_r\\._hpl_trmc$",
  c "(lean|hpl)_alloc_ctor\\(1, 1, 8\\)" in "^build\\._hpl_fast$",
  c "(lean|hpl)_alloc_ctor\\(1, 1, 8\\)" in "^build\\._hpl_slow$",
  c "^static inline lean_object\\* (hpl_a[0-9]*)_replicate\\(b_lean_obj_arg c, uint32_t v\\)" "…" "^/\\* hpl: compress\\._hpl \\*/$" "…" "\\1_replicate\\(x_[0-9]*, x_[0-9]*\\)" of "tests/corpus/lean/Sha256.lean" under "--decl compress"]
def main : IO Unit := do
  IO.println s!"hm {hmLoop 0} {hmLoop 10} {hmLoop 5000}"
  IO.println s!"opt {firstBig #[1, 5, 9] 4} {firstBig #[1, 2] 4} {firstBig #[] 0}"
  let l := build 100000 .nil
  IO.println s!"pl {sumPL l 1} {sumPL (build 3 (.cons 99 .nil)) 0}"
  IO.println (scorePL 5000 7)
  IO.println s!"sched {schedule 1} {schedule 0xdeadbeef}"
  let mut m : HashMap UInt64 UInt64 := {}
  let mut s : UInt64 := 7
  for i in [0:3000] do
    s := s * 6364136223846793005 + 1442695040888963407
    let k := (s >>> 40) &&& 0xFF
    m := m.insert k (m.getD k 0 + i.toUInt64)
    if i % 4 == 3 then m := m.erase k
  let mut sum : UInt64 := 0
  for (k, v) in m do sum := sum + k * 31 + v
  IO.println s!"hmMain {sum} {m.size}"
