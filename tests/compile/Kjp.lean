import Leaner.Annot.Expect
import Std.Data.HashMap

structure P where
  s : String
  i : Nat

@[noinline] def peekP (p : P) : Except String (Option Char × P) :=
  if h : p.i < p.s.length then .ok (some (p.s.get ⟨p.i⟩), p) else .ok (none, p)

@[noinline, expect decl] def countA (p : P) (n : Nat) : Except String Nat :=
  match peekP p with
  | .ok (some c, p') => if c == 'a' then .ok (n + p'.i) else .error "x"
  | .ok (none, _) => .ok n
  | .error e => .error e

@[noinline, expect decl] def sumList (m : List (Nat × Nat)) : Nat := Id.run do
  let mut t := 0
  for (k, v) in m do t := t + k * v
  return t

@[noinline, expect decl] def sumMap (m : Std.HashMap UInt64 UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for (k, v) in m do s := s + k * 31 + v
  return s

@[noinline, expect decl] def siftDown (a0 : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let mut a := a0
  let mut i := 0
  let n := a.size
  repeat
    let l := 2 * i + 1
    let r := l + 1
    let mut m := i
    if l < n && a[l]!.1 < a[m]!.1 then m := l
    if r < n && a[r]!.1 < a[m]!.1 then m := r
    if m == i then break
    a := a.swapIfInBounds i m
    i := m
  return a

structure UF where
  parent : Array USize
  size : Array USize
deriving Inhabited

partial def UF.find (u : UF) (x : USize) : USize × UF :=
  let p := u.parent[x.toNat]!
  if p == x then (x, u) else
    let (r, u') := UF.find u p
    (r, { u' with parent := u'.parent.set! x.toNat r })

def UF.union (u : UF) (a b : USize) : Bool × UF :=
  let (ra, u1) := u.find a
  let (rb, u2) := u1.find b
  if ra == rb then (false, u2) else (true, { u2 with parent := u2.parent.set! ra.toNat rb })

@[noinline, expect decl] def ufLoop (n : USize) (es : Array USize) : USize := Id.run do
  let mut p : Array USize := Array.mkEmpty n.toNat
  let mut k : USize := 0
  while k < n do
    p := p.push k
    k := k + 1
  let mut uf : UF := ⟨p, Array.replicate n.toNat 1⟩
  let mut comps := n
  let mut acc : USize := 0
  let mut i : USize := 0
  while i < es.usize do
    let e := es[i.toNat]!
    let (merged, uf') := uf.union e (e + 1)
    uf := uf'
    if merged then comps := comps - 1
    if i % 7 == 0 then acc := acc * 31 + comps
    i := i + 1
  return acc

abbrev M := StateT P (Except String)

def peekM : M (Option Char) := do
  let s ← get
  if s.i < s.s.length then return some (s.s.get ⟨s.i⟩) else return none

@[noinline] def stepM : M Unit := modify fun s => { s with i := s.i + 1 }

partial def skipWsM : M Unit := do
  match ← peekM with
  | some c => if c == ' ' || c == '\n' then stepM; skipWsM
  | none => pure ()

@[noinline, expect decl] def wordsM (n : Nat) : M Nat := do
  let mut k := 0
  for _ in [0:n] do
    skipWsM
    match ← peekM with
    | some c =>
      if c == 'x' then
        stepM
        let mut m := 0
        while m < 3 do
          match ← peekM with
          | some d => if d == 'y' then stepM; m := m + 1 else m := 3
          | none => m := 3
        k := k + 1 + m
        match ← peekM with
        | some e => if e == '!' then throw "bang"
        | none => pure ()
      else throw s!"bad {c}"
    | none => return k
  return k

@[noinline, expect decl] def loopThenCase (x : Nat) : M Nat := do
  let c ← (if x % 2 == 0 then pure (some 'a') else peekM)
  let mut t := 0
  for i in [0:x] do t := t + i * x
  match c with
  | some d => if d == 'a' then stepM; return t + 1 else return t
  | none => return t + 2

inductive Tok where
  | num (n : Nat)
  | word (s : String)

@[noinline] def classify (k : Nat) (s : String) : Tok := if k % 3 == 0 then .num (k * 7) else .word s

@[noinline, expect decl] def tokLen (k : Nat) (s : String) : Nat := Id.run do
  let t := classify k s
  let mut acc := 0
  for i in [0:k] do acc := acc + i
  match t with
  | .num n => return n + acc
  | .word w => return w.length + 100 + acc

@[expect run,
  noc "(lean|hpl)_alloc_ctor\\(1, 0, 4\\)|(lean|hpl)_alloc_ctor\\(0, 2, 0\\)|hpl_s[0-9]*_boxm\\(" in "countA(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor" in "sumMap\\.spec_1(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\([01], 1, 0\\)" in "siftDown\\.spec_0\\._redArg\\.(_hpl_t\\.)?_hpl_fast(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\([01], 1, 0\\)" in "siftDown\\.spec_0\\._redArg\\.(_hpl_t\\.)?_hpl_slow(\\._hpl)?$",
  c "(lean|hpl)_alloc_ctor\\([01], 1, 0\\)" in "siftDown\\.spec_0\\._redArg\\.(_hpl_t\\.)?_hpl_fast(\\._hpl)?$" under "-Z disable=kjp,stride,tuple,sum" ≥ 1,
  c "(lean|hpl)_alloc_ctor" in "sumMap\\.spec_1(\\._hpl)?$" under "-Z disable=kjp,stride,tuple,sum" ≥ 1,
  noc "(lean|hpl)_alloc_ctor\\(0, 2, 0\\)|hpl_s[0-9]*_boxm(_s)?\\(" in "^peek[MP]\\._hpl$",
  noc "hpl_s[0-9]*_unboxm\\(" in "countA\\._hpl$",
  c "^x_([0-9]+) = hpl_l_peek[MP]\\(" "switch \\(x_\\1\\.tag\\)" in "^countA\\._hpl$",
  c "(lean|hpl)_alloc_ctor\\(0, 2, 0\\)|hpl_s[0-9]*_boxm(_s)?\\(" in "^peek[MP]\\._hpl$" under "-Z disable=kjp,stride,tuple,sum",
  c "^x_([0-9]+) = hpl_l_peek[MP]\\(" "switch \\(lean_ptr_tag\\(x_\\1\\)\\)" in "^countA\\._hpl$" under "-Z disable=kjp,stride,tuple,sum",
  c "generated by hpl" of "tests/corpus/real/lean/Json.lean",
  sh "STEP_TIMEOUT=120 tests/fuzz/fuzz.sh --files tests/fuzz/fuzz-failures/seed-7770027.split.lean",
  noc "(lean|hpl)_alloc_ctor" in "^tokLen$",
  c "switch \\(x_[0-9]+\\.tag\\)" in "^tokLen$",
  c "lean_ptr_tag\\(" in "^tokLen$" under "-Z disable=kjp,stride,tuple,sum" ≥ 1,
  herr "^kjp.*thread" under "--decl ufLoop -Z decl-like=ufLoop --explain",
  c "lean_box_usize" in "ufLoop|^UF\\." under "--decl ufLoop -Z decl-like=ufLoop --explain" × 1,
  c "^static lean_object\\* l_ufLoop___boxed\\(" "…" "^r = l_ufLoop\\(" "…" "^return lean_box_usize\\(r\\);$" in "^ufLoop$" under "--decl ufLoop -Z decl-like=ufLoop --explain"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  IO.println s!"{match countA ⟨"abc", z⟩ 5 with | .ok n => n | .error _ => 999}"
  IO.println s!"{match countA ⟨"abc", 7 + z⟩ 5 with | .ok n => n | .error _ => 999}"
  IO.println s!"{match countA ⟨"bbc", z⟩ 5 with | .ok n => n | .error _ => 999}"
  IO.println s!"{sumList ((List.range (10 + z)).map fun i => (i, i + 1))}"
  let m : Std.HashMap UInt64 UInt64 := (List.range (50 + z)).foldl (fun m i => m.insert (i.toUInt64 * 7) i.toUInt64) {}
  IO.println s!"{sumMap m}"
  IO.println s!"{siftDown ((List.range (40 + z)).toArray.map fun i => ((i * 7919 + 13) % 101, i))}"
  IO.println s!"{ufLoop (20 + z.toUSize) ((Array.range 40).map fun i => (i * 7 % 19).toUSize)}"
  IO.println s!"{match (wordsM 9).run ⟨"x  x \n x", z⟩ with | .ok (n, p) => n + p.i | .error e => e.length}"
  IO.println s!"{match (wordsM 9).run ⟨"x x?", z⟩ with | .ok (n, p) => n + p.i | .error e => e.length}"
  IO.println s!"{match (loopThenCase (4 + z)).run ⟨"abc", z⟩ with | .ok (n, p) => n + p.i | .error e => e.length}"
  IO.println s!"{match (loopThenCase (5 + z)).run ⟨"abc", z⟩ with | .ok (n, p) => n + p.i | .error e => e.length}"
  IO.println s!"{match (loopThenCase (5 + z)).run ⟨"", z⟩ with | .ok (n, p) => n + p.i | .error e => e.length}"
  IO.println s!"{tokLen (3 + z) "abcd"} {tokLen (4 + z) "abcd"} {tokLen (6 + z) ""} {tokLen (5 + z) "xy"}"
  return 0
