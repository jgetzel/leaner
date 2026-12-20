import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

structure Op where
  f : UInt64 → UInt64
  tag : String

structure FOp where
  g : Float → Float
  n : Nat

@[noinline, expect decl] def sumMap (xs : Array UInt64) (k : UInt64) : UInt64 := (xs.map (· * k)).foldl (· + ·) 0
@[noinline, expect decl] def scaleAll (xs : Array Float) (x : Float) (b : UInt8) : Array Float := xs.map (· * x + b.toFloat)
@[noinline, expect decl] def tagAll (xs : List String) (p : String) : List String := xs.map (fun s => p ++ s ++ p)
@[noinline, expect decl] def countIf (xs : List Nat) (lo : Nat) : Nat := xs.foldl (fun n x => if x > lo then n + 1 else n) 0

@[noinline, expect decl] def mkLam (a : UInt64) : Op := { f := fun x => x * a + 1, tag := "lam" ++ toString a }
@[noinline, expect decl] def mkF (x : Float) (b : UInt8) : FOp := { g := fun y => y * x + b.toFloat, n := b.toNat }
@[noinline, expect decl] def mkCap (s : String) (t : Array UInt64) : Op := { f := fun i => t[i.toNat % (t.size + 1)]! + s.length.toUInt64, tag := s }
@[noinline, expect decl] def runOp (o : Op) (x : UInt64) : String := o.tag ++ ":" ++ toString (o.f (o.f x))
@[noinline, expect decl] def runF (o : FOp) (x : Float) : UInt64 := (o.g (o.g x)).toBits + o.n.toUInt64
@[noinline, expect decl] def ops (a : UInt64) (s : String) : List Op := let o := mkLam a; [o, mkCap s #[a, 2 * a, 3], o]
@[noinline, expect decl] def applyAll (fs : List (UInt64 → UInt64)) (x : UInt64) : UInt64 := fs.foldl (fun acc f => f acc + x) x
@[noinline, expect decl] def runOps (a x : UInt64) (s : String) : UInt64 := applyAll ((ops a s).map (·.f)) x
@[noinline, expect decl] def dropped (a : UInt64) (s : String) : Nat := let o := mkCap s #[a]; o.tag.length
@[noinline, expect decl] def twice (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[noinline, expect decl] def knownCall (a x : UInt64) : UInt64 := twice (fun y => y * a + 3) x + twice (· + a) x
@[expect decl] def twiceInl (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[noinline, expect decl] def knownInl (a x : UInt64) : UInt64 := twiceInl (fun y => y * a + 3) x + twiceInl (· + a) x
@[noinline, expect decl] def knownField (a x : UInt64) : UInt64 := let o : Op := { f := (· ^^^ a), tag := "" }; o.f (o.f x)

@[noinline, expect decl] def sortBy (xs : List UInt64) (k : UInt64) : List UInt64 := xs.mergeSort (fun a b => a % k ≤ b % k)
def table : Array (UInt64 → UInt64) := #[(· + 1), (· * 3), fun x => x ^^^ 0xFF]
@[noinline, expect decl] def viaTable (i x : UInt64) : UInt64 := table[i.toNat % 3]! x + (table[(i + 1).toNat % 3]!) x
@[noinline, expect decl] def pick (b : Bool) (k : UInt64) : Option (UInt64 → UInt64) := if b then some (· + k) else some (· * k)
@[noinline, expect decl] def compose (f g : UInt64 → UInt64) : Option (UInt64 → UInt64) := some (fun x => f (g x))
@[noinline, expect decl] def useOpt (o : Option (UInt64 → UInt64)) (x : UInt64) : UInt64 := match o with | some f => f x | none => 0

structure G1 where
  h : UInt64 → UInt64
  k : Nat
structure G2 where
  h : UInt64 → UInt64 → UInt64
  s : String
@[noinline, expect decl] def mkG1 (a : UInt64) (s : String) : G1 := { h := fun x => x * a + s.length.toUInt64, k := s.length }
@[noinline, expect decl] def runG1 (g : G1) (x : UInt64) : UInt64 := g.h (g.h x) + g.k.toUInt64
@[noinline, expect decl] def mkG2 (a : UInt64) (s : String) : G2 :=
  if a % 2 == 0 then { h := fun x y => x + y * a, s } else { h := fun x y => (x ^^^ y) + s.length.toUInt64, s := s ++ "!" }
@[noinline, expect decl] def runG2 (gs : List G2) (x : UInt64) : UInt64 := gs.foldl (fun acc g => g.h acc x + g.s.length.toUInt64) x
@[noinline, expect decl] def iter (f : UInt64 → UInt64) : Nat → UInt64 → UInt64
  | 0, x => x
  | n + 1, x => iter f n (f x)
@[noinline, expect decl] def callIter (a x : UInt64) (n : Nat) : UInt64 := iter (fun y => y * a + 1) n x + iter (· ^^^ a) n x
@[noinline, expect decl] def add3 (a b c : UInt64) : UInt64 := a + 2 * b + 3 * c
structure F3 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
structure G3 where
  act : F3 → F3
  n : Nat
@[noinline, expect decl] def mkG3 (i : Nat) : G3 :=
  { act := match i % 3 with
      | 0 => fun f => { f with a := (f.a * 3 + i + 1) % 1000003 }
      | 1 => fun f => { f with b := f.b + f.a % 1000 + i }
      | _ => fun f => { f with c := (f.c + f.b + i) % 10007 }
    n := i }
@[noinline, expect decl] def runG3 (gs : List G3) (f : F3) : Nat := let r := gs.foldl (fun f g => { g.act f with a := f.a + g.n }) f; r.a + 3 * r.b + 7 * r.c + r.d + r.e
@[noinline] def app2 (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[noinline, expect decl] def unitArg (x : UInt64) (r : IO.Ref UInt64) : IO UInt64 := do
  for j in [0:(x % 12).toNat] do
    let acc ← r.get
    r.set (app2 (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 (match (((#[("", 1180591620717411303424 + 300)] : Array (String × Nat)).modify (acc % 8).toNat (fun p => (p.1 ++ "x", p.2 * 3))).find? (fun p => p.2 > 848)).map (·.1) with | some p => p.length | none => 5)) (67752388362 + j.toUInt64))
  r.get

def workload (z : UInt64) : IO UInt64 := do
  let mut acc : UInt64 := 0
  for i in [0, 1, 7, 12345] do
    let a := z + i.toUInt64
    let s := "s" ++ toString i
    acc := acc + sumMap #[a, 2, 3] (a + 1) + (countIf [1, i, 5, 9] 4).toUInt64
    acc := acc + (scaleAll #[1.5, -2.0] (a.toFloat) 7).foldl (fun h f => h ^^^ f.toBits) 0
    acc := acc + (tagAll ["x", "é"] s).foldl (fun h t => h + t.length.toUInt64) 0
    IO.println s!"{runOp (mkLam a) 5} {runF (mkF a.toFloat 3) 1.25} {runOp (mkCap s #[1, 2, a]) a} {runOps a 4 s}"
    IO.println s!"{dropped a s} {knownCall a i.toUInt64} {knownInl a i.toUInt64} {knownField a 9} {sortBy [9, 4, a, 17, 3, 8] 5}"
    IO.println s!"{viaTable a 5} {useOpt (pick true a) 3} {useOpt (pick false a) 3} {useOpt (compose (· + a) (· * 2)) 7}"
    IO.println s!"{runG1 (mkG1 a s) 5} {runG2 [mkG2 a s, mkG2 (a + 1) s, mkG2 a "q"] 3} {callIter a 7 (i % 5)}"
    IO.println s!"{runG1 { h := fun x => x + a * 7, k := i } 5} {runG1 { h := add3 a 1, k := 2 } 9} {runG2 [{ h := add3 a, s }, mkG2 a s] 4} {iter (· + a) 3 1} {iter (add3 1 a) 2 a}"
    IO.println s!"{runG3 [mkG3 i, mkG3 (i + 1), mkG3 (i + 2), mkG3 (2 ^ 70 + i)] ⟨i, 2 ^ 64, 5, 1, i⟩} {runG3 [mkG3 4, { act := fun f => { f with c := f.a + i }, n := 2 }, mkG3 3] ⟨1, i, 3, 2 ^ 65, 0⟩}"
    acc := acc + applyAll [(· + a), fun x => x * x, (mkLam 2).f] 3 + twice (· * 5) a
    acc := acc + useOpt (compose (mkCap s #[4]).f (pick (i % 2 == 0) 9).get!) a
  let r ← IO.mkRef (215 + z)
  IO.println s!"unitArg {← unitArg 7 r} {← unitArg 8 r}"
  return acc

@[expect flags "--runtime" "lean", run, c "^/\\* hpl: mkLam\\._lam_0 \\*/$", c "^/\\* hpl: mkF\\._lam_0 \\*/$", c "^/\\* hpl: mkCap\\._lam_0 \\*/$", c "^/\\* hpl: sortBy\\._lam_0 \\*/$", c "^/\\* hpl: pick\\._lam_0 \\*/$", c "^/\\* hpl: pick\\._lam_1 \\*/$", c "^/\\* hpl: compose\\._lam_0 \\*/$", c "^/\\* hpl: knownCall\\._lam_0 \\*/$", noc "lean_alloc_closure|lean_apply|lean_box" in "^knownCall$" except "^return lean_box_uint64\\(r\\);$", c "lean_uint64_mul\\(x_1, x_0\\)" in "^knownInl$" under "--decl twiceInl --decl knownInl -Z disable=callpat", noc "lean_alloc_closure|lean_apply|l_knownInl___lam__0\\(" in "^knownInl$" under "--decl twiceInl --decl knownInl -Z disable=callpat", c "= l_twice\\(" in "^knownCall$" under "--decl twice --decl knownCall -Z disable=callpat" × 2, herr "^inline\tknownCall\ttwice\tkept\t@\\[noinline\\]" under "--decl twice --decl knownCall -Z disable=callpat --explain", herr "^closure\trunG1\tx_[0-9]+\tmkG1\\._lam_0\tguarded\t" under "--decl sumMap --decl scaleAll --decl tagAll --decl countIf --decl mkLam --decl mkF --decl mkCap --decl runOp --decl runF --decl ops --decl applyAll --decl runOps --decl dropped --decl twice --decl knownCall --decl knownField --decl sortBy --decl viaTable --decl pick --decl compose --decl useOpt --decl mkG1 --decl runG1 --decl mkG2 --decl runG2 --decl iter --decl callIter --decl add3 --decl mkG3 --decl runG3 -Z disable=callpat --explain" × 2, herr "^closure\tList\\.foldl\\._at_\\.runG2\\.spec_0\tx_[0-9]+\tmkG2\\._lam_[01]\tguarded\t" under "--decl sumMap --decl scaleAll --decl tagAll --decl countIf --decl mkLam --decl mkF --decl mkCap --decl runOp --decl runF --decl ops --decl applyAll --decl runOps --decl dropped --decl twice --decl knownCall --decl knownField --decl sortBy --decl viaTable --decl pick --decl compose --decl useOpt --decl mkG1 --decl runG1 --decl mkG2 --decl runG2 --decl iter --decl callIter --decl add3 --decl mkG3 --decl runG3 -Z disable=callpat --explain" × 2, herr "^closure\titer\tx_[0-9]+\tcallIter\\._lam_[01]\tguarded\t" under "--decl sumMap --decl scaleAll --decl tagAll --decl countIf --decl mkLam --decl mkF --decl mkCap --decl runOp --decl runF --decl ops --decl applyAll --decl runOps --decl dropped --decl twice --decl knownCall --decl knownField --decl sortBy --decl viaTable --decl pick --decl compose --decl useOpt --decl mkG1 --decl runG1 --decl mkG2 --decl runG2 --decl iter --decl callIter --decl add3 --decl mkG3 --decl runG3 -Z disable=callpat --explain" × 2, c "lean_closure_fun\\(" in "^runG1\\._hpl$", c "lean_apply_1\\(" in "^runG1\\._hpl$", herr "^closure\t.*\tguarded\t" under "--decl runG1 --decl mkG1 -Z disable=guard --explain" × 0, herr "^closure\trunG1\tx_[0-9]+\t[?]\tflat\tsig=[0-9]+ args=1$" under "--decl runG1 --decl mkG1 -Z disable=guard --explain" × 2, herr "^inline\tList\\.foldl\\._at_\\.runG3\\.spec_0\tmkG3\\._lam_0\tinlined\tsize=(4[1-9]|[5-7][0-9]|80)$" under "--decl sumMap --decl scaleAll --decl tagAll --decl countIf --decl mkLam --decl mkF --decl mkCap --decl runOp --decl runF --decl ops --decl applyAll --decl runOps --decl dropped --decl twice --decl knownCall --decl knownField --decl sortBy --decl viaTable --decl pick --decl compose --decl useOpt --decl mkG1 --decl runG1 --decl mkG2 --decl runG2 --decl iter --decl callIter --decl add3 --decl mkG3 --decl runG3 -Z disable=callpat --explain", out "^leak 0$"]
def main (args : List String) : IO UInt32 := do
  let z := args.length.toUInt64
  IO.println s!"checksum {← workload z}"
  let b ← liveBlocks
  IO.println s!"checksum {← workload z}"
  let c ← liveBlocks
  IO.println s!"leak {(c : Int) - b}"
  return 0
