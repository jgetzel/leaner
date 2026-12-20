structure HFn where
  f : UInt64 → UInt64
  s : String
@[noinline] def hMkFn2 (a : UInt64) (s : String) : HFn := if a % 2 == 0 then ⟨fun x => x + a, s⟩ else ⟨fun x => x ^^^ (a + s.length.toUInt64), s⟩
instance : Inhabited HFn := ⟨⟨id, ""⟩⟩
def hFnTab : Array HFn := #[⟨(· + 7), "t"⟩, ⟨fun x => x * 3 + 1, "uu"⟩]
@[noinline] def hRun (h : HFn) (x : UInt64) (xs : Array α) : UInt64 := h.f (h.f x) + h.s.utf8ByteSize.toUInt64 + xs.size.toUInt64
structure AP where
  a : Array UInt64
  s : String
instance : Inhabited AP := ⟨⟨#[], ""⟩⟩
def apTab : Array AP := #[⟨#[1, 2], "x"⟩]
@[noinline] def apBump (p : AP) (i : Nat) (xs : Array α) : UInt64 := let b := (p.a.set! i (p.a[i]! + 5)).push 9; b.foldl (· + ·) 0 + p.s.length.toUInt64 + xs.size.toUInt64
structure M3 where
  t : Array UInt64
  n : Nat
  w : UInt64
instance : Inhabited M3 := ⟨⟨#[], 0, 0⟩⟩
def m3Tab : Array M3 := #[⟨#[3], 1, 2⟩]
@[noinline] def m3Bump (m : M3) (i : Nat) (xs : Array α) : UInt64 := let b := (m.t.set! i (m.t[i]! * 7)).push m.w; b.foldl (· + ·) 0 + m.n.toUInt64 + xs.size.toUInt64
@[noinline] def apBump._redArg._hpl_r (p : AP) (i : Nat) (xs : Array UInt64) : UInt64 := let b := (p.a.set! i (p.a[i]! * 3)).push 4; b.foldl (· + ·) 0 * 1000 + p.s.length.toUInt64 + xs.size.toUInt64
@[noinline] def bumpOne (n : UInt64) : UInt64 :=
  hRun (hMkFn2 n "same") n #[n] + apBump ⟨#[n], "x"⟩ 0 #[n] + m3Bump ⟨#[n], 1, n⟩ 0 #[n]
-- user
import FuzzLib
set_option linter.unusedVariables false
@[noinline] def go (k : UInt64) (a : Array UInt64) : UInt64 := hRun (hMkFn2 k "q\"\\\n??/") (hFnTab[k.toNat % 2]!.f k) a
@[noinline] def goA (k : UInt64) (a : Array UInt64) : UInt64 :=
  let arr := #[k, k + 1]; apBump ⟨arr, "y"⟩ 0 arr + (apTab[k.toNat % 1]!).a.size.toUInt64 + arr.foldl (· + ·) 0
@[noinline] def goM (k : UInt64) (a : Array UInt64) : UInt64 :=
  let arr := #[k, k * 2]; m3Bump ⟨arr, 4, k⟩ 1 arr + (m3Tab[k.toNat % 1]!).t.size.toUInt64 + arr.foldl (· + ·) 0
@[noinline] def goR (k : UInt64) (a : Array UInt64) : UInt64 :=
  let arr := #[k, k + 2]; apBump._redArg._hpl_r ⟨arr, "zz"⟩ 1 arr + arr.foldl (· + ·) 0
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  IO.println s!"go: {go (z + 7) #[z]} {go (z + 8) #[]}"
  IO.println s!"goA: {goA (z + 7) #[z]} goM: {goM (z + 3) #[]}"
  IO.println s!"goR: {goR (z + 5) #[]} goA: {goA (z + 9) #[]}"
