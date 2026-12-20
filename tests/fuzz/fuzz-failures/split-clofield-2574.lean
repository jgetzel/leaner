@[noinline] def pRun (p : (UInt64 → UInt64) × List UInt64) (st : UInt64 × Array UInt64) (x : UInt64) : UInt64 × Array UInt64 :=
  (st.1 + p.1 x + p.2.length.toUInt64, st.2.push (p.1 x))
@[noinline] def bRun (p : (UInt64 → UInt64) × Bool) (st : UInt64 × Array UInt64) (x : UInt64) : UInt64 × Array UInt64 :=
  (if p.2 then st.1 + p.1 x else st.1, st.2.push (p.1 (x + 1)))

inductive Reader where
  | plain (f : UInt64 → UInt64) (ns : List UInt64)
  | extra (f : UInt64 → UInt64) (ns : List UInt64) (r : Reader)

@[noinline] def inspect (r : Reader) (xs : Array α) (n : UInt64) : UInt64 := match r with
  | .plain f ns => f n + ns.length.toUInt64 + xs.size.toUInt64
  | .extra f ns _ => f (n + 1) + ns.length.toUInt64 + xs.size.toUInt64

@[noinline] def inspectOne (n : UInt64) : UInt64 :=
  inspect (.plain (· + n) [n]) #[n] n
-- user
import FuzzLib
@[noinline] def go (k : UInt64) : UInt64 × Array UInt64 :=
  let p : (UInt64 → UInt64) × List UInt64 := (fun x => x * k + 1, [k, 2 * k])
  let a := pRun p (k, #[k]) k
  let b := pRun p a (k + 3)
  (b.1 + p.2.length.toUInt64, b.2)
@[noinline] def goB (k : UInt64) : UInt64 × Array UInt64 :=
  let p : (UInt64 → UInt64) × Bool := (fun x => x + k, k % 2 == 0)
  let a := bRun p (k, #[]) k
  bRun p a (k + 5)
@[noinline] def goReader (n : UInt64) : UInt64 :=
  let r := Reader.plain (· + n) [n]
  inspect r #[n] n + inspect r #[n + 1] n
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  IO.println s!"go: {go (z + 7)} {go (z + 8)} goB: {goB (z + 2)} {goB (z + 3)}"
  IO.println (goReader (z + 5))
