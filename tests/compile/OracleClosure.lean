import Leaner.Annot.Expect
@[noinline] def incAll (l : List UInt64) : List UInt64 :=
  match l with
  | [] => []
  | x :: xs => (x + 1) :: incAll xs

@[noinline, expect decl,
  c "^static const hpl_cdesc ([A-Za-z0-9_]*) = .*\\(void\\*\\)hpl_l_a4___lam__1___hpl__f1, \\(void\\*\\)l_a4___lam__1___boxed\\};$" "…" "^(x_[0-9]+) = lean_alloc_closure\\(\\(void\\*\\)hpl_ft_[A-Za-z0-9_]*_1, 3, 2\\);$" "^lean_closure_set\\(\\2, 0, \\(lean_object\\*\\)&\\1\\);$",
  oracle "^oracle\tsummary\t.*\tfailures=0\t" "^oracle\tmain\t.*\tstage=facts\tout=a4 \\[20, 30\\] \\[1, 11, 21, 31\\]\\\\nk5 15 7 \\[0, 10, 20\\]\\\\n\t" under "-T oracle-main"]
def a4 (l : List UInt64) : (Unit → List UInt64) × List UInt64 :=
  match l with
  | _ :: _ :: rest => (fun _ => rest, incAll l)
  | _ => (fun _ => [], incAll l)

@[noinline, expect decl,
  oracle "^oracle\tmismatch\t.*\tk5\tpass=unbox\t.*before=\\(ctor 0 \\(fun k5\\._lam_0/2 .*after=\\(ctor 0 \\(fun k5\\._lam_0/2 " under "-T plant=unbox"]
def k5 (l : List UInt64) : (Unit → UInt64) × List UInt64 :=
  (fun _ => match l with
    | _ :: x :: _ => x + 5
    | _ => 7, l)

def mk (n : Nat) : List UInt64 := (List.range n).map (·.toUInt64 * 10)

@[expect run]
def main : IO Unit := do
  let (r, l) := a4 (mk 4)
  IO.println s!"a4 {r ()} {l}"
  let (f, l) := k5 (mk 3); let (g, _) := k5 (mk 1)
  IO.println s!"k5 {f ()} {g ()} {l}"
