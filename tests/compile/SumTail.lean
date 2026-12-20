import Leaner.Annot.Expect
mutual
@[noinline, expect decl] partial def ev (n : UInt64) (acc : UInt64) : Option UInt64 :=
  if n == 0 then some acc else if acc == 7777777777 then none else od (n - 1) (acc + 1)
@[noinline, expect decl] partial def od (n : UInt64) (acc : UInt64) : Option UInt64 :=
  if n == 0 then some (acc + 1) else ev (n - 1) (acc + 2)
end

mutual
@[noinline, expect decl] partial def exA (n : UInt64) (s : UInt64) : Except String (UInt64 × UInt64) :=
  if n == 0 then .ok (s, n) else if s == 7777777777 then .error "bad" else exB (n - 1) (s + 3)
@[noinline, expect decl] partial def exB (n : UInt64) (s : UInt64) : Except String (UInt64 × UInt64) :=
  if n == 0 then .ok (s, 1) else exA (n - 1) (s + 5)
end

mutual
@[noinline, expect decl] partial def exC (n : UInt64) (s : UInt64) : Except String (UInt64 × UInt64 × UInt64 × UInt64) :=
  if n == 0 then .ok (s, n, s + 1, s + 2) else if s == 7777777777 then .error "bad" else exD (n - 1) (s + 3)
@[noinline, expect decl] partial def exD (n : UInt64) (s : UInt64) : Except String (UInt64 × UInt64 × UInt64 × UInt64) :=
  if n == 0 then .ok (s, 1, s, s) else exC (n - 1) (s + 5)
end

@[expect run, exec args "1000000" stack 256,
  c "hpl_v[0-9]* hpl_l_od"]
def main (args : List String) : IO Unit := do
  let n := (args.headD "1000000").toNat!.toUInt64
  IO.println (ev n 0)
  IO.println (od n 0)
  match exA n 0 with
  | .ok (a, b) => IO.println s!"ok {a} {b}"
  | .error e => IO.println e
  match exC n 0 with
  | .ok (a, b, c, d) => IO.println s!"ok {a} {b} {c} {d}"
  | .error e => IO.println e
