def P : Nat := 1000000007

inductive Doc where
  | text (s : String)
  | line
  | nest (n : Nat) (d : Doc)
  | cat (a b : Doc)
  | group (d : Doc)

class Pretty (α : Type) where
  pretty : α → Doc

instance : Pretty Nat := ⟨fun n => .text (toString n)⟩
instance : Pretty Bool := ⟨fun b => .text (if b then "yes" else "no")⟩
instance [Pretty α] [Pretty β] : Pretty (α × β) :=
  ⟨fun (a, b) => .group (.cat (.text "<") (.cat (.nest 1 (.cat (Pretty.pretty a) (.cat (.text ",") (.cat .line (Pretty.pretty b))))) (.text ">")))⟩
instance [Pretty α] : Pretty (List α) :=
  ⟨fun xs =>
    let rec items : List α → Doc
      | [] => .text ""
      | [x] => Pretty.pretty x
      | x :: rest => .cat (Pretty.pretty x) (.cat (.text ",") (.cat .line (items rest)))
    .group (.cat (.text "[") (.cat (.nest 1 (items xs)) (.text "]")))⟩

inductive T where
  | leaf (xs : List (Nat × Bool))
  | bin (a b : T) (flag : Bool)

def prettyT : T → Doc
  | .leaf xs => .group (.cat (.text "leaf") (.nest 2 (.cat .line (Pretty.pretty xs))))
  | .bin a b f =>
    .group (.cat (.text "(") (.cat (.nest 1 (.cat (prettyT a) (.cat .line (prettyT b)))) (.cat (.text (if f then " +)" else " -)")) .line)))

instance : Pretty T := ⟨prettyT⟩

def build : Nat → Nat → T
  | 0, seed => .leaf ((List.range (seed % 4 + 1)).map fun i => (seed + i, (seed + i) % 2 == 0))
  | d + 1, seed => .bin (build d (seed * 3 + 1)) (build d (seed * 5 + 2)) (seed % 2 == 0)

def flatW : Doc → Nat
  | .text s => s.length
  | .line => 1
  | .nest _ d => flatW d
  | .cat a b => flatW a + flatW b
  | .group d => flatW d

structure St where
  col : Nat
  hash : Nat
  chars : Nat

abbrev R := ReaderT Nat (StateM St)

def emit (c : Char) : R Unit :=
  modify fun s => { s with hash := (s.hash * 131 + c.toNat) % P, chars := s.chars + 1, col := if c == '\n' then 0 else s.col + 1 }

def go (ind : Nat) (flat : Bool) : Doc → R Unit
  | .text s => s.toList.forM emit
  | .line => do
    if flat then emit ' '
    else
      emit '\n'
      for _ in [0:ind] do emit ' '
  | .nest n d => go (ind + n) flat d
  | .cat a b => do go ind flat a; go ind flat b
  | .group d => do
    let w ← read
    let s ← get
    go ind (flat || s.col + flatW d ≤ w) d

def main (args : List String) : IO UInt32 := do
  let depth := (args.head?.bind String.toNat?).getD 8
  let doc := Pretty.pretty (build depth 1)
  let ((), s) := ((go 0 false doc).run 60).run { col := 0, hash := 0, chars := 0 }
  IO.println s!"{s.hash} {s.chars}"
  return 0
