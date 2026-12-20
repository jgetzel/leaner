@[noinline] def pIncL (l : List UInt64) (k : UInt64) : List UInt64 :=
  match l with
  | [] => []
  | x :: xs => (x + k) :: pIncL xs k

@[noinline] def lentTwice (x : List UInt64) (k : UInt64) : String :=
  let v1 : List UInt64 := (match x with | _ :: _ :: t => t | _ => [])
  let v1d : List UInt64 := v1.tail
  let v2 : List UInt64 := v1.tail.tail
  let v2u : List UInt64 := pIncL v1 k
  let v3 : List UInt64 := v2.drop 2
  let v4 : List UInt64 := pIncL v1d k
  let v5b : List UInt64 := v3.tail
  " ".intercalate [toString v2, toString v4, toString v5b, toString v2u]

inductive Tr where
  | lf
  | nd (l : Tr) (v : UInt64) (r : Tr)
  deriving Inhabited

def Tr.mk : Nat → UInt64 → Tr
  | 0, _ => .lf
  | d + 1, v => .nd (Tr.mk d (2 * v)) v (Tr.mk d (2 * v + 1))
def Tr.sh : Tr → String
  | .lf => "."
  | .nd l v r => s!"({l.sh} {v} {r.sh})"
def Tr.left : Tr → Tr
  | .nd l _ _ => l
  | .lf => .lf
def Tr.right : Tr → Tr
  | .nd _ _ r => r
  | .lf => .lf

@[noinline] def deepTree (x : Tr) (k : UInt64) : String :=
  let v1 := fun (_ : Unit) => x.sh
  let v2 : Tr := (match x with | .nd l _ _ => l | .lf => .lf)
  let v3 : Array Tr := #[v2, v2]
  let v4 : Tr := v2.left.left
  let v4b : Tr := (match v2 with | .nd (.nd l _ _) _ _ => l | _ => .lf)
  let v5 : Tr := v4.left.left
  let v5b : Tr := (match v4 with | .nd (.nd l _ _) _ _ => l | _ => .lf)
  let v6 : Tr := v5.right
  let v6b : Tr := v5.right
  " ".intercalate [v6.sh, v5b.sh, v6b.sh, toString (v3.toList.map fun u => u.sh), v5.sh, v4b.sh, v1 (), v2.sh, v4.sh, toString k]

def main : IO Unit := do
  for n in [0, 1, 2, 4, 7] do
    IO.println (lentTwice ((List.range n).map (·.toUInt64 * 3 + 5)) 16)
  for d in [0, 2, 5, 7] do
    IO.println (deepTree (Tr.mk d 3) 7)
