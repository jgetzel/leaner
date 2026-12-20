inductive LL where
  | nil : LL
  | cons : Nat → Thunk LL → LL

instance : Inhabited LL := ⟨.nil⟩

@[noinline] partial def LL.iterate (f : Nat → Nat) (x : Nat) : LL := .cons x ⟨fun _ => LL.iterate f (f x)⟩

@[noinline] def LL.take : Nat → LL → List Nat
  | 0, _ => []
  | _, .nil => []
  | n + 1, .cons x t => x :: LL.take n t.get

@[noinline] def compute (v : Nat) : Thunk Nat := ⟨fun _ => v * v + 1⟩
@[noinline] def pured (v : Nat) : Thunk Nat := Thunk.pure (v + 3)

def main : IO Unit := do
  IO.println ((LL.iterate (· * 2) 1).take 10)
  IO.println (compute 7).get
  IO.println (pured 4).get
