structure Flags where
  bits : Array UInt8
  rev : UInt64

structure Env where
  flags : Flags
  row : UInt64

structure Expr where
  limit : UInt64
  shift : UInt64

abbrev Pred := Env → Except String Bool

structure Rule where
  values : Array Expr
  rest : Array Expr
  split : Bool

structure Run where
  test : Pred

@[noinline] def revision (xs : List Flags) : UInt64 := xs.foldl (fun r f => r + f.rev) 0

@[noinline] def evaluate (x : Expr) (e : Env) : Except String Bool :=
  if e.row == 0 then .error "zero" else .ok (e.row + x.shift + revision [e.flags] < x.limit)

def compileConds (values : Array Expr) : Pred :=
  let ps := values.map (fun x => fun e => evaluate x e)
  fun e => ps.allM (· e)

@[noinline] def prepare (rules : Array Rule) : Array Run :=
  rules.map fun r => {test := if r.split then compileConds r.rest else compileConds r.values}

@[noinline] def scan (e : Env) (r : Run) (n : Nat) : Except String Nat := do
  let mut count := 0
  for i in [1:n + 1] do
    if ← r.test {e with row := i.toUInt64 + revision [e.flags]} then
      count := count + 1
  return count

def compileReads (values : Array Expr) : Pred :=
  let ps : Array Pred := values.map fun x e =>
    let idx := (e.row + x.shift).toNat % e.flags.bits.size
    .ok (e.flags.bits.getD idx 0 == x.limit.toUInt8)
  fun e => ps.allM (· e)

@[noinline] def prepareReads (rules : Array Rule) : Array Run :=
  rules.map fun r => {test := if r.split then compileReads r.rest else compileReads r.values}

@[noinline] def flatScan (e : Env) (r : Run) (n : Nat) : Except String Nat := do
  let mut count := 0
  for i in [0:n] do
    if ← r.test {e with row := i.toUInt64} then count := count + 1
  return count
