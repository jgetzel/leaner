import Leaner.Annot.Expect

inductive Step (σ β : Type) where
  | next (s : σ)
  | done (b : β)

variable {m : Type → Type} [Monad m] {σ β : Type}

@[specialize] def down (k : Nat) (s : σ) (step : Nat → σ → m (Step σ β)) (fin : σ → m β) : m β :=
  match k with
  | 0 => fin s
  | k + 1 => do
    match ← step k s with
    | .next s => down k s step fin
    | .done b => pure b

@[inline] def walk (xs : ByteArray) (t a : USize) (f : UInt8 → USize → m USize) : m USize :=
  if t % 3 == 0 then down xs.size a (fun i a => do return .next (← f xs[i]! a)) pure
  else if t % 3 == 1 then down (xs.size / 2) a (fun i a => do return .next (← f xs[2 * i]! a)) pure
  else pure a

@[specialize] def tailWalk (xs : ByteArray) (t a : USize) (f : UInt8 → USize → m USize) : m USize := walk xs t a f

@[specialize] def letWalk (xs : ByteArray) (t a : USize) (f : UInt8 → USize → m USize) (g : USize → m Unit) : m USize := do
  let r ← walk xs t a f
  g r
  return r + 1

@[inline] def seek (xs : ByteArray) (t : USize) (f : UInt8 → m Bool) : m Bool :=
  if t % 2 == 0 then down xs.size () (fun i _ => do return if ← f xs[i]! then .done true else .next ()) fun _ => pure false
  else pure false

@[specialize] def letSeek (xs : ByteArray) (t : USize) (f : UInt8 → m Bool) (g : Bool → m Unit) : m Bool := do
  let b ← seek xs t f
  g b
  return !b

def emit (x : UInt8) (a : USize) : IO USize :=
  if x == 255 then throw (IO.userError "emit") else pure (a + x.toUSize)

def check (r : USize) : IO Unit :=
  if r == 12345 then throw (IO.userError "check") else pure ()

@[noinline, expect decl,
  c "l_down___at___00tailWalk___at___00tailIO_spec__0_spec__0(___hpl_u)?\\(" in "^tailWalk\\._at_\\.tailIO\\.spec_0$",
  noc "lean_alloc_closure|lean_closure_fun|lean_apply_" in "^tailWalk\\._at_\\.tailIO",
  noc "lean_unbox_usize" in "fn:l_tailWalk___at___00tailIO[^ (]*\\(.*size_t "]
def tailIO (xs : ByteArray) (t a : USize) : IO USize := tailWalk xs t a emit

@[noinline, expect decl,
  c "l_down___at___00tailWalk___at___00tailIO_spec__0_spec__0(___hpl_u)?\\(" in "^letWalk\\._at_\\.letIO\\.spec_0$",
  noc "lean_alloc_closure|lean_closure_fun|lean_apply_" in "^letWalk\\._at_\\.letIO",
  noc "lean_unbox_usize" in "fn:l_letWalk___at___00letIO[^ (]*\\(.*size_t "]
def letIO (xs : ByteArray) (t a : USize) : IO USize := letWalk xs t a emit check

def tick : BaseIO Unit := do
  let _ ← IO.monoNanosNow
  pure ()

def stepB (x : UInt8) (a : USize) : BaseIO USize := do
  tick
  return a + x.toUSize

@[noinline, expect decl,
  c "l_down___at___00tailWalk___at___00tailB_spec__0_spec__0\\(" in "^tailWalk\\._at_\\.tailB\\.spec_0$",
  noc "lean_alloc_closure|lean_closure_fun|lean_apply_" in "^tailWalk\\._at_\\.tailB",
  noc "lean_box_usize|lean_unbox_usize" in "fn:l_tailWalk___at___00tailB[^ (]*\\(.*size_t "]
def tailB (xs : ByteArray) (t a : USize) : BaseIO USize := tailWalk xs t a stepB

@[noinline, expect decl,
  c "l_down___at___00tailWalk___at___00tailB_spec__0_spec__0\\(" in "^letWalk\\._at_\\.letB\\.spec_0$",
  noc "lean_alloc_closure|lean_closure_fun|lean_apply_" in "^letWalk\\._at_\\.letB",
  noc "lean_box_usize|lean_unbox_usize" in "fn:l_letWalk___at___00letB[^ (]*\\(.*size_t "]
def letB (xs : ByteArray) (t a : USize) : BaseIO USize := letWalk xs t a stepB fun _ => tick

@[noinline, expect decl,
  noc "lean_alloc_closure|lean_closure_fun|lean_apply_" in "^letSeek\\._at_\\.seekB"]
def seekB (xs : ByteArray) (t : USize) (v : UInt8) : BaseIO Bool := letSeek xs t (fun x => do tick; return x == v) fun _ => tick

@[expect run, out "^68 69$" "^b 68 69 false true$" "^32 33$" "^b 32 33 true true$" "^2 3$" "^b 2 3 false true$"]
def main : IO Unit := do
  let xs := ByteArray.mk ((Array.range 12).map (·.toUInt8))
  for t in [0:3] do
    IO.println s!"{← tailIO xs t.toUSize 2} {← letIO xs t.toUSize 2}"
    IO.println s!"b {← tailB xs t.toUSize 2} {← letB xs t.toUSize 2} {← seekB xs t.toUSize 7} {← seekB xs t.toUSize 40}"
