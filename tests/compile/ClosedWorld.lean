import Leaner.Annot.Expect
@[noinline, expect decl, flags "--runtime" "lean",
  herr " open-closure spawned callee=Task\\.spawn via=runtime sym=lean_task_spawn closures=spawned\\._lam_0" under "--explain",
  herr " open-closure spawned callee=Task\\.get via=runtime sym=lean_task_get_own closures=spawned\\._lam_0" under "--explain",
  herr " open-closure thunked callee=Thunk\\.mk via=runtime sym=lean_mk_thunk closures=thunked\\._lam_0" under "--explain",
  herr " open-closure thunked callee=Thunk\\.get via=runtime sym=lean_thunk_get_own closures=thunked\\._lam_0" under "--explain",
  herr " open-closure traced callee=dbgTrace via=runtime sym=lean_dbg_trace closures=traced\\._lam_0" under "--explain",
  herr " open-[a-z]* sorted" under "--explain" × 0,
  herr " open-call rolled[^ ]* callee=IO\\.stdGenRef class=importer how=const sym=l_IO_stdGenRef" under "--explain",
  herr " open-init tests\\.compile\\.ClosedWorld init=runtime_initialize_Init_Data_Random module=Init_Data_Random" under "--explain",
  herr " open-call [^ ]+ callee=Nat\\.digitChar class=importer how=call sym=l_Nat_digitChar " under "--explain",
  herr " open-init tests\\.compile\\.ClosedWorld init=runtime_initialize_Init_Data_Repr module=Init_Data_Repr" under "--explain",
  c " = l_Nat_digitChar\\(x_[0-9]+\\);$",
  herr "^closed n=7 call=1 closure=5 conv=0 init=1$" under "--explain --closed" fails,
  herr " open-[a-z]* (pure|pick) " under "--explain" × 0,
  herr " open-[a-z]* pick| open-init .*Init_Data_Repr" under "--explain --closed" × 0 fails,
  herr "^leaner: --closed: closed n=7 call=1 closure=5 conv=0 init=1: 7 edge\\(s\\)" under "--explain --closed" fails,
  herr " open-closure spawned callee=Task\\.spawn " under "--explain --closed" fails,
  herr "^closed n=0 call=0 closure=0 conv=0 init=0$" of "tests/compile/ClosedWorldPure.lean" under "--decl squares --runtime lean --explain",
  noc "runtime_initialize_Init_Data_Repr\\(" of "tests/compile/ClosedWorldPure.lean" under "--decl squares --runtime lean",
  herr "^closed n=0 call=0 closure=0 conv=0 init=0$" of "tests/compile/ClosedWorldPure.lean" under "--decl squares --explain --runtime leaner"]
def spawned (k : Nat) : Nat := (Task.spawn fun _ => k * 3).get
@[noinline, expect decl] def thunked (k : Nat) : Nat := (Thunk.mk fun _ => k + 7).get
@[noinline, expect decl] def traced (k : Nat) : Nat := dbgTrace "traced" fun _ => k + 1

@[noinline, expect decl] def sorted (k : Nat) (xs : List Nat) : List Nat := xs.mergeSort fun a b => a % k ≤ b % k

structure P where
  a : Float
  b : Float
  deriving Inhabited

@[noinline, expect decl] def pick (xs : Array P) (i : Nat) : Float := xs[i]!.a + xs[i]!.b

@[noinline, expect decl] def rolled (k : Nat) : IO Nat := IO.rand 0 k

@[noinline, expect decl] def pure (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do s := s + i * i
  return s

@[expect run]
def main : IO Unit := do
  IO.println s!"{spawned 5} {thunked 5} {traced 5} {sorted 4 [9, 2, 7, 4, 13]} {pure 10} {pick #[⟨1.5, 2.0⟩] 0}"
  IO.println s!"{pick #[] 3} {← rolled 0}"
