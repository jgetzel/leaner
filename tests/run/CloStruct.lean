import tests.run.CloStructLib

instance : Inhabited Db := ⟨{}⟩

@[noinline] def runAll (fs : Array (Nat → Db → Db × Except String Unit)) (ns : List Nat) (db : Db) : Db × Nat :=
  ns.foldl (fun (db, k) n => match fs[n % fs.size]! n db with
    | (db, .ok ()) => (db, k + 1)
    | (db, .error _) => (db, k)) (db, 0)

def run (args : List String) : IO Unit := do
  let k := args.length + 3
  let c : Ctx := { me := "a", now := k, here := if k > 3 then some "h" else none }
  let (db, ok) := runAll #[lockRow c "p", lockRow c "r"] [1, 2, 1, k, 2, k + 1] {}
  IO.println s!"{ok} {db.tasks} {db.events} {db.locks.length} {db.seen}"