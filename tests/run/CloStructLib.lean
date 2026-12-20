structure Ctx where
  me : String
  now : Int
  here : Option String := none

structure Row where
  path : String
  agent : Option String
  since : Option Int

structure Db where
  agents : List Nat := []
  msgs : List String := []
  cursors : List Nat := []
  tasks : List Nat := []
  locks : List Row := []
  conflicts : List Nat := []
  pairkeys : List Nat := []
  metas : List Nat := []
  events : List String := []
  workspaces : List Nat := []
  cis : List Nat := []
  taskNext : Nat := 1
  msgNext : Nat := 1
  eventNext : Nat := 1
  seen : Array Nat := #[]

@[noinline] def lockRow (c : Ctx) (path : String) (n : Nat) (db : Db) : Db × Except String Unit :=
  if db.tasks.contains n then (db, .error s!"{path} held by {c.me}")
  else ({ db with locks := { path, agent := some c.me, since := some c.now } :: db.locks, tasks := n :: db.tasks, seen := db.seen.push n,
                  events := s!"{c.me}@{c.now}:{path}:{c.here.getD ""}" :: db.events }, .ok ())