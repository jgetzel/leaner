import Leaner.Annot.Expect
structure Msg where
  id : Nat
  ts : Option Int := none
  frm : Option String := none
  dest : Option String := none
  body : Option String := none
  urgent : Option Int := some 0
  kind : Option String := none
  deriving DecidableEq, Repr, Inhabited

@[expect emitted] def wakes {m : Type → Type} [Monad m] (rows : List Msg) (cold : m Bool) : m (Option (List Msg × Bool)) := do
  let urg (r : Msg) : Bool := r.urgent.getD 0 != 0
  let wake := rows.filter fun r => r.kind != some "notice" || urg r
  let urgent := wake.any urg
  if wake.isEmpty then return none
  if urgent || !(← cold) then return some (wake, urgent)
  return none

structure Cursor where
  agent : String
  last_msg_id : Option Nat := none

structure Db where
  msgs : List Msg := []
  cursors : List Cursor := []

def cursorOf (db : Db) (name : String) : Int :=
  match db.cursors.find? (·.agent == name) with
  | some c => (c.last_msg_id.getD 0 : Nat)
  | none => 0

def unread (db : Db) (name : String) : List Msg :=
  let from_ := cursorOf db name
  (db.msgs.filter fun r => (r.id : Int) > from_ && (r.frm.any (· != name)) &&
    (r.dest == some name || r.dest == some "@all")).mergeSort (·.id ≤ ·.id)

def take (name : String) (pick : List Msg → List Msg := id) (db : Db) : Db × List Msg × List Msg :=
  let rows := unread db name
  let fit := pick rows
  match fit.getLast? with
  | none => (db, rows, fit)
  | some l =>
    let db := if db.cursors.any (·.agent == name) then
        { db with cursors := db.cursors.map fun c => if c.agent = name then { c with last_msg_id := some l.id } else c }
      else { db with cursors := db.cursors ++ [{ agent := name, last_msg_id := some l.id }] }
    (db, rows, fit)

@[expect run]
def main (args : List String) : IO UInt32 := do
  let n := args.length + 20
  let rows : List Msg := (List.range n).map fun i =>
    { id := i, kind := if i % 3 == 0 then some "notice" else none, urgent := some (if i % 7 == 0 then 1 else 0) }
  let a ← wakes rows (pure (n % 2 == 0))
  let b := Id.run (wakes rows (pure true))
  let c := Id.run (wakes ([] : List Msg) (pure true))
  let d := Id.run (wakes [{ id := 3, kind := some "notice" }] (pure false))
  IO.println s!"{(take "a" (pick := fun r => r.take 2) { msgs := rows.reverse }).2.1.map (·.id)} {a.map (·.2)} {b.map (fun p => (p.1.length, p.2))} {c.map (·.2)} {d.map (·.2)}"
  return 0
