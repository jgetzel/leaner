import Std.Data.HashMap
import Std.Data.TreeSet

def has (v : Array UInt32) (x : UInt32) : Bool := v.contains x

def without (v ex : Array UInt32) : Array UInt32 := v.filter (!has ex ·)

def within (v inc : Array UInt32) : Array UInt32 := v.filter (has inc ·)

def receive (done pending applied : Array UInt32) : Array UInt32 × Array UInt32 :=
  (without pending done, applied ++ within pending done)

def lacked (incs : Array (Array UInt32)) (x : UInt32) : Bool := incs.any (!has · x)

def hasFirst (inc v : Array UInt32) (n : Nat) : Bool := (v.extract 0 n).all (has inc ·)

def prune (applied : Array UInt32) (incs : Array (Array UInt32)) : Array UInt32 × Array Bool :=
  let needed := applied.filter (lacked incs ·)
  let old := needed.size - 100
  (needed.extract old needed.size, incs.map (hasFirst · needed old))

def pathOf (url : String) : List String :=
  (((url.splitOn "?").headD "").splitOn "/").filter (· ≠ "")

def carried (url : String) : Bool :=
  let path := pathOf url
  path.head? == some "api" && path.drop 1 != ["changes"]

def tables : Array String := #["foods", "entries", "weights", "days", "workouts", "sets", "programs", "targets"]
def people : Nat := 16

def below (n : UInt64) : StateM UInt64 UInt64 :=
  modifyGet fun (s : UInt64) =>
    let s := s * 6364136223846793005 + 1442695040888963407
    ((s >>> 33) % n, s)

inductive Op | insert | update
  deriving BEq, Inhabited

structure Change where
  id : Int
  tbl : String
  key : String
  op : Op
  deriving Inhabited

structure Server where
  log : Array Change := #[]
  applied : Std.HashMap String Int := {}
  rows : Std.HashMap String Nat := {}
  inbox : Array String := #[]
  deriving Inhabited

structure Pull where
  since : Int
  pending : Array String
  fresh : Array String
  watch : Array String

structure Answer where
  url : String
  status : Nat
  hash : UInt64

structure Changes where
  applied : Array String
  seqs : Array Int
  cursor : Int
  answers : Array Answer

def fnv1a (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def tableOf (url : String) : String := (pathOf url)[1]?.getD ""

def partitionPoint [Inhabited α] (xs : Array α) (p : α → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := xs.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if p xs[mid]! then lo := mid + 1 else hi := mid
  return lo

def Server.append (s : Server) (next : Int) (tbl key : String) (op : Op) : Server :=
  { s with log := s.log.push { id := next, tbl, key, op } }

def Server.applyInbox (s : Server) (next : Int) : StateM UInt64 (Server × Int) := do
  let mut s := s
  let mut next := next
  let inbox := s.inbox
  s := { s with inbox := #[] }
  for w in inbox do
    let tbl := tables[(← below 8).toNat]!
    let n := s.rows.getD tbl 0
    let op := if (← below 2) == 0 || n == 0 then Op.insert else Op.update
    let row ← if op == .insert then pure n else do pure (← below n.toUInt64).toNat
    next := next + 1
    s := s.append next tbl s!"\{\"id\":{row}}" op
    if op == .insert then s := { s with rows := s.rows.insert tbl (n + 1) }
    next := next + 1
    s := s.append next "applied_writes" s!"\{\"id\":\"{w}\"}" .insert
    s := { s with applied := s.applied.insert w next }
  return (s, next)

def Server.body (s : Server) (url : String) (cursor : Int) : String :=
  let tbl := tableOf url
  let rows := s.rows.getD tbl 0
  let keys := (s.log.extract (s.log.size - 8) s.log.size).foldl
    (fun n c => if c.tbl == tbl then n + c.key.length else n) 0
  s!"\{\"url\":\"{url}\",\"rows\":{rows},\"keys\":{keys},\"cursor\":{cursor}}"

def Server.changes (s : Server) (p : Pull) (had : Std.HashMap String UInt64) : Changes :=
  let cursor := (s.log.back?.map (·.id)).getD 0
  let applied := (p.pending.filterMap fun w => (s.applied[w]?).map (·, w)).qsort (fun a b => a.1 < b.1)
  let from_ := partitionPoint s.log (·.id ≤ p.since)
  let changed := ((s.log.extract from_ s.log.size).foldl (fun t c => t.insert c.tbl) (∅ : Std.TreeSet String compare)).toArray
  let due (w : String) : Option String :=
    match w.splitOn " " with
    | [ts, u] => if (ts.splitOn ",").any (changed.contains ·) then some u else none
    | _ => some w
  let asked := if changed.isEmpty then p.fresh else p.fresh ++ p.watch.filterMap due
  let answers := asked.map fun url =>
    if !carried url then { url, status := 400, hash := 0 }
    else
      let hash := fnv1a (s.body url cursor)
      { url, status := if had[url]? == some hash then 304 else 200, hash }
  { applied := applied.map (·.2), seqs := applied.map (·.1), cursor, answers }

structure Kept where
  url : String
  hash : UInt64
  inc : Array UInt32
  deriving Inhabited

structure Device where
  names : Array String := #[]
  ids : Std.HashMap String UInt32 := {}
  pending : Array UInt32 := #[]
  applied : Array UInt32 := #[]
  cursor : Option Int := none
  kept : Array Kept := #[]
  deriving Inhabited

def hex (n : UInt64) (w : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n.toNat)
  "".pushn '0' (w - s.length) ++ s

def uuid : StateM UInt64 String := do
  let a ← below ((1 : UInt64) <<< 32)
  let b ← below ((1 : UInt64) <<< 16)
  let c ← below ((1 : UInt64) <<< 12)
  let d ← below ((1 : UInt64) <<< 14)
  let e ← below ((1 : UInt64) <<< 48)
  return s!"{hex a 8}-{hex b 4}-4{hex c 3}-{hex (0x8000 ||| d) 4}-{hex e 12}"

def url : StateM UInt64 String := do
  if (← below 50) == 0 then return "/api/changes"
  return s!"/api/{tables[(← below 8).toNat]!}?from={← below 4}"

structure Totals where
  writes : Nat := 0
  pulls : Nat := 0
  applied : Nat := 0
  seqs : Int := 0
  ok : Nat := 0
  unchanged : Nat := 0
  refused : Nat := 0
  hashes : UInt64 := 0
  cursors : Int := 0

def run (n : Nat) : StateM UInt64 String := do
  let mut next : Int := 0
  let mut servers : Array Server := Array.replicate people {}
  let mut devices : Array Device := Array.replicate people {}
  let mut t : Totals := {}
  for _ in [0:n] do
    let u := (← below people.toUInt64).toNat
    let mut s := servers[u]!
    let mut d := devices[u]!
    let k ← below 10
    if k ≤ 3 then
      let w ← uuid
      let id := d.names.size.toUInt32
      d := { d with names := d.names.push w, ids := d.ids.insert w id, pending := d.pending.push id }
      s := { s with inbox := s.inbox.push w }
      t := { t with writes := t.writes + 1 }
    else if k ≤ 5 then
      let (s', next') ← s.applyInbox next
      s := s'
      next := next'
    else
      let mut fresh := #[]
      if d.kept.isEmpty then fresh := #[← url]
      else if (← below 4) == 0 then fresh := #[← url]
      let watch := d.kept.map fun k =>
        let extra := if k.url.length % 3 == 0 then ",foods" else ""
        s!"{tableOf k.url}{extra} {k.url}"
      let had : Std.HashMap String UInt64 := d.kept.foldl (fun m k => m.insert k.url k.hash) {}
      let p : Pull := { since := d.cursor.getD 0, pending := d.pending.map (d.names[·.toNat]!), fresh, watch }
      let c := s.changes p had
      t := { t with pulls := t.pulls + 1, applied := t.applied + c.applied.size,
                    seqs := t.seqs + c.seqs.foldl (· + ·) 0, cursors := t.cursors + c.cursor }
      let done := c.applied.map (d.ids[·]!)
      let (pending, applied) := receive done d.pending d.applied
      d := { d with pending, applied }
      for a in c.answers do
        t := { t with hashes := t.hashes + a.hash }
        if a.status == 200 then
          t := { t with ok := t.ok + 1 }
          let inc := d.applied
          match d.kept.findIdx? (·.url == a.url) with
          | some i => d := { d with kept := d.kept.modify i fun k => { k with hash := a.hash, inc } }
          | none => d := { d with kept := d.kept.push { url := a.url, hash := a.hash, inc } }
        else if a.status == 304 then t := { t with unchanged := t.unchanged + 1 }
        else t := { t with refused := t.refused + 1 }
      let (newest, keep) := prune d.applied (d.kept.map (·.inc))
      d := { d with applied := newest, kept := (d.kept.zip keep).filterMap fun (k, b) => if b then some k else none,
                    cursor := some c.cursor }
    servers := servers.set! u s
    devices := devices.set! u d
  let pending := devices.foldl (fun n d => n + d.pending.size) 0
  let kept := devices.foldl (fun n d => n + d.kept.size) 0
  let log := servers.foldl (fun n s => n + s.log.size) 0
  return s!"steps={n} writes={t.writes} pulls={t.pulls} applied={t.applied} seqs={t.seqs} ok={t.ok} unchanged={t.unchanged} refused={t.refused} hashes={t.hashes} cursors={t.cursors} pending={pending} kept={kept} log={log}"

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  IO.println ((run n).run' 7)
