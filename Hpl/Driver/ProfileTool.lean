module

public import Hpl.Base.Io
import Hpl.Front.Prim
import Hpl.Driver.Miss
import Gear.Dedup
open Gear (dedup)

public section

open Lean

namespace Hpl.ProfileTool

private structure Row where
  site : String
  fn : String
  pos : String
  kind : String
  event : String
  count : Nat
  bytes : Nat

private def Row.key (r : Row) : String := r.site ++ " " ++ r.event

private def Row.json (r : Row) : Json :=
  Json.mkObj [("record", "profile"), ("site", r.site), ("fn", r.fn), ("pos", r.pos), ("kind", r.kind),
    ("event", r.event), ("count", r.count), ("bytes", r.bytes)]

private def parseLine (l : String) : Except String (Option Row) := do
  let j ← Json.parse l
  unless (j.getObjValAs? String "record").toOption == some "profile" do return none
  let site ← j.getObjValAs? String "site"
  let fn ← j.getObjValAs? String "fn"
  let pos ← j.getObjValAs? String "pos"
  let kind ← j.getObjValAs? String "kind"
  let event ← j.getObjValAs? String "event"
  let count ← j.getObjValAs? Nat "count"
  let bytes ← j.getObjValAs? Nat "bytes"
  return some { site, fn, pos, kind, event, count, bytes }

private def load (io : Hpl.Io.Ctx) (path : String) : IO (Array Row) := do
  let txt ← try io.readFile path catch _ =>
    throw <| .userError s!"leaner: cannot read {path}; run a binary built with `leaner --profile` with HPL_PROFILE={path} first"
  let mut rows := #[]
  for (l, i) in (txt.splitOn "\n").zip (List.range (txt.splitOn "\n").length) do
    if l.all Char.isWhitespace then continue
    match parseLine l with
    | .ok (some r) => rows := rows.push r
    | .ok none => pure ()
    | .error e => throw <| .userError s!"leaner: {path}:{i+1}: not a profile line ({e}); expected the JSON lines written by a `leaner --profile` binary"
  return rows

private def text (tag : String) (r : Row) : String :=
  s!"{r.pos} {tag} {r.site} {r.kind} {r.event} count={r.count} bytes={r.bytes}"

def top (io : Hpl.Io.Ctx) (path : String) (n : Nat) (json : Bool) : IO UInt32 := do
  let rows := (← load io path).toList.zip (List.range (← load io path).size)
  let sorted := rows.toArray.qsort fun (a, i) (b, j) =>
    a.count > b.count || (a.count == b.count && (a.bytes > b.bytes || (a.bytes == b.bytes && i < j)))
  for (r, _) in sorted.toList.take n do
    IO.println (if json then r.json.compress else text "top" r)
  return 0

def diff (io : Hpl.Io.Ctx) (a b : String) (json : Bool) : IO UInt32 := do
  let ra ← load io a
  let rb ← load io b
  let keys := dedup (ra.map (·.key) ++ rb.map (·.key)).toList
  let find (rs : Array Row) (k : String) := rs.find? (·.key == k)
  let mut changed := 0
  for k in keys do
    let x := find ra k
    let y := find rb k
    let some ref := y.orElse fun _ => x | continue
    let (ca, ba) := x.map (fun r => (r.count, r.bytes)) |>.getD (0, 0)
    let (cb, bb) := y.map (fun r => (r.count, r.bytes)) |>.getD (0, 0)
    if ca == cb && ba == bb then continue
    changed := changed + 1
    IO.println <|
      if json then (Json.mkObj [("record", "diff"), ("site", ref.site), ("fn", ref.fn), ("pos", ref.pos), ("kind", ref.kind),
          ("event", ref.event), ("count_a", ca), ("count_b", cb), ("bytes_a", ba), ("bytes_b", bb)]).compress
      else s!"{ref.pos} diff {ref.site} {ref.kind} {ref.event} count={ca}->{cb} bytes={ba}->{bb}"
  return if changed == 0 then 0 else 1

def traceExport (io : Hpl.Io.Ctx) (path : String) : IO UInt32 := do
  let txt ← try io.readFile path catch _ =>
    throw <| .userError s!"leaner: cannot read {path}; run a binary built with `leaner --trace` with HPL_TRACE={path} first"
  let mut evs : Array (Nat × Json) := #[]
  for (l, i) in (txt.splitOn "\n").zip (List.range (txt.splitOn "\n").length) do
    if l.all Char.isWhitespace then continue
    let bad (e : String) : IO Unit := throw <| IO.userError s!"leaner: {path}:{i+1}: not a trace line ({e}); expected the JSON lines written by a `leaner --trace` binary"
    let .ok j := Json.parse l | bad "not JSON"; return 1
    unless (j.getObjValAs? String "record").toOption == some "trace" do continue
    let r : Except String Json := do
      let ts ← j.getObjValAs? Nat "ts_ns"
      let tid ← j.getObjValAs? Nat "thread"
      let ev ← j.getObjValAs? String "event"
      let site ← j.getObjValAs? String "site"
      let kind ← j.getObjValAs? String "kind"
      let pos ← j.getObjValAs? String "pos"
      let bytes ← j.getObjValAs? Nat "bytes"
      let fn ← j.getObjValAs? String "fn"
      let base := [("pid", Json.num 1), ("tid", Json.num tid), ("ts", Json.num (JsonNumber.mk ts 3)), ("cat", Json.str kind)]
      return Json.mkObj <|
        if kind == "fn" then base ++ [("ph", Json.str (if ev == "enter" then "B" else "E")), ("name", Json.str fn)]
        else base ++ [("ph", Json.str "i"), ("s", Json.str "t"), ("name", Json.str s!"{ev} {site}"),
          ("args", Json.mkObj [("site", site), ("event", ev), ("pos", pos), ("bytes", bytes)])]
    match r with
    | .ok e => evs := evs.push ((j.getObjValAs? Nat "ts_ns").toOption.getD 0, e)
    | .error e => bad e; return 1
  let sorted := evs.qsort fun a b => a.1 < b.1
  IO.println "{\"displayTimeUnit\":\"ns\",\"traceEvents\":["
  IO.println (Json.mkObj [("ph", "M"), ("name", "process_name"), ("pid", Json.num 1), ("args", Json.mkObj [("name", "leaner --trace")])]).compress
  for (_, e) in sorted do IO.println ("," ++ e.compress)
  IO.println "]}"
  return 0

private structure Group where
  pos : String
  name : String
  allocs : Nat := 0
  bytes : Nat := 0
  copies : Nat := 0
  conv : Nat := 0
  reuse : Nat := 0
  worst : String := "-"
  worstW : Nat := 0
  iter : Bool := false
  miss : Option (Nat × Miss.Reason × String) := none

private def srcName (n : String) : String :=
  let cut (n : String) (m : String) := match n.splitOn m with | a :: _ :: _ => a | _ => n
  cut (cut n "._hpl") ("." ++ Hpl.Prim.specTag)

private def str? (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

private def callee (detail : String) : String :=
  match detail.splitOn "argument of `" with
  | _ :: r :: _ => (r.splitOn "`").head!
  | _ => "-"

def cliffs (io : Hpl.Io.Ctx) (report : String) (profile : Option String) (n : Option Nat) (json : Bool) : IO UInt32 := do
  let txt ← try io.readFile report catch _ =>
    throw <| .userError s!"leaner: cannot read {report}; write it with `leaner FILE.lean --report --json > {report}`"
  let mut recs : Array Json := #[]
  for (l, i) in (txt.splitOn "\n").zip (List.range (txt.splitOn "\n").length) do
    if l.all Char.isWhitespace then continue
    match Json.parse l with
    | .ok j => recs := recs.push j
    | .error e => throw <| .userError s!"leaner: {report}:{i+1}: not JSON ({e}); expected the output of `leaner FILE.lean --report --json`"
  unless recs.any (str? · "record" == "site") || recs.any (str? · "record" == "fn") do
    throw <| .userError s!"leaner: {report}: no `site` or `fn` record; expected the output of `leaner FILE.lean --report --json`"
  let mut groups : Std.HashMap String Group := {}
  let mut ofFn : Std.HashMap String String := {}
  let mut ofSite : Std.HashMap String String := {}
  let touch (groups : Std.HashMap String Group) (pos short : String) : String × Std.HashMap String Group :=
    let name := srcName short
    let k := pos ++ " " ++ name
    (k, if groups.contains k then groups else groups.insert k { pos, name })
  for j in recs do
    let rc := str? j "record"
    if rc == "fn" || rc == "site" then
      let o := str? j "origin_fn"
      let (k, g) := if rc == "site" && o != "" then touch groups (str? j "origin_pos") o else touch groups (str? j "pos") (str? j "short")
      groups := g
      if rc == "fn" || o == "" then ofFn := ofFn.insert (str? j "fn") k
      if rc == "site" then ofSite := ofSite.insert (str? j "site") k
  for j in recs do
    if str? j "record" != "site" || str? j "where" != "iter" then continue
    let kind := str? j "kind"
    let detail := str? j "detail"
    let heap := (j.getObjValAs? Bool "heap_alloc").toOption.getD false
    let some k := ofSite.get? (str? j "site") | continue
    let some g := groups.get? k | continue
    let (w, g) :=
      if kind == "conv" && heap then (4, { g with allocs := g.allocs + 1, conv := g.conv + 1 })
      else if (kind == "alloc" || kind == "box") && heap then
        (2, { g with allocs := g.allocs + 1, reuse := g.reuse + (if detail.endsWith " reuse" then 1 else 0) })
      else if kind == "uniq" && detail.contains "c=hpl_arr_" then (3, { g with copies := g.copies + 1 })
      else (0, g)
    if w == 0 then continue
    let g := { g with iter := true }
    groups := groups.insert k (if w > g.worstW then { g with worst := str? j "site", worstW := w } else g)
  for j in recs do
    if str? j "record" != "miss" then continue
    let (k, g) := touch groups (str? j "pos") (str? j "short")
    groups := g
    let reason := Miss.Reason.ofId (str? j "reason")
    let some g := groups.get? k | continue
    let subj := str? j "subject"
    let subj := if subj == "-" || subj == "" then callee (str? j "detail") else subj
    let r := reason.rank
    if g.miss.all fun (r0, _, _) => r < r0 then
      groups := groups.insert k { g with miss := some (r, reason, subj) }
  let dynamic := profile.isSome
  if let some pf := profile then
    let mut best : Std.HashMap String Nat := {}
    for (k, g) in groups.toList do
      groups := groups.insert k { g with allocs := 0, copies := 0, conv := 0, reuse := 0, worst := "-", worstW := 0 }
    for r in ← load io pf do
      if r.pos == "-" then continue
      let (k, g0) := match ofSite.get? r.site <|> ofFn.get? r.fn with
        | some k => (k, groups)
        | none => touch groups r.pos (srcName r.fn)
      groups := g0
      let some g := groups.get? k | continue
      let (da, dc, dv, dr, db) := match r.event with
        | "alloc" => (r.count, 0, 0, 0, r.bytes)
        | "share-copy" => (r.count, r.count, 0, 0, r.bytes)
        | "conv" => (r.count, 0, r.count, 0, r.bytes)
        | "reuse" => (0, 0, 0, r.count, 0)
        | _ => (0, 0, 0, 0, 0)
      if da + dr == 0 then continue
      let g := { g with allocs := g.allocs + da, copies := g.copies + dc, conv := g.conv + dv, reuse := g.reuse + dr, bytes := g.bytes + db }
      let w := r.count + db
      if da > 0 && w > best.getD k 0 then
        best := best.insert k w
        groups := groups.insert k { g with worst := r.site }
      else groups := groups.insert k g
  let shown := groups.toList.map (·.2) |>.filter fun g => g.iter || g.allocs + g.copies + g.conv > 0
  let lineOf (p : String) : String × Nat := match p.splitOn ":" with
    | [f, l] => (f, l.toNat?.getD 0)
    | _ => (p, 0)
  let key (g : Group) := if dynamic then g.allocs + g.bytes else g.allocs + g.copies
  let known (g : Group) := (lineOf g.pos).2 > 0
  let sorted := shown.toArray.qsort fun a b =>
    (known a && !known b) || (known a == known b && (key a > key b || (key a == key b && (let (x, y) := (lineOf a.pos, lineOf b.pos); x.1 < y.1 || (x.1 == y.1 && (x.2 < y.2 || (x.2 == y.2 && a.name < b.name)))))))
  let out := match n with | some n => sorted.toList.take n | none => sorted.toList
  for g in out do
    let (why, subj, fix) := match g.miss with
      | some (_, r, s) => (r.id, s, r.fix?.getD "read the miss record's detail")
      | none => ("-", "-", if g.conv > 0 then "keep the value in hpl's layout across the call (see the conv sites)"
          else if g.copies > 0 then "an array is shared where it is updated: --explain names the variable; drop the extra reference"
          else "an allocation per iteration: see the site")
    IO.println <| if json then (Json.mkObj [("record", "cliff"), ("pos", g.pos), ("fn", g.name), ("allocs", g.allocs),
        ("bytes", g.bytes), ("copies", g.copies), ("conv", g.conv), ("reuse", g.reuse), ("worst", g.worst), ("why", why),
        ("subject", subj), ("fix", fix), ("profile", dynamic)]).compress
      else s!"{g.pos} cliff {g.name} allocs={g.allocs} bytes={g.bytes} copies={g.copies} conv={g.conv} reuse={g.reuse} worst={g.worst} why={why} subject={subj.replace " " "_"} fix=\"{fix}\""
  return 0

end Hpl.ProfileTool
