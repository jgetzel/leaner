import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def jnat (j : Lean.Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption

def jint : Lean.Json → Bool
  | .num n => n.exponent == 0
  | _ => false

def jnum : Lean.Json → Bool
  | .num _ => true
  | _ => false

def rawKeys (s : String) : List String := Id.run do
  let mut keys : Array String := #[]
  let mut inStr := false
  let mut esc := false
  let mut isKey := false
  let mut wantKey := false
  let mut cur := ""
  let mut depth : Nat := 0
  for c in s.toList do
    if inStr then
      if esc then
        esc := false
        cur := cur.push c
      else if c == '\\' then
        esc := true
        cur := cur.push c
      else if c == '"' then
        inStr := false
        if isKey then keys := keys.push cur
      else
        cur := cur.push c
    else if c == '"' then
      inStr := true
      isKey := wantKey && depth == 1
      wantKey := false
      cur := ""
    else if c == '{' || c == '[' then
      depth := depth + 1
      wantKey := c == '{' && depth == 1
    else if c == '}' || c == ']' then
      depth := depth - 1
    else if c == ',' then
      wantKey := depth == 1
  return keys.toList

def wrapLink (d : FilePath) (nm : String) (live : String) : IO Unit := do
  let lib ← leanLib
  leanc s!"cc {nm}" #["-O3", "-DHPL_PROFILE_WRAP", "-c", (d / s!"{nm}.c").toString, "-o", (d / s!"{nm}.o").toString]
  leanc s!"link {nm}" #[(d / s!"{nm}.o").toString, live, s!"{lib}/libmimalloc_paranoid.a", "-Wl,--wrap=lean_alloc_small_object_core", "-Wl,--wrap=lean_alloc_object", "-o", (d / nm).toString]

def checkAttribution (err : String) (profile : List Lean.Json) : IO Unit := do
  let some [total, byCaller] := (err.splitOn "\n").findSome? (fun l => do
    let ["attributed", t, a] := l.splitOn " " | none
    [t, a].mapM String.toNat?) | fail s!"profile: missing attribution counters\n{err}"
  let bytes (p : String → String → Bool) := profile.foldl (fun acc j =>
    if p (jstr j "kind") (jstr j "event") then acc + (jnat j "bytes").getD 0 else acc) 0
  let alloc := bytes fun k e => (["alloc", "box"].contains k && e == "alloc") || (k == "conv" && e == "conv")
  let copies := bytes fun k e => k == "uniq" && e == "share-copy"
  unless total == byCaller && alloc ≤ total && total ≤ alloc + copies do
    fail s!"profile: attributed {total} bytes, sum by caller {byCaller}, allocations and conversions {alloc}, copies {copies}"

def check (top : FilePath) : IO String := do
  let d ← workDir top
  let src := "tests/compile/Heap.lean"
  let ws := declsOf (← IO.FS.readFile src)
  let decls := (ws.toArray.flatMap fun n => #["--decl", n])
  let live ← liveO d
  let lib ← leanLib
  let st ← stageSrc d src
  lean d false "ref.c" st
  leanc "cc ref" #["-O3", "-c", (d / "ref.c").toString, "-o", (d / "ref.o").toString]
  leanc "link ref" #[(d / "ref.o").toString, live, s!"{lib}/libmimalloc_paranoid.a", "-o", (d / "ref").toString]
  let (rc, ro, _) ← R.parts <$> exec (d / "ref").toString #[]
  unless rc == 0 do fail s!"Lean's build of {src} exits {rc}"
  discard <| runOk "leaner --profile" hplExe (#[src, "-o", (d / "hpl.c").toString, "--runtime", "lean", "--profile"] ++ decls)
  IO.FS.withFile (d / "hpl.c") .append fun h => h.putStr r#"
__attribute__((destructor)) static void report_attribution(void) {
  uint64_t attributed = 0;
  for (size_t i = 0; i < sizeof(hpl_ab) / sizeof(hpl_ab[0]); i++) attributed += hpl_ab[i];
  fprintf(stderr, "attributed %llu %llu\n", (unsigned long long)hpl_attr_b, (unsigned long long)attributed);
}
"#
  wrapLink d "hpl" live
  let p1 := d / "p1.jsonl"
  let (h1, o1, err) ← R.parts <$> exec (d / "hpl").toString #[] #[("HPL_PROFILE", some p1.toString)]
  unless h1 == 0 && o1 == ro do fail "profile build changes the output"
  let t1 ← IO.FS.readFile p1
  let profile ← jsonLines "profile" t1
  let allocation (kind : String) (j : Lean.Json) := jstr j "kind" == kind && jstr j "event" == "alloc"
  let [alloc] := profile.filter (fun j =>
    ["wordBuild", "wordBuild._hpl"].contains (jstr j "fn") && allocation "alloc" j)
    | fail s!"profile: expected one wordBuild allocation site\n{tailOf t1}"
  let worker := jstr alloc "fn"
  let pos := jstr alloc "pos"
  let site := jstr alloc "site"
  let workerAlloc (j : Lean.Json) := jstr j "fn" == worker && allocation "alloc" j
  unless jstr alloc "record" == "profile" &&
      ((pos.dropPrefix? s!"{src}:60:").bind fun s => s.toString.toNat?).isSome &&
      ((site.dropPrefix? (worker ++ "#")).bind fun s => s.toString.toNat?).isSome do
    fail s!"profile: wrong allocation site in {worker}\n{alloc.compress}"
  let (some c, some b) := (jnat alloc "count", jnat alloc "bytes") | fail s!"profile: {site} has no count and bytes"
  unless c == 1248 && b == 24 * c do
    fail s!"profile: {site} count={c} bytes={b} (want 1248 allocations at 24 bytes each)"
  checkAttribution err profile
  if profile.any (fun j => jstr j "fn" == worker && jstr j "kind" == "box") then fail s!"profile: {worker} boxes"
  let listSites := profile.filter fun j =>
    let fn := jstr j "fn"
    fn == "listBuild" || fn.startsWith "listBuild."
  let [payload] := listSites.filter (allocation "box") | fail "profile: expected one listBuild payload box site"
  let boxed := jstr payload "fn"
  let cells := listSites.filter (allocation "alloc")
  let [slotCell] := cells.filter (fun j => jstr j "fn" == boxed)
    | fail "profile: expected one boxed listBuild constructor site"
  let [packedCell] := cells.filter (fun j => jstr j "fn" != boxed)
    | fail "profile: expected one packed listBuild constructor site"
  unless cells.all (fun j => jstr j "pos" == s!"{src}:50:44" &&
      jnat j "count" == some c && jnat j "bytes" == some (24 * c)) &&
      jnat payload "count" == some c && jnat payload "bytes" == some (16 * c) do
    fail s!"profile: wrong listBuild allocation costs\n{slotCell.compress}\n{packedCell.compress}\n{payload.compress}"
  unless profile.any (fun j => jstr j "kind" == "outside-hpl" && jstr j "site" == "outside-hpl" &&
      (jnat j "count").getD 0 > 0) do fail "profile: no outside-hpl allocations"
  let p2 := d / "p2.jsonl"
  let (h2, _, _) ← R.parts <$> exec (d / "hpl").toString #[] #[("HPL_PROFILE", some p2.toString)]
  unless h2 == 0 do fail "the second profile run fails"
  let sites (t : String) := (t.splitOn "\n").filter (!has · "outside-hpl")
  unless sites t1 == sites (← IO.FS.readFile p2) do fail "site lines of a deterministic run differ between runs"
  let (d0c, d0, _) ← R.parts <$> exec hplExe #["profile-diff", p1.toString, p1.toString]
  unless d0c == 0 && d0.isEmpty do fail s!"profile-diff of equal files\n{d0}"
  let p3 := d / "p3.jsonl"
  let t3 := "\n".intercalate (profile.map fun j =>
    (if workerAlloc j then j.setObjVal! "count" (Lean.toJson (c + 1)) else j).compress)
  changed "p3" t1 t3
  IO.FS.writeFile p3 t3
  let (d1c, d1, _) ← R.parts <$> exec hplExe #["profile-diff", p1.toString, p3.toString]
  if d1c == 0 then fail "profile-diff exit 0 on a change"
  unless chompNl d1 == s!"{pos} diff {site} alloc alloc count={c}->{c + 1} bytes={b}->{b}" do fail s!"profile-diff line\n{d1}"
  let (tc, top, _) ← R.parts <$> exec hplExe #["--top", "1", p1.toString]
  unless tc == 0 && nlCount top == 1 do fail s!"--top 1\n{top}"
  IO.println s!"ok: --profile: output unchanged, {site} count={c} bytes={b}, outside-hpl present, top and diff"
  discard <| runOk "leaner --trace" hplExe (#[src, "-o", (d / "tr.c").toString, "--runtime", "lean", "--trace", "--trace-fn", worker] ++ decls)
  wrapLink d "tr" live
  let tj := d / "t.jsonl"
  let (h3, o3, _) ← R.parts <$> exec (d / "tr").toString #[] #[("HPL_TRACE", some tj.toString), ("HPL_TRACE_MIN", some "0"), ("HPL_PROFILE", some (d / "tp.jsonl").toString)]
  unless h3 == 0 && o3 == ro do fail "trace build changes the output"
  let (xc, chrome, _) ← R.parts <$> exec hplExe #["trace-export", tj.toString]
  unless xc == 0 do fail "trace-export fails"
  let tt ← IO.FS.readFile tj
  let all ← jsonLines "trace" tt
  let some mt := all.head? | fail "trace: no records"
  let ev := all.tail
  unless jstr mt "record" == "trace-meta" && jnat mt "dropped" == some 0 && jnat mt "events" == some ev.length do fail "trace checks: trace-meta"
  let keys := ["bytes", "event", "fn", "kind", "pos", "record", "site", "thread", "ts_ns"]
  unless (nonEmpty tt).tail.all (rawKeys · == keys) do fail "trace checks: key order"
  unless (ev.zip ev.tail).all (fun (a, b) => a.getObjValD "thread" != b.getObjValD "thread" ||
      match jnat a "ts_ns", jnat b "ts_ns" with
      | some x, some y => x ≤ y
      | _, _ => false) do fail "trace checks: a thread's timestamps go back"
  let n := ev.countP (fun e => jstr e "fn" == worker && jstr e "event" == "enter")
  let x := ev.countP (fun e => jstr e "fn" == worker && jstr e "event" == "exit")
  unless n > 0 && n == x do fail s!"trace checks: {worker} enter {n} exit {x}"
  unless ev.countP (fun e => workerAlloc e && jstr e "site" == site && jstr e "pos" == pos && jnat e "bytes" == some 24) == c do
    fail s!"trace checks: expected {c} allocations at {site}"
  let cj ← match Lean.Json.parse chrome with
    | .ok j => pure j
    | .error e => fail s!"trace-export: not JSON ({e})"
  let some ce := (cj.getObjValAs? (Array Lean.Json) "traceEvents").toOption | fail "trace-export: no traceEvents"
  let ph (e : Lean.Json) : String := jstr e "ph"
  unless ce.all (fun e => jint (e.getObjValD "pid") && (match e.getObjVal? "tid" with | .ok t => jint t | .error _ => true)
      && (e.getObjValAs? String "ph").isOk && has "BEiM" (ph e)) do fail "trace checks: chrome pid, tid or ph"
  unless ce.all (fun e => ph e == "M" || jnum (e.getObjValD "ts")) do fail "trace checks: chrome ts"
  unless (ce.filter (ph · == "B")).size == n && (ce.filter (ph · == "E")).size == x do fail "trace checks: chrome B/E counts"
  return "output unchanged, enter/exit pair, JSON lines and Chrome export checked"

@[expect script "{dir}", msg "^ok: HeapProfile: "]
def main (args : List String) : IO UInt32 := finish "HeapProfile" (check args.head!)
