import Leaner.Annot.Expect
import Harness.Drive
import Harness.Checks

open System Harness.Base Harness.Drive Harness.Checks

def distinctInputs (sites : Std.HashMap String Lean.Json) (rows : List Lean.Json)
    (conversions : List (String × Nat)) : Option Unit := do
  let mut calls := []
  let mut fields := []
  let mut source := none
  for row in rows do
    unless jstr row "event" == "call" do continue
    let site ← sites[jstr row "site"]?
    let target := jstr site "detail"
    unless conversions.any (·.1 == target) do continue
    guard (target.startsWith "_hpl_from_lean.")
    guard ((row.getObjValAs? Nat "count").toOption == some 1)
    guard (jstr site "where" == "-" && jstr site "kind" == "call")
    let [field] ← (site.getObjValAs? (List Lean.Json) "arg_fields").toOption | none
    let param ← (field.getObjValAs? Nat "param").toOption
    let slot ← (field.getObjValAs? Nat "object_slot").toOption
    let owner := (jstr site "fn", param)
    guard (source.all (· == owner) && !fields.contains slot)
    source := some owner
    fields := slot :: fields
    calls := target :: calls
  for (target, count) in conversions do
    guard (calls.count target == count && conversions.countP (·.1 == target) == 1)

def checkRun (d : FilePath) (sites : Std.HashMap String Lean.Json) (mode : String) (k n : Nat) :
    IO (List (String × Nat)) := do
  let args := [mode, toString k, toString n]
  let tag := s!"{mode}-{k}-{n}"
  let profile := d / s!"{tag}.jsonl"
  let ref ← okTail (← run (d / "ref") args) "stock"
  let r ← okTail (← run (d / "test") args #[("HPL_PROFILE", some profile.toString)]) tag
  same r ref tag
  let mut flat := 0
  let mut scanFlat := 0
  let mut direct := 0
  let mut generic := 0
  let mut prepared := false
  let mut conversions := []
  let mut inputs := []
  let rows ← jsonLines tag (← IO.FS.readFile profile)
  for row in rows do
    let event := jstr row "event"
    unless event == "conv" || event == "call" do continue
    let id := jstr row "site"
    let some site := sites[id]? | fail s!"{tag}: no site for {id}"
    let detail := jstr site "detail"
    let count ← IO.ofExcept (row.getObjValAs? Nat "count")
    if event == "conv" && (mode == "flat" || detail.contains " O(n) " ||
        ((mode == "normal" || mode == "split") && detail.contains " Env ")) then
      conversions := (id, count) :: conversions
      if mode != "unknown" && detail.startsWith "unbox Array_(Expr) " then
        inputs := (jstr row "fn", count) :: inputs
      else
        must (count ≤ 1) s!"{tag}: {id} runs {count} times: {detail}"
    if detail.startsWith "_hpl_fcall." then
      flat := flat + count
      if (jstr site "short").startsWith "scan." then scanFlat := scanFlat + count
    if event == "call" && detail == "evaluate._hpl" && jstr site "origin_fn" == "compileConds" &&
        jstr site "where" == "iter" then
      direct := direct + count
    if detail.startsWith "apply " then generic := generic + count
    if jstr row "fn" == "prepare" && count > 0 then prepared := true
  if (inputs.map Prod.snd).sum > 1 then
    must (distinctInputs sites rows inputs).isSome s!"{tag}: repeated or unverified Rule field conversions {repr inputs}"
  match mode with
  | "flat" => must (flat == 2 * n && generic == 0) s!"{tag}: {flat} flat, {generic} generic"
  | "unknown" => must (generic == n && flat == 0) s!"{tag}: {flat} flat, {generic} generic"
  | _ =>
    must (prepared && scanFlat == n && flat + direct == 2 * n && generic == 0)
      s!"{tag}: prepare={prepared}, {flat} flat ({scanFlat} in scan), {direct} direct, {generic} generic"
  return conversions.mergeSort fun a b => a.1 ≤ b.1

@[expect script "{dir}", msg "^ok: StoredPredicate: "]
def main (args : List String) : IO UInt32 := finish "StoredPredicate" do
  let d ← fresh args.head!
  let src := "tests/compile/StoredPredicateLib.lean"
  lean d true "ref.c" src
  lean d false "caller.c" "tests/compile/StoredPredicateCaller.lean"
  let flags := #["--runtime", "lean", "--strict"]
  hplTo d src "library.c" (flags.push "--profile")
  if ← emitOnly then return "emit only"
  let caller ← cc (d / "caller.c")
  linkOk #[← cc (d / "ref.c"), caller] (d / "ref")
  linkOk #[← cc (d / "library.c"), caller] (d / "test")
  let abi ← jsonLines "interface" (← IO.FS.readFile (d / "library.hpli"))
  must (abi.any fun j => jstr j "wrapper" == "flatScan" && jstr j "cost" == "O(n)") "flatScan lost its packed array"
  let report ← okTail (← hplBin (#[src, "--report", "--only", "site", "--json"] ++ flags)) "site report"
  let rows ← jsonLines "site report" report.out
  let sites := Std.HashMap.ofList (rows.map fun j => (jstr j "site", j))
  for mode in ["flat", "unknown", "normal", "split"] do
    for k in [16, 4096] do
      let one ← checkRun d sites mode k 1
      let many ← checkRun d sites mode k 257
      must (one == many) s!"{mode}-{k}: conversions changed from one row {repr one} to 257 rows {repr many}"
  return "stock caller takes flat and generic entries without repeated array conversions"
