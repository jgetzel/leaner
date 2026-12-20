import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def cliffsOf (args : Array String) : IO (UInt32 × String × String) := R.parts <$> exec hplExe (#["cliffs"] ++ args)

def worstOf (l : String) : Option String :=
  match l.splitOn " worst=" with
  | _ :: _ :: _ =>
    let r := (l.splitOn " worst=").getLast!.toList
    let w := r.takeWhile (· != ' ')
    if r.drop w.length == [] then none else some (String.ofList w)
  | _ => none

def check (top : FilePath) : IO String := do
  let d ← workDir top
  let src := "tests/run/Cliffs.lean"
  let (rc, rep, _) ← R.parts <$> exec hplExe #[src, "--report", "--json"]
  unless rc == 0 do fail s!"hpl {src} --report --json exits {rc}"
  let cl := d / "cl.jsonl"
  IO.FS.writeFile cl rep
  let (cc, txt, _) ← cliffsOf #[cl.toString]
  unless cc == 0 do fail "leaner cliffs fails"
  let tl := txt.splitOn "\n"
  unless tkLine [.lit "tests/run/Cliffs.lean:6 cliff advance allocs=", .pos, .lit " bytes=0 copies=0 conv=", .dig, .lit " reuse=", .dig, .lit " worst=", .nsp, .lit "#", .dig,
      .lit " why=", .nsp, .lit " subject=", .nsp, .lit " fix=\""] tl.head! && !tl.any (has · " cliff calm ") do
    fail s!"Cliffs: advance is not the first record\n{txt}"
  let ws := tl.filterMap fun l =>
    if tkLine [.lit "tests/run/Cliffs.lean:", .dig, .lit " cliff inRef allocs=", .pos, .lit " bytes=0 copies=0 conv=", .pos, .lit " ", .any, .lit " worst=", .nsp, .lit " "] l then worstOf l else none
  let sites := (← jsonLines "report" rep).filter (jstr · "record" == "site")
  let put := sites.any fun site =>
    ws.contains (jstr site "site") && jstr site "where" == "iter" && jstr site "kind" == "conv" &&
      (site.getObjValAs? Bool "heap_alloc").toOption == some true &&
      (jstr site "detail").startsWith "box Body O(1) for=ST.Prim.Ref.put "
  unless put do
    fail s!"Cliffs: no inRef record with conv>=1 whose worst site is the box of Body for ST.Prim.Ref.put\n{txt}"
  let (jc, jt, _) ← cliffsOf #[cl.toString, "--json", "--top", "1"]
  let r ← jsonLines "cliffs --json" jt
  let ok := match r with
    | [r0] => match sites.find? (jstr · "site" == jstr r0 "worst") with
      | some w =>
        let short := jstr w "short"
        jstr r0 "fn" == "advance" && (jstr w "origin_fn" == "advance" ||
          (jstr w "pos" == "tests/run/Cliffs.lean:6" && (short == "advance" || short.startsWith "advance.")))
      | none => false
    | _ => false
  unless jc == 0 && ok do fail s!"Cliffs: --json --top 1\n{jt}"
  let (r2c, rep2, _) ← R.parts <$> exec hplExe #[src, "--report", "--json", "--decl", "calm"]
  unless r2c == 0 do fail "leaner --report --json --decl calm fails"
  let cl2 := d / "cl2.jsonl"
  IO.FS.writeFile cl2 rep2
  let (c2, t2, _) ← cliffsOf #[cl2.toString]
  unless c2 == 0 && t2.isEmpty do fail s!"Cliffs: a program with no cliff prints something or fails\n{t2}"
  let (nc, _, ne) ← cliffsOf #[(d / "nonexistent.jsonl").toString]
  unless nc != 0 && has ne "--report --json" do fail "Cliffs: an unreadable report gives no next step"
  IO.println "ok: Cliffs: leaner cliffs ranks advance first, counts inRef's conversions, nothing for a program without a cliff"
  let s := "tests/compile/Slice.lean"
  let sd := #["--decl", "rotateBoth", "--decl", "spins"]
  let pc := (d / "prof.c").toString
  discard <| runOk "hpl Slice --profile" hplExe (#[s, "-o", pc, "--runtime", "lean", "--profile"] ++ sd)
  leanc "cc Slice" #["-O3", "-c", pc, "-o", (d / "prof.o").toString]
  leanc "link Slice" (#[(d / "prof.o").toString, ← liveO d] ++ expectObjs ++ #["-o", (d / "prof").toString])
  let pj := (d / "prof.jsonl").toString
  let (pr, _, _) ← R.parts <$> exec (d / "prof").toString #[] #[("HPL_PROFILE", some pj), ("LEAN_BACKTRACE", some "0")]
  unless pr == 0 do fail s!"Slice's profile build exits {pr}"
  let (sr, srep, _) ← R.parts <$> exec hplExe (#[s, "--runtime", "lean", "--report", "--json"] ++ sd)
  unless sr == 0 do fail "hpl Slice --report --json fails"
  let rj := (d / "rep.jsonl").toString
  IO.FS.writeFile rj srep
  let (s0c, s0, _) ← cliffsOf #[rj]
  let first := (s0.splitOn "\n").head!
  let worst := worstOf first
  let sliceSites ← jsonLines "Slice report" srep
  let rotation := sliceSites.any fun site =>
    worst == some (jstr site "site") && jstr site "record" == "site" && jstr site "origin_fn" == "spins" &&
      jstr site "where" == "iter" && jstr site "kind" == "uniq" && has (jstr site "detail") "c=hpl_arr_rotl "
  unless s0c == 0 && tkLine [.lit "tests/compile/Slice.lean:42 cliff spins allocs=0 bytes=0 copies=2 "] first && rotation do
    fail s!"Slice: leaner cliffs (static): spins is not first with its copies\n{s0}"
  let (s1c, s1, _) ← cliffsOf #[rj, pj]
  let (s2c, s2, _) ← cliffsOf #[rj, pj]
  let (s3c, s3, _) ← cliffsOf #[rj, pj, "--top", "1", "--json"]
  let (s4c, s4, _) ← cliffsOf #[rj, pj, "--json"]
  let js ← jsonLines "Slice cliffs --json" s4
  unless s1c == 0 && s2c == 0 && s3c == 0 && s4c == 0 && s1 == s2
      && (s1.splitOn "\n").any (tkLine [.lit "tests/compile/Slice.lean:42 cliff spins allocs=", .pos, .lit " bytes=", .pos, .lit " copies=", .pos, .lit " "])
      && nlCount s3 == 1 && js.all (fun j => (j.getObjVal? "worst").isOk) do
    fail s!"Slice: leaner cliffs with a profile (deterministic, spins has executed copies, --top, JSON)\n{s1}"
  return "leaner cliffs ranks spins first statically and counts its executed copies"

@[expect script "{dir}", msg "^ok: Cliffs: "]
def main (args : List String) : IO UInt32 := finish "Cliffs" (check args.head!)
