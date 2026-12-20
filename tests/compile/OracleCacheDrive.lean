import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def isHex (c : Char) : Bool := c.isDigit || (c ≥ 'a' && c ≤ 'f')

def part (t p : String) : String :=
  "\n".intercalate ((lns t).filterMap fun l => match tabs l with
    | "oracle-key" :: q :: v :: _ => if q == p then some v else none
    | _ => none)

def hashes (t : String) : String :=
  "\n".intercalate (((lns t).flatMap fun l => ((l.splitOn "\thash=").drop 1).map fun s => String.ofList (s.toList.takeWhile isHex)).filter (· != ""))

def runC (c log : String) : IO R :=
  checkBin #["tests/compile/OracleSize.lean", "-T", "oracle", "-T", "cases=4", "-T", s!"check-log={log}", "-T", s!"oracle-cache={c}"]

@[expect script "{dir}", msg "^ok: OracleCache: "]
def main (args : List String) : IO UInt32 := noC "OracleCache" do
  let d ← fresh args.head!
  let ad ← absDir d
  let c := (ad / "c").toString
  let log := (ad / "check.log").toString
  let r1 ← runC c log
  let r2 ← runC c log
  must ((← grepQ d "^check-run section=oracle unit=tests/compile/OracleSize.lean#[0-9a-f]* secs=[0-9]* reason=new key=" r1.err)
    && (← grepQ d "^check-skip section=oracle unit=tests/compile/OracleSize.lean#[0-9a-f]* key=[0-9a-f]* last_ok=[^ ]* rc=0$" r2.err)
    && hasLine r1.out (·.startsWith "oracle\tsummary\t") && r1.out == r2.out)
    s!"the second run did not replay the first (a check-run then a check-skip record, equal output)\n{tailOf r1.err}\n{tailOf r2.err}"
  let blobs := (← (ad / "c" / "blobs").readDir).filter (!·.fileName.startsWith ".")
  let nb := blobs.size
  for b in blobs do
    let h ← IO.FS.Handle.mk b.path .append
    h.putStr "x"
    h.flush
  let r3 ← runC c log
  let r4 ← runC c log
  must (nb > 0 && (← grepQ d "^check-run section=oracle .* reason=no-entry " r3.err) && (← grepQ d "^check-skip section=oracle " r4.err)
    && r1.out == r3.out && r1.out == r4.out)
    s!"{nb} damaged blobs were not a miss, then a replay\n{tailOf r3.err}\n{tailOf r4.err}"
  IO.FS.writeFile (ad / "c" / "blobs" / "orphan") ""
  let gc ← okTail (← exec ".lake/build/bin/hpltest" #["--oracle-cache-gc", c, "--min-age=0"]) "hpltest --oracle-cache-gc"
  let r5 ← runC c log
  must (hasLine gc.out (·.startsWith s!"oracle-cache-gc\tentries=1\tblobs={nb}\tremoved={nb + 1}\t") && (← grepQ d "^check-skip section=oracle " r5.err))
    s!"the cleanup did not remove the {nb} damaged blobs and an orphan alone\n{gc.out}\n{tailOf r5.err}"
  let k ← okTail (← checkBin #["tests/compile/OracleSize.lean", "-T", "oracle", "-T", "oracle-key"]) "-T oracle-key"
  let kp ← okTail (← checkBin #["tests/compile/OracleSize.lean", "-T", "oracle", "-T", "oracle-key", "-T", "plant=narrow"]) "-T oracle-key -T plant=narrow"
  let ks := k.both
  let kps := kp.both
  for p in ["code", "toolchain", "file", "setup", "imports", "cfg", "input", "hide", "inp", "stage:import", "stage:version"] do
    must (part ks p != "" && part ks p == part kps p) s!"key part {p} differs under -T plant=narrow (or is missing)\n{ks}"
  for p in ["opts", "stage:narrow", "key"] do
    must (part ks p != part kps p) s!"key part {p} is the same under -T plant=narrow: a changed stage would replay a stale result"
  let oc ← checkBin #["-T", "oracle-code"]
  must (part ks "code" == hashes oc.out) s!"the key's code part is not leaner -T oracle-code's hash\n{oc.out}"
  let gh := (← okTail (← exec "lean" #["--githash"]) "lean --githash").out.trimAscii.toString
  must (hasLine ks fun l => match tabs l with
      | ["oracle-key", "toolchain", h, g] => h != "" && h.all isHex && g == s!"githash={gh}"
      | _ => false)
    s!"the toolchain part is not this toolchain's (lean --githash {gh})\n{"\n".intercalate ((lns ks).filter (has · "toolchain"))}"
  let ir ← okTail (← exec "lake" #["env", "lean", "tests/compile/OracleKeyIr.lean"]) "tests/compile/OracleKeyIr.lean (the checking code's definitions in the code key)"
  let decls := ((ir.both.splitOn "decls=").drop 1).map (fun s => String.ofList (s.toList.takeWhile Char.isDigit)) |>.filter (· != "") |>.head?
  return s!"a known key replays (check-skip, same output); {nb} damaged blobs: a miss, then a replay; the cleanup removed them and an orphan; -T plant=narrow changes stage:narrow's part and not those before it; code part = -T oracle-code (decls={decls.getD "?"} reached), toolchain = lean --githash"
