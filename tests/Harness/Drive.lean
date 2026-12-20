import Lean.Data.Json
import Harness.Base
import Harness.Strip

open Lean System Harness.Base Harness.Strip

namespace Harness.Drive

structure Raw where
  code : Nat
  out : ByteArray
  err : ByteArray
  deriving Inhabited

def Raw.text (r : Raw) : String := (String.fromUTF8? r.out).getD ""

def Raw.etext (r : Raw) : String := (String.fromUTF8? r.err).getD ""

structure H where
  code : Nat
  text : String
  c : FilePath
  deriving Inhabited

def hpl (dir : FilePath) (tag file : String) (args : Array String := #[]) (env : Array (String × Option String) := #[]) (check : Bool := false) : IO H := do
  let c := dir / s!"{tag}.c"
  let r ← exec ".lake/build/bin/leaner" (#[file, "-o", c.toString] ++ args) env
  return { code := r.code, text := r.err ++ "\n" ++ r.out, c }

def hplOk (dir : FilePath) (tag file : String) (args : Array String := #[]) (env : Array (String × Option String) := #[]) : IO H := do
  let h ← hpl dir tag file args env
  must (h.code == 0) s!"hpl refuses {file} ({tag}, exit {h.code})\n{h.text}"
  return h

def leancRaw (args : Array String) : IO R := exec "leanc" args

def leanc (what : String) (args : Array String) : IO Unit := discard <| runOk what "leanc" args

def ccObj (lead flags : Array String) (c o : FilePath) : IO Unit :=
  leanc s!"cc {c}" (lead ++ #["-O3"] ++ flags ++ #["-c", c.toString, "-o", o.toString])

def cc (c : FilePath) (flags : Array String := #[]) (to : Option FilePath := none) : IO FilePath := do
  let o := to.getD (c.withExtension "o")
  ccObj #[] (#["-DNDEBUG"] ++ flags) c o
  return o

def link (objs : Array FilePath) (out : FilePath) (extra : Array String := #[]) : IO R :=
  leancRaw (objs.map (·.toString) ++ #["-o", out.toString] ++ extra)

def linkOk (objs : Array FilePath) (out : FilePath) (extra : Array String := #[]) : IO Unit := do
  discard <| ok (← link objs out extra) s!"link {out}"

def build (dir : FilePath) (tag file : String) (args : Array String := #[]) (extra : Array FilePath := #[]) (env : Array (String × Option String) := #[]) : IO (H × FilePath) := do
  let h ← hplOk dir tag file args env
  let o ← cc h.c
  let bin := dir / tag
  linkOk (#[o] ++ extra) bin
  return (h, bin)

def run (bin : FilePath) (args : List String := []) (env : Array (String × Option String) := #[]) : IO R :=
  exec bin.toString args.toArray (#[("LEAN_BACKTRACE", some "0")] ++ env)

def same (a b : R) (what : String) : IO Unit :=
  must (a.out == b.out && a.err == b.err && a.code == b.code) s!"{what}: stdout, stderr or exit code differ\n--- {a.code}\n{a.out}{a.err}\n--- {b.code}\n{b.out}{b.err}"

def strace (dir : FilePath) (tag : String) (traces : String) (bin : FilePath) (args : List String := []) : IO (R × String) := do
  let f := dir / s!"{tag}.sys"
  let r ← exec "strace" (#["-f", "-e", s!"trace={traces}", "-e", "signal=none", "-o", f.toString, bin.toString] ++ args.toArray)
  return (r, (← IO.FS.readFile f))

private def resumedCall (line : String) : Option (String × String) := do
  let call ← line.dropPrefix? "<... "
  let name := (call.takeWhile (· != ' ')).toString
  let rest ← (call.drop name.length).dropPrefix? " resumed>"
  return (name, rest.toString)

def sysLines (sys : String) : List String := Id.run do
  let unfinished := " <unfinished ...>"
  let mut pending : Std.HashMap String Nat := {}
  let mut lines : Array String := #[]
  for line in lns sys do
    let pid := (line.takeWhile Char.isDigit).toString
    let rest := line.drop pid.length
    if pid.isEmpty || !rest.startsWith " " then
      lines := lines.push line
      continue
    let call := (rest.dropWhile (· == ' ')).toString
    if call.endsWith unfinished then
      pending := pending.insert pid lines.size
    else if let (some (name, suffix), some i) := (resumedCall call, pending[pid]?) then
      let start := lines[i]!
      if start.startsWith (name ++ "(") then
        lines := lines.set! i ((start.dropSuffix unfinished).toString ++ suffix)
        pending := pending.erase pid
        continue
    lines := lines.push call
  return lines.toList

def writeSizes (sys : String) : List String :=
  (sysLines sys).filterMap fun l =>
    if l.startsWith "write(1, " then (l.splitOn "= ").getLast?.map (·.trimAscii.toString) else none

def readLines (f : FilePath) : IO (List String) := return lns (← IO.FS.readFile f)

def runRaw (d : FilePath) (tag : String) (bin : FilePath) (args : List String := []) (env : Array (String × Option String) := #[]) (inp : String := "/dev/null") (shArgs : String := "") : IO Raw := do
  let o := d / s!"{tag}.out"
  let e := d / s!"{tag}.err"
  let r ← exec "bash" (#["-c", s!"o=$1; e=$2; i=$3; shift 3; exec \"$@\" {shArgs} > \"$o\" 2> \"$e\" < \"$i\"", "bash", o.toString, e.toString, inp, bin.toString] ++ args.toArray) (#[("LEAN_BACKTRACE", some "0")] ++ env)
  return { code := r.code, out := ← IO.FS.readBinFile o, err := ← IO.FS.readBinFile e }

def sameRaw (a b : Raw) (what : String) : IO Unit :=
  must (a.code == b.code && a.out == b.out && a.err == b.err) s!"{what}: stdout, stderr or exit code differ (exit {a.code} vs {b.code})\n--- stdout\n{a.text}\n--- vs\n{b.text}\n--- stderr\n{a.etext}\n--- vs\n{b.etext}"

def rtN (t : String) : Option Nat :=
  (lns t).findSome? fun l => if l.startsWith "rt n=" then (((l.drop 5).takeWhile Char.isDigit).toString.toNat?) else none

def pre (d : FilePath) (tag file : String) (args : Array String) : IO (H × FilePath × FilePath) := do
  let h ← hplOk d tag file args
  let o ← cc h.c
  return (h, o, d / tag)

def arch (d : FilePath) (name : String) (members : Array FilePath) (thin := false) : IO FilePath := do
  let ar := (← exec "lean" #["--print-prefix"]).out.trimAscii.toString ++ "/bin/llvm-ar"
  let a := d / name
  if ← a.pathExists then IO.FS.removeFile a
  let flags := if thin then #["--thin", "--format=gnu"] else #[]
  discard <| ok (← exec ar (#["rcs"] ++ flags ++ #[a.toString] ++ members.map (·.toString))) "ar"
  return a

def words (s : String) : Array String := ((s.splitOn "\n").flatMap (·.splitOn " ")).filter (· != "") |>.toArray

def lakeLink (objs : Array FilePath) (out : FilePath) (args : Array String := #[]) (rsp : Bool := true) : IO R := do
  let cf := words (← exec "leanc" #["--print-cflags"]).out
  let lf := words (← exec "leanc" #["--print-ldflags"]).out
  must (lf.size > cf.size && lf.extract 0 cf.size == cf) s!"leanc --print-ldflags does not start with its --print-cflags\n{lf}"
  let ld := lf.extract cf.size lf.size
  if rsp then
    let q (xs : Array String) : String := String.join (xs.map fun a => "\"" ++ (a.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\"\n").toList
    let af := out.addExtension "args"
    let f := out.addExtension "rsp"
    IO.FS.writeFile af (q args)
    IO.FS.writeFile f (q (objs.map (·.toString) ++ #[s!"@{af}"] ++ ld))
    exec "leaner-cc" #["-o", out.toString, s!"@{f}"]
  else exec "leaner-cc" (#["-o", out.toString] ++ objs.map (·.toString) ++ args ++ ld)

def neededLibs (bin : FilePath) : IO (List String) := do
  let dyn ← exec "readelf" #["-d", bin.toString]
  must (dyn.code == 0) s!"readelf -d {bin}\n{dyn.err}"
  return (lns dyn.out).filterMap fun l => if has l "(NEEDED)" then some (((l.splitOn "[").getD 1 "").takeWhile (· != ']')).toString else none

def toolchainMembers (why : String) : List String :=
  (lns why).filter fun l => match l.splitOn "\t" with
    | _ :: b :: _ :: _ => ["/libInit.a(", "/libleanrt.a(", "/libc++.a(", "/libc++abi.a("].any (has b ·)
    | _ => false

def libcOnly (libs : List String) : Bool :=
  libs.any (·.startsWith "libc.so") && libs.all fun n => n.startsWith "libc.so" || n.startsWith "libm.so" || n.startsWith "ld-linux"

def cp (src dst : String) : IO Unit := do
  discard <| ok (← exec "cp" #["-r", src, dst]) s!"cp {src}"

def finish (name : String) (act : IO String) : IO UInt32 := do
  try
    let s ← act
    IO.println s!"ok: {name}: {s}"
    return 0
  catch e =>
    IO.eprintln s!"FAIL: {name}: {e}"
    return 1

def noC (name : String) (act : IO String) : IO UInt32 := do
  if ← emitOnly then
    IO.println s!"ok: {name}: no C, skipped"
    return 0
  finish name act

def stripped (d : FilePath) (file : String) : IO FilePath := do
  let dst := d / "strip" / file
  IO.FS.createDirAll (dst.parent.getD d)
  IO.FS.writeFile dst (stripExpect (← IO.FS.readFile file))
  return dst

def workDir (d : FilePath) : IO FilePath := do
  if ← d.pathExists then IO.FS.removeDirAll d
  IO.FS.createDirAll (d / "tests")
  return d

def fresh (dir : String) : IO FilePath := do
  let d : FilePath := dir
  IO.FS.createDirAll d
  return d

def lat (b : ByteArray) : String := String.ofList (b.toList.map fun x => Char.ofNat x.toNat)

def readOpt (f : FilePath) : IO (Option ByteArray) := do
  if ← f.pathExists then return some (← IO.FS.readBinFile f) else return none

def noLeak (b : ByteArray) : List String := (lns (lat b)).filter fun l => !l.startsWith "leak "

def splitBld (d : FilePath) (tag file : String) (args : Array String) (extra : Array FilePath := #[]) : IO FilePath := do
  let sd := d / s!"{tag}split"
  IO.FS.createDirAll sd
  let h ← hplOk sd tag file (args ++ #["--split", "3"])
  let mut objs := #[]
  for c in #[h.c] ++ ((← sd.readDir).filter (fun e => e.fileName.startsWith s!"{tag}.part" && e.fileName.endsWith ".c")).map (·.path) do
    objs := objs.push (← cc c)
  let bin := d / s!"{tag}-split"
  linkOk (objs ++ extra) bin
  return bin

def runPipe (d : FilePath) (tag : String) (bin : FilePath) (inp : FilePath) (env : Array (String × Option String) := #[]) : IO Raw := do
  let o := d / s!"{tag}.out"
  let e := d / s!"{tag}.err"
  let r ← exec "bash" #["-c", "cat \"$1\" | \"$2\" > \"$3\" 2> \"$4\"", "bash", inp.toString, bin.toString, o.toString, e.toString] (#[("LEAN_BACKTRACE", some "0")] ++ env)
  return { code := r.code, out := ← IO.FS.readBinFile o, err := ← IO.FS.readBinFile e }

def runMerged (d : FilePath) (tag : String) (bin : FilePath) (args : List String) (env : Array (String × Option String)) : IO Raw := do
  let o := d / s!"{tag}.out"
  let r ← exec "bash" (#["-c", "o=$1; shift; \"$@\" > \"$o\" 2>&1", "bash", o.toString, bin.toString] ++ args.toArray) env
  return { code := r.code, out := ← IO.FS.readBinFile o, err := ByteArray.empty }

def hplAt (root out : FilePath) (file : String) (args : Array String) : IO H := do
  let r ← exec ((← IO.currentDir) / ".lake/build/bin/leaner").toString (#[file, "-o", out.toString] ++ args) (cwd := some root)
  return { code := r.code, text := r.err ++ "\n" ++ r.out, c := out }

def withScratch (d : FilePath) (stem text : String) (k : FilePath → IO α) : IO α := do
  let f := d / s!"{stem}-{← IO.monoNanosNow}-{hash text}.txt"
  IO.FS.writeFile f text
  try k f finally IO.FS.removeFile f

def grepN (d : FilePath) (pat text : String) : IO Nat := do
  let r ← withScratch d "grep" text fun f => exec "grep" #["-cE", pat, f.toString]
  return r.out.trimAscii.toString.toNat?.getD 0

def grepQ (d : FilePath) (pat text : String) : IO Bool := return (← grepN d pat text) > 0

def stripLive (s : String) : List String := (lns s).filter fun l => !["blocks-held ", "inplace ", "rt-allocs ", "port-allocs "].any fun p => l.startsWith p

def pipeQ (d : FilePath) (text script : String) (pats : Array String := #[]) : IO Bool := do
  withScratch d "pipe" text fun f => return (← exec "bash" (#["-c", script, "bash", f.toString] ++ pats)).code == 0

def hplBin (args : Array String) (env : Array (String × Option String) := #[]) (cwd : Option FilePath := none) : IO R := do
  exec ".lake/build/bin/leaner" args env cwd

def checkBin (args : Array String) (env : Array (String × Option String) := #[]) (cwd : Option FilePath := none) : IO R := do
  exec ".lake/build/bin/leaner" (← withOracle args) env cwd

def absDir (d : FilePath) : IO FilePath := do
  if d.isAbsolute then return d
  return (← IO.currentDir) / d

def lakeEnvPath : IO String := do
  return (← okTail (← exec "lake" #["env", "printenv", "LEAN_PATH"]) "lake env printenv LEAN_PATH").out.trimAscii.toString

def hplExe : String := ".lake/build/bin/leaner"

def base (n : String) : String := (n.dropEnd 2).toString

def listOf (d : FilePath) (pre suf : String) : IO (Array String) := do
  let es ← d.readDir
  return (es.map (·.fileName)).filter (fun n => n.startsWith pre && n.endsWith suf) |>.qsort (· < ·)

def objsOf (d : FilePath) (pre : String) : IO (Array String) := do
  let ns ← listOf d pre ".o"
  return ns.map fun (n : String) => (d / FilePath.mk n).toString

def allC (d : FilePath) : IO (Array String) := listOf d "" ".c"

def compile (d : FilePath) (fl : Array String) (srcs : Array String) (outDir : Option FilePath := none) (plain := false) : IO Unit := do
  for n in srcs do
    ccObj (if plain then #["--plain"] else #[]) fl (d / n) ((outDir.getD d) / (base n ++ ".o"))

def lean (d : FilePath) (olean : Bool) (cOut : String) (src : String) : IO Unit := do
  let env := #[("LEAN_PATH", some d.toString)]
  if olean then
    let o := d / (FilePath.mk src).withExtension "olean"
    IO.FS.createDirAll (o.parent.getD d)
    discard <| runOk s!"lean {src}" "lean" #["-o", o.toString, "-c", (d / cOut).toString, src] env
  else discard <| runOk s!"lean {src}" "lean" #["-c", (d / cOut).toString, src] env

def hplTo (d : FilePath) (src out : String) (extra : Array String) : IO Unit :=
  discard <| runOk s!"hpl {src}" hplExe (#[src, "-o", (d / out).toString] ++ extra) #[("LEAN_PATH", some d.toString)]

def binOut (d : FilePath) (bin : String) : IO String := do
  let r ← exec (d / bin).toString #[] (limit := some (← runLimit))
  unless r.code == 0 do fail s!"{bin} fails or times out\n{tailOf (r.out ++ r.err)}"
  return r.out ++ r.err

def hasSym (nm n : String) : Bool := hasLine nm fun l => l.endsWith s!" t {n}" || l.endsWith s!" T {n}"

def clones (sys : String) : Nat := ((sysLines sys).filter fun l => l.startsWith "clone(" || l.startsWith "clone3(").length

def firstWord (s : String) : String := ((lns s).headD "").takeWhile (· != ' ') |>.toString

def stackSizes (sys : String) : List Nat := (sysLines sys).filterMap fun l =>
  if has l "MAP_STACK" && has l "mmap(NULL, " then ((((l.splitOn "mmap(NULL, ").getD 1 "").takeWhile Char.isDigit).toString.toNat?) else none

def pargs (k : String) : List String := if k == "matmul" then ["matmul", "256"] else ["map", "100000"]

def pdh : List String := ["scale", "affine", "matmul", "ragged", "shared", "nested", "lookup", "entStep", "entShared", "entLoop", "frozenItems", "frozenMap", "joinMaps", "joinRead", "joinSame", "joinCap", "joinTup", "joinNested", "joinLoop", "joinPanic", "joinTwoTup", "joinStructOwn", "joinRec", "joinHoist", "joinMerge"]

def defLine (m : String) (l : String) : Bool :=
  match cHead l with
  | ([], _) => false
  | (_, r) =>
    let r := String.ofList (r.toList.dropWhile fun c => c.isLower || c.isDigit || c == '_')
    let r := if r.startsWith "*" then dropS 1 r else r
    let r := String.ofList (r.toList.dropWhile (· == ' '))
    let t := rstrip l
    r.startsWith (m ++ "(") && t.endsWith "{" && (rstrip (String.ofList (t.toList.dropLast))).endsWith ")"

def emittedCounts (c sym name : String) : Nat × Nat :=
  let ls := c.splitOn "\n"
  ((ls.filter (defLine sym)).length, ((ls.dropWhile (!has · "generated by hpl")).filter (· == s!"/* hpl: {name} */")).length)

def emittedOnce (tag c : String) (fns : List String) : IO Unit := do
  for f in fns do
    let (n, hh) := emittedCounts c s!"l_{f}" f
    must (n == 1 && hh == 1) s!"{tag}: {f} defined {n} times, {hh} by hpl"

def diagAt (l : String) (file : FilePath) (tag : String) : Bool :=
  l.startsWith (file.toString ++ ":") &&
    let r := dropS (file.toString.length + 1) l
    let n := (r.toList.takeWhile fun c => c.isDigit || c == '?').length
    n > 0 && (dropS n r).startsWith (": " ++ tag)

def refused (h : H) (id : Option String) (frags : List String) (what : String) (file : Option FilePath := none) (line : String → Bool := fun _ => true) : IO Unit := do
  let tag := match id with | some i => s!"error[{i}] " | none => ""
  let diag (l : String) : Bool := (tag.isEmpty || has l tag) && line l && (match file with | some f => diagAt l f tag | none => true)
  must (h.code != 0 && frags.all (has h.text ·) && (lns h.text).any diag && !(← h.c.pathExists)) s!"{what} was not refused{(id.map (s!" with {·}")).getD ""}{(file.map (s!" at {·}")).getD ""}\n{h.text}"

end Harness.Drive
