import Leaner.Annot.Expect
import Harness.Drive
import Lean.Data.Json
open Harness.Base Harness.Drive System Lean

def pins : List (String × Nat × Nat × Nat) := [
  ("real/BytecodeVM", 3, 62, 1), ("real/Csv", 3, 56, 2), ("real/Deriv", 0, 45, 0), ("real/Dijkstra", 0, 50, 1), ("real/Interp", 4, 70, 5),
  ("real/Json", 1, 62, 1), ("real/Kruskal", 0, 52, 1), ("real/Pretty", 1, 45, 0), ("real/Queens", 1, 43, 0), ("real/Ray", 0, 62, 1),
  ("real/Regex", 1, 52, 2), ("real/Rules", 1, 44, 0), ("real/Sim", 0, 44, 0), ("real/TextStats", 1, 49, 0), ("real2/Formula", 0, 68, 3),
  ("real2/Import", 0, 64, 4), ("real2/Json", 0, 81, 12), ("real2/Lift", 0, 52, 1), ("real2/SyncPull", 2, 65, 5)]

def count (text pre : String) : Option Nat :=
  (lns text).findSome? fun l => if l.startsWith pre then ((l.drop pre.length).takeWhile Char.isDigit).toString.toNat? else none

def chunks {α} (xs : List α) (n : Nat) : List (List α) :=
  if n == 0 then [xs] else (List.range ((xs.length + n - 1) / n)).map fun i => (xs.drop (i * n)).take n

def bad (text : String) : Bool := hasLine text fun l => has l " open-init " || has l " class=lib_const " || has l " class=own_const "

@[expect script "{dir}", msg "^ok: ClosedWorldPins: "]
def main (args : List String) : IO UInt32 := finish "ClosedWorldPins" do
  let d0 ← fresh args.head!
  let d ← if d0.isAbsolute then pure d0 else pure ((← IO.currentDir) / d0)
  let cwd ← IO.currentDir
  let width := ((← suiteOption "jobs").bind String.toNat?).getD 4
  let mut lower : List String := []
  for chunk in (chunks pins (max 1 (width / 2))) do
    let jobs ← chunk.mapM fun (p, k, _, _) => do
      let s := (p.splitOn "/").head!
      let f := (p.splitOn "/").getLast!
      let root := cwd / "tests" / "corpus" / s / "lean"
      let tag := s!"{s}-{f}"
      let a ← IO.asTask (hplAt root (d / s!"{tag}.c") s!"{f}.lean" #["--runtime", "lean", "--explain", if k == 0 then "--closed" else "--strict"])
      let b ← IO.asTask (hplAt root (d / s!"{tag}.hpl.c") s!"{f}.lean" #["--runtime", "leaner", "-Z", "allow-rt", "--explain"])
      return (a, b)
    for ((p, k, rk, hk), (a, b)) in chunk.zip jobs do
      let ha ← IO.ofExcept (← IO.wait a)
      let hb ← IO.ofExcept (← IO.wait b)
      let n? := count ha.text "closed n="
      must n?.isSome s!"no closed line for tests/corpus/{p}.lean (the build failed?)\n{ha.text}"
      let n := n?.get!
      must (n ≤ k) s!"tests/corpus/{p} has {n} open edges, pinned {k} (a new one is a regression)\n{(lns ha.text).filter (has · " open-")}"
      if n != k then lower := lower ++ [s!"{p} open {n}/{k}"]
      must (!bad ha.text) s!"tests/corpus/{p} has an init, lib_const or own_const record\n{(lns ha.text).filter (has · " open-")}"
      must (ha.code == 0 && (← ha.c.pathExists)) s!"Lean runtime build failed for tests/corpus/{p}\n{ha.text}"
      let rn? := count ha.text "rt n="
      must rn?.isSome s!"no rt line for tests/corpus/{p}.lean\n{ha.text}"
      must (rn?.get! ≤ rk) s!"tests/corpus/{p} takes {rn?.get!} symbols from Lean's runtime, pinned {rk}\n{(lns ha.text).filter (has · " rt ")}"
      if rn?.get! != rk then lower := lower ++ [s!"{p} rt {rn?.get!}/{rk}"]
      let hn? := count hb.text "rt n="
      must (hn?.isSome && (← hb.c.pathExists) && (hasLine hb.text fun l => l.startsWith "rt n=" && has l " alloc=0 rc=0 " && has l " panic=0 init=0 io=0 ")) s!"tests/corpus/{p} under --runtime leaner keeps a record of the allocator, the counts, start-up, panics or the console, or did not build\n{hb.text}"
      must (hn?.get! ≤ hk) s!"tests/corpus/{p} under --runtime leaner takes {hn?.get!} symbols from Lean's runtime, pinned {hk}"
      if hn?.get! != hk then lower := lower ++ [s!"{p} rt-hpl {hn?.get!}/{hk}"]
      must (!bad hb.text) s!"tests/corpus/{p} under --runtime leaner has an init, lib_const or own_const record"
  for p in ["real/Deriv", "real/Sim"] do
    let s := (p.splitOn "/").head!
    let f := (p.splitOn "/").getLast!
    let h ← hplAt (cwd / "tests" / "corpus" / s / "lean") (d / s!"{s}-{f}.fx.c") s!"{f}.lean" #["--runtime", "leaner", "--platform", "fixed"]
    must (h.code == 0) s!"tests/corpus/{p}, at 0 open edges and 0 runtime symbols, is refused by --runtime leaner --platform fixed\n{h.text}"
  return s!"bench/real and real2 counts (open edges, rt symbols, rt symbols under --runtime leaner) at most their pins; pins to lower: {lower}"
