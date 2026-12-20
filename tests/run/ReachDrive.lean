import Leaner.Annot.Expect
import Hpl.Back.Live
import Hpl.Back.RtC
import Hpl.Back.Rt
import Hpl.Back.RtStart
import Hpl.Base.Platform
import Harness.Drive
open Harness.Base Harness.Drive System

def hdrDecls (c : FilePath) : IO (Array String) := do
  let ds := Hpl.Live.Hdr.table.decls
  let tgts := (lns (← IO.FS.readFile c)).filterMap fun l => match (l.splitOn " ").filter (· != "") with
    | ["#define", x, y] => if ds.contains x then some y else none
    | _ => none
  return ds ++ tgts.toArray

def fnSyms (o : FilePath) (split : Bool) : IO (Array String) := do
  if split then
    let r ← ok (← exec "readelf" #["-sW", o.toString]) s!"readelf {o}"
    return ((lns r.out).filterMap fun l =>
      match (l.splitOn " ").filter (· != "") with
      | [_, _, _, "FUNC", b, "DEFAULT", ndx, n] => if (b == "GLOBAL" || b == "WEAK") && ndx != "UND" then some n else none
      | _ => none).toArray
  let r ← ok (← exec "nm" #["--defined-only", "--extern-only", o.toString]) s!"nm {o}"
  return ((lns r.out).filterMap fun l => match (l.splitOn " ").filter (· != "") with
    | [_, t, n] => if t == "T" || t == "W" then some n else none
    | _ => none).toArray

def defined (o : FilePath) : IO (Array String) := do
  let r ← ok (← exec "nm" #["--defined-only", o.toString]) s!"nm {o}"
  return ((lns r.out).filterMap fun l => match (l.splitOn " ").filter (· != "") with
    | [_, _, n] => some n
    | _ => none).toArray

def abi : Array String :=
  let ks := Hpl.Rt.table.fold (fun a k _ => a.push k) #[]
  ks ++ (Hpl.RtStart.renames ++ Hpl.RtStart.applyRenames ++ Hpl.RtStart.taskRenames).filterMap fun (l, h) => if ks.contains l then some h else none

def platform (s : String) : Bool := s.startsWith "hpl_plat_" || Hpl.Platform.implRefs.contains s || Hpl.Platform.allocRefs.contains s

def root (s : String) : Bool := s == "main" || s == "hpl_link_closed" || has s "_hpl_uncaught" || has s "___hpl__uncaught"

def rtSyms : Array String :=
  let cfgs := [true, false].flatMap fun main => [true, false].flatMap fun chunked => [Hpl.RtC.Alloc.mimalloc, .platform, .hpl].map fun alloc =>
    ({ main, chunked, alloc, abort := false, groups := ["console", "args", "pages", "clock", "random", "files", "env", "threads", "malloc"], wrapped := [] } : Hpl.RtC.Cfg)
  (cfgs.flatMap fun k => (Hpl.RtC.tops k).flatMap Hpl.C.Top.syms).toArray

@[expect script "{dir}", msg "^ok: Reach: "]
def main (args : List String) : IO UInt32 := finish "Reach" do
  let d ← fresh args.head!
  let hg := Hpl.Live.Hdr.table
  must (["lean_alloc_small_object", "lean_alloc_ctor_memory", "lean_dec_ref", "lean_ctor_set"].all fun n => hg.edges.any (·.1 == n)) s!"lean.h's inline functions have no edges in the liveness header graph ({hg.edges.size} edges)"
  let cfgs : List (String × Array String) := [("lean", #["--runtime", "lean"]), ("hplA", #["--runtime", "leaner", "--allocator", "leaner"]),
    ("hplM", #["--runtime", "leaner", "--allocator", "mimalloc"])]
  let mut n := 0
  for (p, f) in [("hello", "tests/run/ReachHello.lean"), ("multi", "tests/run/ReachMulti.lean")] do
    let mut ref : Option R := none
    let mut own : Array String := #[]
    for (dev, (k, rt)) in [false, true].flatMap (fun d => cfgs.map (d, ·)) do
      for split in [false, true] do
        let tag := s!"{p}-{k}{if split then "-split" else ""}{if dev then "-dev" else ""}"
        let sd := d / tag
        IO.FS.createDirAll sd
        let h ← hplOk sd tag f ((if dev then #["-O1"] ++ (if k == "lean" then #[] else #["-Z", "allow-rt"]) else #[]) ++ rt ++ (if split then #["--split", "3"] else #[]))
        let parts := ((← sd.readDir).filter fun e => e.fileName.startsWith s!"{tag}.part" && e.fileName.endsWith ".c").map (·.path)
        let hdr ← hdrDecls h.c
        let mut objs := #[]
        for c in #[h.c] ++ parts.qsort (·.toString < ·.toString) do
          let o := c.withExtension "o"
          let r ← exec "leanc" #["--lto=0", "-O0", "-DNDEBUG", "-Wunused-function", "-Wunneeded-internal-declaration", "-c", c.toString, "-o", o.toString]
          must (r.code == 0) s!"{tag}: leanc {c}: exit {r.code}\n{tailOf r.err}"
          let ws := (lns r.err).filter fun l => (has l "warning: unused function" || has l "unneeded internal declaration") && !has l "mimalloc"
          must ws.isEmpty s!"{tag}: {c} has unused static functions or declarations in hpl's text\n{"\n".intercalate ws}"
          let gs ← fnSyms o split
          let bad := if !dev then #[] else gs.filter fun s => !root s && !hdr.contains s && !rtSyms.contains s && !abi.contains s && !platform s && (k != "hplM" || own.contains s)
          must bad.isEmpty s!"{tag}: {c} defines global functions that are not roots: {bad.toList}"
          if k == "hplA" && !split && dev then own := own ++ (← defined o)
          if k == "hplM" && c == h.c then
            let sec ← ok (← exec "readelf" #["-SW", o.toString]) s!"readelf -S {o}"
            must (has sec.out ".init_array" && (← defined o).contains "hpl_mi_process_attach") s!"{tag}: mimalloc's constructor is not in .init_array"
          objs := objs.push o
          n := n + 1
        let bin := sd / tag
        linkOk objs bin
        let r ← run bin
        match ref with
        | none => ref := some r
        | some a => same a r s!"{tag} against {p}-lean"
  return s!"{n} C files of two programs under both runtimes, both allocators, --split 3, release and dev (-O1): no unused static function or declaration in hpl's text, in dev every global function a root or a name lean.h declares, mimalloc's constructor in .init_array, each binary's output the same"
