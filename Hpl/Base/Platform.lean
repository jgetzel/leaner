module

public import Hpl.Base.Io

public section

namespace Hpl.Platform

private def groups : List String := ["console", "args", "pages", "arena", "clock", "random", "files", "env", "threads", "malloc"]

structure Platform where
  name : String
  provides : List String
  impl : String
  header : String

private def parseDesc (d : String) : Except String (String × List String) := do
  let ls := (d.splitOn "\n").map (fun l => ((l.splitOn "#").headD "").trimAscii.toString) |>.filter (· != "")
  let field (k : String) : Option (List String) := ls.findSome? fun l => match l.splitOn " " |>.filter (· != "") with
    | k' :: vs => if k' == k then some vs else none
    | [] => none
  let some [n] := field "platform" | throw "no 'platform NAME' line"
  let some gs := field "groups" | throw "no 'groups ...' line"
  if let some g := gs.find? (!groups.contains ·) then throw s!"unknown group {g} (known: {" ".intercalate groups})"
  return (n, gs)

def root? (app : System.FilePath) : Option System.FilePath :=
  app.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)

def rel : System.FilePath := System.FilePath.mk "runtime" / "platform"

def mimallocRel : System.FilePath := System.FilePath.mk "third-party" / "mimalloc-v3.4.5"

private def dir (io : Hpl.Io.Ctx) : IO System.FilePath := do
  if let some d ← io.getEnv "LEANER_PLATFORM_DIR" then return d
  let some root := root? io.app
    | throw (.userError "leaner: no platform directory (set LEANER_PLATFORM_DIR)")
  return root / rel

private def mimallocDir (io : Hpl.Io.Ctx) : IO System.FilePath := do
  let some root := root? io.app
    | throw (.userError s!"leaner: no {mimallocRel} directory")
  return root / mimallocRel

def find? (io : Hpl.Io.Ctx) (name : String) : IO (Except String Platform) := do
  let d ← dir io
  let rd (f : String) : IO (Option String) := do
    let p := d / f
    if ← (io.pathExists p) then return some (← io.readFile p) else return none
  let some desc ← rd s!"{name}.desc"
    | return .error s!"no platform {name} ({d}/{name}.desc does not exist)"
  let some impl ← rd s!"{name}.c" | return .error s!"{d}/{name}.c does not exist"
  let some header ← rd "hpl_plat.h" | return .error s!"{d}/hpl_plat.h does not exist"
  return (parseDesc desc).mapError (s!"{d}/{name}.desc: " ++ ·) |>.bind fun (n, gs) =>
    if n != name then .error s!"{d}/{name}.desc names the platform {n}" else .ok { name, provides := gs, impl, header }

def implRefs : List String := ["hpl_start"]

def allocProvides (alloc : String) (s : String) : Bool :=
  alloc == "mimalloc" && (s.startsWith "mi_" || s.startsWith "_mi_" || s.startsWith "__mi_" || ["lean_mi_theap_cache_init", "lean_g_tls"].contains s)

def allocRefs : List String :=
  ["hpl_span_take", "hpl_span_give", "hpl_mi_process_attach", "hpl_mi_process_detach", "hpl_mi_span", "hpl_mi_theap_key", "hpl_mi_theap_key_set",
   "hpl_mi_thread_end", "hpl_plat_clock_mono_ns", "hpl_plat_pages_commit", "hpl_plat_pages_decommit", "hpl_plat_page_size", "hpl_plat_pages_release",
   "hpl_plat_pages_reserve", "hpl_plat_random", "hpl_plat_write", "lean_g_tls", "lean_mi_theap_cache_init"]

def defines (p : Platform) : String :=
  s!"#define HPL_PLAT_NAME \"{p.name}\"\n" ++ String.join (p.provides.map fun g => s!"#define HPL_PLAT_HAS_{g.toUpper} 1\n")

private def mimallocFiles : List String :=
  ["include/mimalloc.h", "include/mimalloc/internal.h", "src/alloc.c", "src/alloc-aligned.c", "src/alloc-posix.c", "src/arena.c",
   "src/arena-meta.c", "src/bitmap.c", "src/heap.c", "src/init.c", "src/libc.c", "src/options.c", "src/os.c", "src/page.c",
   "src/page-map.c", "src/random.c", "src/stats.c", "src/theap.c", "src/threadlocal.c"]

def allocatorSources (d md : System.FilePath) : List System.FilePath :=
  mimallocFiles.map (fun (x : String) => md / x) ++ [d / "mimalloc-prim.c"]

private def label (labels : List (System.FilePath × System.FilePath)) (f : System.FilePath) : String :=
  (labels.findSome? fun (d, l) => (f.toString.dropPrefix? (d.toString ++ "/")).map fun r => (l / r.toString).toString).getD f.toString

private partial def expand (io : Hpl.Io.Ctx) (d : System.FilePath) (labels : List (System.FilePath × System.FilePath)) (f : System.FilePath) (seen : IO.Ref (Std.HashSet String)) (out : IO.Ref (Array String)) : IO Unit := do
  let key := f.normalize.toString
  if (← seen.get).contains key then return
  seen.modify (·.insert key)
  let name := label labels f
  out.modify (·.push s!"#line 1 \"{name}\"")
  let ls := ((← io.readFile f).splitOn "\n").toArray
  for h : i in [0:ls.size] do
    let l := ls[i]
    let t := l.trimAscii.toString
    let inc : Option String :=
      if t.startsWith "#include \"" then ((t.drop 10).toString.splitOn "\"").head?
      else if t.startsWith "#include <mimalloc" then ((t.drop 10).toString.splitOn ">").head?
      else none
    if t == "#pragma once" then out.modify (·.push "") else
    match inc with
    | some n =>
      let cands := [(f.parent.getD d) / n, d / "include" / n]
      match ← cands.findM? io.pathExists with
      | some p =>
        expand io d labels p seen out
        out.modify (·.push s!"#line {i + 2} \"{name}\"")
      | none => out.modify (·.push l)
    | none => out.modify (·.push l)

def allocatorText (io : Hpl.Io.Ctx) (alloc : String) : IO (Except String String) := do
  if alloc != "mimalloc" then return .ok ""
  let pd ← dir io
  let d ← mimallocDir io
  let srcs := allocatorSources pd d
  for f in srcs do
    unless ← (io.pathExists f) do return .error s!"{f} does not exist"
  let seen ← IO.mkRef ({} : Std.HashSet String)
  let out ← IO.mkRef (#[] : Array String)
  let labels := [(d, mimallocRel), (pd, rel)]
  for f in srcs do expand io d labels f seen out
  let glue ← io.readFile (pd / "mimalloc-glue.c")
  let glueName := label labels (pd / "mimalloc-glue.c")
  return .ok ("#ifdef __clang__\n#pragma clang attribute push (__attribute__((tls_model(\"local-exec\"))), apply_to = variable(is_thread_local))\n#endif\n" ++
    "\n".intercalate (← out.get).toList ++
    s!"\n#ifdef __clang__\n#pragma clang attribute pop\n#endif\n#line 1 \"{glueName}\"\n" ++ glue)

def allocatorNeeds (p : Platform) (alloc : String) : Option String :=
  if alloc == "platform" then (if p.provides.contains "malloc" then none else some "the group malloc")
  else if p.provides.contains "pages" || p.provides.contains "arena" then none else some "a group pages or arena"

end Hpl.Platform
