module

import Gear.Graph
public import Std.Data.HashSet.Basic
public import Hpl.Back.Live
import Hpl.Back.RtTable
open Gear

public section

namespace Hpl.Rt
open Std

def areas : List String :=
  ["apply", "alloc", "rc", "nat-int", "hash", "string", "array", "thunk", "task", "st-ref", "panic", "init", "io", "mem-libc", "c++-std",
   "math-libc", "lean-other", "other"]

private def tables : HashMap String (String × String) × Array String := Id.run do
  let mut m : HashMap String (String × String) := {}
  let mut cpp := #[]
  for l in RtTable.text.splitOn "\n" do
    match l.splitOn "\t" with
    | [k, s, a, p] =>
      if k == "S" || k == "C" then m := m.insert s (a, p)
      if k == "C" then cpp := cpp.push s
    | _ => pure ()
  return (m, cpp)

def table : HashMap String (String × String) := tables.1

def needsCpp (refs : HashSet String) : Bool := tables.2.any refs.contains

structure Rec where
  sym : String
  area : String
  provider : String
  users : Array String
  ffi : Bool := false
  via : Option String := none
  deriving Inhabited

def records (ds : Array Live.Def) (unit : String → Bool) (lean : String → Array String)
    (ren : String → Option String) (provider : String → Option (String × String)) :
    Array Rec := Id.run do
  let mut refs : HashMap String (Array String) := {}
  let mut order : Array String := #[]
  let mut roots : HashSet String := {}
  for d in ds do
    match refs[d.name]? with
    | some rs => refs := refs.insert d.name (rs ++ d.refs)
    | none => refs := refs.insert d.name d.refs; order := order.push d.name
    if d.root then roots := roots.insert d.name
  let seen := Graph.reach (refs.fold (fun m k v => m.insert k v.toList) {}) roots.toList
  let isUnit (x : String) := roots.contains x || unit x
  let mut users : HashMap String (Array String) := {}
  let mut vias : HashMap String (Option String) := {}
  let mut syms : Array String := #[]
  for u in order do
    unless seen.contains u && isUnit u do continue
    let mut vis : HashSet (String × Bool) := ({} : HashSet (String × Bool)).insert (u, false)
    let mut need : HashMap String (Option String) := {}
    let mut st : Array (String × Option String) := (refs.getD u #[]).map (·, none)
    while !st.isEmpty do
      let (r, via) := st.back!
      st := st.pop
      if vis.contains (r, via.isSome) then continue
      vis := vis.insert (r, via.isSome)
      match refs[r]? with
      | some rs => unless isUnit r do st := st ++ rs.map (·, via)
      | none =>
        match ren r with
        | some t => st := st.push (t, via)
        | none =>
          if (provider r).isSome then
            if via.isNone || !need.contains r then need := need.insert r via
          else st := st ++ (lean r).map (·, via.orElse fun _ => some r)
    for (s, via) in need.toArray.qsort (·.1 < ·.1) do
      match users[s]? with
      | some us => users := users.insert s (us.push u); vias := vias.insert s (if via.isNone then none else vias.getD s via)
      | none => users := users.insert s #[u]; vias := vias.insert s via; syms := syms.push s
  let idx (a : String) : Nat := areas.idxOf a
  let rs := syms.map fun s =>
    let (a, p) := (provider s).getD ("other", "none")
    ({ sym := s, area := a, provider := p, users := users.getD s #[], via := vias.getD s none } : Rec)
  return rs.qsort fun x y => idx x.area < idx y.area || (idx x.area == idx y.area && x.sym < y.sym)

def cStdout : Std.HashSet String :=
  .ofList ["stdout", "printf", "__printf_chk", "vprintf", "__vprintf_chk", "puts", "putchar", "putchar_unlocked", "_ZSt4cout"]

def partialOk (r : Rec) : Bool :=
  r.provider != "none" &&
    (["apply", "alloc", "rc", "nat-int", "hash", "string", "st-ref", "mem-libc", "math-libc"].contains r.area ||
     (r.area == "array" && !["lean_array_get_panic", "lean_array_set_panic"].contains r.sym) ||
     (r.area == "lean-other" && r.provider == "hplrt") ||
     ["lean_io_mono_ms_now", "lean_io_mono_nanos_now"].contains r.sym)

def summaryLine (rs : Array Rec) : String :=
  s!"rt n={rs.size}" ++ String.join (areas.map fun a => s!" {a}={(rs.filter (·.area == a)).size}")

def reason (r : Rec) : String :=
  let stage := match r.area, r.provider with
    | "alloc", "emitted" => "the heartbeat count stays a thread-local add the emitter writes (§3)"
    | "init", _ => "hpl's start-up replaces the runtime's (§7)"
    | "alloc", "alloc" => "the allocator's entry points, which the module of `main` defines for the whole program with the provider --allocator names (§Allocator); it does not define this one"
    | "rc", _ => "the generic release and the count's cold paths in Hpl/Back/RtC.lean"
    | "apply", _ => "emitted with the program: lean_apply_N (§6)"
    | "nat-int", _ => "big Nat and Int as Lean in HplRt (§1)"
    | "thunk", _ | "st-ref", _ | "task", _ => "tasks, Thunk and Ref without Lean's task manager (§4)"
    | "io", "none" => if r.ffi && cStdout.contains r.sym
        then "C's stdout through stdio: a buffer apart from hpl's stdout, so the two would interleave in another order than under --runtime lean (§6)"
        else "not in the mode: processes, sockets, Std.Async, signals and DNS have no provider (§5)"
    | "io", _ => "the platform's IO and handles in HplRt (§5)"
    | "panic", _ => "a message on the console and the platform's abort (§1)"
    | "string", _ | "array", _ | "hash", _ => "Lean in HplRt over the reserve primitive (§1)"
    | _, "none" => "no provider in --runtime leaner"
    | _, _ => "no stage of §9"
  let base :=
    if r.provider == "none" then s!"the runtime's C, no provider: {stage}"
    else if r.area == "alloc" && r.provider == "alloc" then s!"the runtime's C, provider alloc: {stage}"
    else if r.provider == "emitted" then s!"the runtime's C: hpl writes its own only where its code needs it, and wrote none into this C: {stage}"
    else s!"the runtime's C, provider {r.provider} not built yet: {stage}"
  match r.via with
  | some x => s!"{base}; reached only through {x}, Lean's compiled code, which hpl did not compile"
  | none => base

end Hpl.Rt
