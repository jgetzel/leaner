import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def wraps : List String := ["lean_register_external_class", "lean_mk_string", "lean_array_push", "lean_dec_ref_cold", "lean_apply_1", "lean_apply_2", "lean_apply_n", "lean_apply_m", "lean_mk_io_user_error", "lean_initialize_thread", "lean_finalize_thread", "lean_obj_once_cold", "lean_uint8_once_cold", "lean_uint16_once_cold", "lean_uint32_once_cold", "lean_uint64_once_cold", "lean_usize_once_cold", "lean_float32_once_cold", "lean_float_once_cold", "lean_float_of_bits", "lean_float_to_bits", "lean_float_isnan", "lean_float_isinf", "lean_float_isfinite", "lean_float32_of_bits", "lean_float32_to_bits", "lean_float32_isnan", "lean_float32_isinf", "lean_float32_isfinite"]

def lineHas (s : String) (pre post : String) : Bool := hasLine s fun l => l.startsWith pre && l.endsWith post

def mapDefs (map : String) : List (String × String) :=
  ((lns map).foldl (init := ([], "")) fun (acc, cur) l =>
    let rest := (l.drop 49).toString
    if rest.startsWith "                " then ((rest.trimAscii.toString, cur) :: acc, cur)
    else if rest.startsWith "        " then (acc, ((rest.trimAscii.toString.splitOn ":(").headD ""))
    else (acc, cur)).1

@[expect script "{dir}", msg "^ok: FfiC: "]
def main (args : List String) : IO UInt32 := finish "FfiC" do
  let d ← fresh args.head!
  let f := "tests/ffi/FfiC.lean"
  let fo := d / "ffic.o"
  let dbgo := d / "fficdbg.o"
  let unopt := d / "fficdbg0.o"
  let ro := d / "refuse.o"
  discard <| ok (← exec "leanc" #["-O2", "-DNDEBUG", "-c", "tests/ffi/ffic.c", "-o", fo.toString]) "ffic.c"
  discard <| ok (← exec "leanc" #["-O2", "-c", "tests/ffi/ffic.c", "-o", dbgo.toString]) "ffic.c without NDEBUG"
  discard <| ok (← exec "leanc" #["-O0", "-c", "tests/ffi/ffic.c", "-o", unopt.toString]) "ffic.c without NDEBUG at -O0"
  discard <| ok (← exec "leanc" #["-O2", "-c", "tests/ffi/ffic_refuse.c", "-o", ro.toString]) "ffic_refuse.c"
  let lib ← arch d "libffic.a" #[fo, ro]
  let libdbg ← arch d "libfficdbg.a" #[dbgo, ro]
  let rt := #["--runtime", "leaner", "-Z", "allow-rt"]
  let lean ← hplOk d "lean" f #["--runtime", "lean"]
  let hh ← hplOk d "hpl" f (rt ++ #["--explain", "--ffi", lib.toString])
  let dbg ← hplOk d "dbg" f (rt ++ #["--explain", "--ffi", libdbg.toString])
  let dbg0 ← hplOk d "dbg0" f (rt ++ #["--explain", "--ffi", unopt.toString])
  let plat ← hplOk d "plat" f (rt ++ #["--allocator", "platform", "--ffi", lib.toString])
  let link (h : H) : IO (Array String) := return words (← IO.FS.readFile (h.c.withExtension "link"))
  let hl ← link hh
  let dl ← link dbg
  let dl0 ← link dbg0
  let pl ← link plat
  let lo ← cc lean.c
  linkOk #[lo] (d / "lean") #[lib.toString]
  linkOk #[← cc hh.c] (d / "hpl") (#[lib.toString] ++ hl)
  linkOk #[← cc dbg.c] (d / "dbg") (#[libdbg.toString] ++ dl)
  linkOk #[← cc dbg0.c] (d / "dbg0") (#[unopt.toString] ++ dl0)
  linkOk #[← cc plat.c] (d / "plat") (#[lib.toString] ++ pl)
  let l ← runRaw d "lean" (d / "lean")
  let lt := l.text
  must (l.code == 0 && hasLn lt "adder 1500 1900 [1170, 1270, 1370] [1210, 1430]" && hasLine lt (fun x => x.startsWith "objs " && x.endsWith " scalar") && hasLn lt "thread 2340" && hasLine lt (fun x => x.startsWith "once once " && x.endsWith " runs 8 persistent 1 race 8/8 runs 2") && hasLn lt "caught boom") s!"--runtime lean did not run tests/ffi/FfiC.lean to its end\n{lt}{l.etext}"
  for v in ["hpl", "dbg", "dbg0", "plat"] do
    sameRaw l (← runRaw d v (d / v)) s!"--runtime lean and --runtime leaner --ffi ({v})"
  for w in wraps do
    must (hl.contains s!"-Wl,--wrap={w}") s!"{w} is not wrapped to hpl's provider\n{hl}"
  must (dl.contains "-Wl,--wrap=lean_notify_assert") s!"the C built without NDEBUG does not get lean_notify_assert from hpl\n{dl}"
  must (dl0.contains "-Wl,--wrap=lean_notify_assert") s!"missing assertion wrapper at -O0\n{dl0}"
  for h in [dbg, dbg0] do
    must (has h.text " sym=lean_notify_assert area=panic provider=hplrt users=1") s!"unreported assertion provider\n{h.text}"
  for s in ["lean_mk_string area=string", "lean_array_push area=array"] do
    must (hasLine hh.text (fun x => x.startsWith "tests/ffi/FfiC.lean:1 rt " && has x s!"libffic.a(ffic.o) sym={s} provider=hplrt users=1" && x.endsWith "users=1") && !(has hh.text "refuse.o")) s!"no record of the C's wrapped need {s}, or the member nothing needs was read\n{hh.text}"
  let fromLean (s : String) : Bool := hasLine hh.text fun x => has x s!" sym={s} " && has x "linked from Lean's runtime (-Z allow-rt)"
  let pd := d / "plain"
  IO.FS.createDirAll pd
  let plain (src : FilePath) : IO FilePath := do
    let o := pd / (src.fileName.getD "x.c" |>.replace ".c" ".o")
    discard <| ok (← exec "leanc" #["--lto=0", "-O2", "-DNDEBUG", "-c", src.toString, "-o", o.toString]) s!"leanc --lto=0 {src}"
    return o
  let fo0 ← plain "tests/ffi/ffic.c"
  let lib0 ← arch d "libffic0.a" #[fo0]
  let ho0 ← plain hh.c
  let lo0 ← plain lean.c
  let nm ← exec "nm" #["-u", fo0.toString]
  let undef := (lns nm.out).filterMap fun l => match words l with | #["U", s] => some s | _ => none
  must (nm.code == 0 && undef.contains "lean_mk_string") s!"nm -u {fo0} does not list lean_mk_string\n{nm.out}{nm.err}"
  let fromRt (tag : String) (obj : FilePath) (args : Array String) : IO (List String) := do
    let m := d / s!"{tag}.map"
    discard <| ok (← exec "leanc" (#["--lto=0", obj.toString, lib0.toString, "-o", (d / tag).toString] ++ args ++ #[s!"-Wl,-Map={m}"])) s!"link {tag}"
    let defs := mapDefs (← IO.FS.readFile m)
    for s in undef do
      if args.contains s!"-Wl,--wrap={s}" then
        let owner := defs.lookup s!"__wrap_{s}"
        must (owner == some obj.toString) s!"expected {obj} to supply __wrap_{s}, got {owner}"
    return undef.filterMap fun s =>
      let t := if args.contains s!"-Wl,--wrap={s}" then s!"__wrap_{s}" else s
      match defs.find? (·.1 == t) with
      | some (_, f) => if (has f "/libleanrt.a(" || has f "/libInit.a(") && !fromLean s then some s!"{s} {f}" else none
      | none => none
  let pulled ← fromRt "wrapped" ho0 hl
  must pulled.isEmpty s!"the C's object takes a name hpl provides from a member of libleanrt or libInit\n{pulled}"
  let up ← fromRt "unwrapped" lo0 #[]
  must (["lean_mk_string", "lean_array_push"].all fun s => up.any (·.startsWith s!"{s} ")) s!"with --runtime lean the check does not see the C's object take lean_mk_string and lean_array_push from Lean's runtime\n{up}"
  let rf ← hpl d "refuse" f (rt ++ #["--ffi", lib.toString, "--ffi", ro.toString])
  must (rf.code != 0 && !(← rf.c.pathExists) && !(← (rf.c.withExtension "link").pathExists) && hasLine rf.text (fun x => x.startsWith s!"tests/ffi/FfiC.lean:1 rt {ro} sym=lean_io_process_get_pid area=io provider=none users=1: the runtime's C, no provider")) s!"C that needs a name hpl does not provide was not a compile error naming the object, or something was written\n{rf.text}"
  let us ← hpl d "usage" f #["--runtime", "lean", "--ffi", lib.toString]
  must (us.code == 2 && has us.text "is a setting of --runtime leaner") s!"--ffi without --runtime leaner is no usage error\n{us.text}"
  return "lean.h FFI C under --runtime leaner --ffi prints Lean's bytes under both allocators and without NDEBUG; its needs are records naming the object, hpl's providers wrapped with no libleanrt/libInit member for them; an unneeded member is not read; a need with no provider refuses and writes nothing"
