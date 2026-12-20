import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def bt : String := "`"

def decls : List String := ["ioTest", "ptrTest", "mkVtx", "scaleUnique", "scaleShared", "frames", "ownedRead", "mixedTest", "axpyTest"]

def checkScaling (d : FilePath) (c : String) : IO Unit := do
  let mut unique := false
  let mut loop := false
  for block in (c.splitOn "/* hpl: ").drop 1 do
    let name := (block.takeWhile (· != ' ')).toString
    let frames := name == "frames" || has name "._at_.frames."
    unless frames || name == "scaleUnique" || name.startsWith "scaleUnique." do continue
    let scales := has block "hpl_ffi_vtx_scale("
    let repeats := frames && has block "while ("
    unless scales || repeats || name == "frames" do continue
    if repeats then
      must scales s!"FFI: {name} does not call hpl_ffi_vtx_scale directly"
    must (!(← grepQ d "hpl_[as][0-9]+_((un)?boxm?|excl)\\(|(lean|hpl)_(copy|alloc)|memcpy\\(" block)) s!"FFI: {name} converts or copies around its C call"
    unique := unique || !frames
    loop := loop || repeats
  must unique "FFI: scaleUnique does not call hpl_ffi_vtx_scale directly"
  must loop "FFI: no scaling loop in frames"

def norm (l : String) : String :=
  let a := if l.endsWith "`" then (l.splitOn "; the header has `").head! else l
  if a.endsWith ")" && has a " (the compiler: " then (a.splitOn " (the compiler: ").head! else a

def rejs : List (String × String × Array String × String) := [
  ("natField", "field `n : Nat` has no C representation", #["--decl", "f"], "import Leaner.Annot.CLayout\n@[c_layout] structure P where\n  x : Float32\n  n : Nat\ndef f (x : UInt64) : UInt64 := x + 1\n"),
  ("natParam", "parameter `n : Nat` has no C representation", #["--decl", "f"], "import Leaner.Annot.CLayout\n@[extern \"g_lean\", c_ffi g] opaque g (n : Nat) : UInt32\ndef f (n : Nat) : UInt32 := g n + 1\n"),
  ("strResult", "Lean cannot own a string C made; return a Leaner.CPtr", #["--decl", "f"], "import Leaner.Annot.CLayout\n@[extern \"g_lean\", c_ffi g] opaque g (x : UInt32) : String\ndef f (x : UInt32) : String := g x\n")]

def ctext (s : String) : String := s.replace "`" bt

@[expect script "{dir}", msg "^ok: FFI: "]
def main (args : List String) : IO UInt32 := finish "FFI" do
  let d ← fresh args.head!
  let hpl := ".lake/build/bin/leaner"
  discard <| ok (← exec hpl #["--c-header", (d / "ffi.h").toString, "tests/ffi/FFI.lean"]) "leaner --c-header tests/ffi/FFI.lean"
  discard <| ok (← exec "leanc" #["-O3", "-c", s!"-I{d}", "tests/ffi/ffi.c", "-o", (d / "ffi.o").toString]) "leanc ffi.c"
  discard <| ok (← exec "leanc" #["-c", "tests/shared/annot_stub.c", "-o", (d / "annot_stub.o").toString]) "leanc annot_stub.c"
  discard <| ok (← exec "leanc" #["-c", "tests/Harness/live.c", "-o", (d / "live.o").toString]) "leanc live.c"
  let lib := (← exec "lean" #["--print-prefix"]).out.trimAscii.toString ++ "/lib/lean/libmimalloc_paranoid.a"
  let objs := #[d / "live.o", d / "ffi.o", d / "annot_stub.o"]
  let rc := d / "ref.c"
  discard <| ok (← exec "lean" #["-c", rc.toString, "tests/ffi/FFI.lean"]) "lean -c FFI"
  linkOk (#[← cc rc] ++ objs) (d / "ref") #[lib]
  let h ← hplOk d "hpl" "tests/ffi/FFI.lean" ((decls.flatMap fun x => ["--decl", x]).toArray ++ #["--runtime", "lean", "-Z", "allow-boxed"])
  linkOk (#[← cc h.c] ++ objs) (d / "hplbin") #[lib]
  let raw ← IO.FS.readFile h.c
  let hc := joinFns raw
  emittedOnce "FFI" raw decls
  let ref ← runRaw d "refr" (d / "ref")
  let hr ← runRaw d "hplr" (d / "hplbin")
  must (ref.code == hr.code && ref.out == hr.out) s!"FFI: outputs differ\n{ref.text}\n---\n{hr.text}"
  must (stripLive ref.etext == stripLive hr.etext) s!"FFI: stderr differs\n{ref.etext}\n---\n{hr.etext}"
  must (hasLn hr.text "layout errors 0") "FFI: C sees another layout"
  must (hasLn hr.etext "inplace unique true" && hasLn hr.etext "inplace shared false") "FFI: a unique array was not updated in place, or a shared one was"
  must (← grepQ d "^static inline lean_object\\* hpl_ffi_vtx_scale\\(lean_object\\* a0, float a1\\) \\{ a0 = hpl_a[0-9]+_excl\\(a0\\); hpl_cf_vtx_scale\\(\\(struct Vtx\\*\\)lean_sarray_cptr\\(a0\\), lean_sarray_size\\(a0\\), a1\\); return a0; \\}$" hc) "FFI: hpl_ffi_vtx_scale is not a direct call on the array's elements"
  checkScaling d raw
  must (has hc "typedef struct Vtx hpl_s" && has hc "_Static_assert(sizeof(struct Vtx) == 20") "FFI: hpl's C does not use the asserted C definition of Vtx"
  for (nm, want, extra, src) in rejs do
    let f := d / s!"{nm}.lean"
    IO.FS.writeFile f src
    let c := d / s!"{nm}.c"
    let r ← exec hpl (#[f.toString, "-o", c.toString] ++ extra)
    refused { code := r.code, text := r.out ++ r.err, c } none [ctext want] s!"FFI: {nm}"
  let ch ← exec hpl #["--c-header", (d / "natField.h").toString, (d / "natField.lean").toString]
  must (ch.code != 0) "FFI: --c-header accepted a Nat field"
  IO.FS.writeFile (d / "Elab.lean") "import Leaner.Annot.CLayout\n@[c_layout] structure Bad where\n  n : Nat\n@[extern \"g_lean\", c_ffi g] opaque g (n : Nat) : UInt32\n@[c_ffi h, extern \"h_lean\"] opaque h (xs : Array Bool) : Unit\n@[c_layout] structure Ok where\n  x : Float\n  h : x = x\n@[extern \"k_lean\", c_ffi k] opaque k (o : Ok) (b : ByteArray) (u : Unit) : IO UInt8\n"
  let el ← exec "lean" #[(d / "Elab.lean").toString]
  must (el.code != 0) "FFI: bad annotations elaborated"
  let et := el.out ++ el.err
  must ((← grepN d ": error: leaner: " et) == 3 && has et (ctext "Elab.lean:2:2: error: leaner: @[c_layout] structure `Bad`: field `n : Nat`") && has et (ctext "parameter `n : Nat`") && has et (ctext "parameter `xs : Array.{0} Bool`")) s!"FFI: elaboration errors: {et}"
  for l in ["uint32_t hpl_ffi_str_len(lean_object* a0) { uint32_t r = hpl_cf_str_len(lean_string_cstr(a0)); return r; }", "uint32_t hpl_ffi_str_sum(lean_object* a0, size_t a1) { uint32_t r = hpl_cf_str_sum(lean_string_cstr(a0), a1); hpl_dec(a0); return r; }", "uint32_t hpl_ffi_ref_i(uint16_t a0) { uint32_t r = hpl_cf_ref_i((const void*)&a0); return r; }", "float hpl_ffi_nolen_sum(lean_object* a0, size_t a1) { float r = hpl_cf_nolen_sum((const void*)lean_sarray_cptr(a0), a1); return r; }", "lean_object* hpl_ffi_out_div(uint32_t a0, uint32_t a1, uint32_t a2) { uint8_t r = hpl_cf_out_div(a0, a1, (void*)&a2); return hpl_ffi_pair(lean_box(r), lean_box_uint32(a2)); }", "lean_object* hpl_ffi_bytes_tick(lean_object* a0) { a0 = lean_sarray_ensure_exclusive(a0); hpl_cf_bytes_tick((uint8_t*)lean_sarray_cptr(a0), lean_sarray_size(a0)); return a0; }"] do
    must (has hc s!"static inline {l}") s!"FFI: hpl's C lacks: {l}"
  let hh ← IO.FS.readFile (d / "ffi.h")
  must (has hh "float ref_sum(const void* v, uint32_t n);" && has hh "uint32_t out_two(int16_t x, void* lo, void* hi);" && has hh "void nolen_fill(void* bs, size_t n, uint8_t k);" && has hh "typedef struct Buf { size_t p; uint32_t n; } Buf;" && ((lns hh).filter (·.startsWith "float ref_sum(")).length == 1) "FFI: header prototypes of the pointer forms"
  let al ← exec hpl #["tests/ffi/FFI.lean", "-o", (d / "all.c").toString, "--strict", "-Z", "allow-boxed"]
  must (al.code == 0) s!"FFI: --strict refuses the module: {tailOf (al.out ++ al.err)}"
  IO.FS.createDirAll (d / "InitUnboxed")
  let iu ← exec hpl #["tests/ffi/InitUnboxed.lean", "-o", (d / "InitUnboxed/all.c").toString]
  must (iu.code == 0) s!"InitUnboxed: hpl refuses the module: {tailOf (iu.out ++ iu.err)}"
  let cc' ← exec hpl #["--check-header", "tests/ffi/ffi_check.h", "tests/ffi/FfiCheck.lean"]
  must (cc'.code != 0) "FFI: --check-header accepted tests/ffi/FfiCheck.lean"
  let got := "\n".intercalate ((lns cc'.out).map norm)
  let want ← IO.FS.readFile "tests/ffi/FfiCheck.expected"
  must (got == want) s!"FFI: --check-header records differ from tests/ffi/FfiCheck.expected:\n{got}\n---\n{want}"
  must (has cc'.out (ctext "error[ffi.header] ckConfigInit @[c_ffi ck_config_init]: the result (`Leaner.CPtr`): hpl takes `size_t`, which needs a pointer (any type) or size_t; the header has `ck_config`") && has cc'.err "leaner: --check-header: 12 of 24 @[c_ffi] declaration(s) disagree with tests/ffi/ffi_check.h") s!"FFI: --check-header message: {cc'.err}"
  let lc ← exec hpl #["tests/ffi/FfiCheck.lean", "-o", (d / "libc.c").toString, "--decl", "useMalloc"]
  must (lc.code == 0) s!"FFI: hpl refuses c_ffi malloc\n{lc.out}{lc.err}"
  let lo ← exec "leanc" #["-c", (d / "libc.c").toString, "-o", (d / "libc.o").toString]
  must (lo.code == 0 && !(has (lo.out ++ lo.err) "malloc")) s!"FFI: hpl's C of c_ffi malloc does not compile: {lo.err}"
  return "C layout asserted, calls without conversion, in place when unique, copied when shared; strings, CRef, COut, UnsafePtr, CPtr, IO structure results; whole module under --strict; 3 refusals at elaboration; 3 elaboration errors; --check-header: 12 agree, 12 records; c_ffi malloc compiles"
