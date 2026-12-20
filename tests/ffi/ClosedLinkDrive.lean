import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def closedLibs (libs : List String) : Bool :=
  libs.any (·.startsWith "libc.so") && libs.all fun n => ["libc.so", "libm.so", "libpthread.so", "libgcc_s.so", "ld-linux"].any (n.startsWith ·)

@[expect script "{dir}", msg "^ok: ClosedLink: "]
def main (args : List String) : IO UInt32 := finish "ClosedLink" do
  let d ← fresh args.head!
  let f := "tests/ffi/ClosedLink.lean"
  let lib ← arch d "libcl.a" #[← cc "tests/ffi/closed_link.c" (to := d / "cl.o")]
  let text := d / "marker.o"
  discard <| ok (← exec "leanc" #["--lto=0", "-O2", "-c", "tests/ffi/closed_link_marker.c", "-o", text.toString]) "leanc --lto=0 closed_link_marker.c"
  must ((← exec "grep" #["-qa", "hpl_link_closed", text.toString]).code == 0) s!"{text} does not hold the text hpl_link_closed"
  let user := #["-Wl,-Bstatic", "-lc++", "-lc++abi", "-Wl,-Bdynamic"]
  let h ← hplOk d "closed" f #["--runtime", "leaner", "--ffi", lib.toString]
  let ho ← cc h.c
  let hl := words (← IO.FS.readFile (h.c.withExtension "link"))
  let lean ← hplOk d "lean" f #["--runtime", "lean"]
  let lo ← cc lean.c
  let mut bins : Array (String × FilePath × Bool) := #[]
  for (tag, rsp) in [("lake", true), ("args", false)] do
    let b := d / s!"closed-{tag}"
    let r ← lakeLink #[ho, lib] b (hl ++ user) rsp
    must (r.code == 0) s!"leaner-cc ({tag}) does not link the closed program with the user's flags {user}\n{r.out}{r.err}"
    bins := bins.push (s!"leaner-cc {tag}", b, true)
    let m := d / s!"marker-{tag}"
    let r ← lakeLink #[lo, text, lib] m user rsp
    must (r.code == 0) s!"leaner-cc ({tag}) does not link a --runtime lean program beside an object that only holds the text hpl_link_closed\n{r.out}{r.err}"
    bins := bins.push (s!"leaner-cc {tag}, text only", m, false)
  let b := d / "closed-leanc"
  linkOk #[ho, lib] b (hl ++ user)
  bins := bins.push ("leanc", b, true)
  let m := d / "marker-leanc"
  linkOk #[lo, text, lib] m user
  bins := bins.push ("leanc, text only", m, false)
  for (v, b, closed) in bins do
    let r ← run b
    must (r.code == 0 && r.out == "guarded 42\n") s!"{v}: {b} does not print guarded 42 (exit {r.code})\n{r.out}{r.err}"
    if closed then
      let libs ← neededLibs b
      must (closedLibs libs) s!"{v}: the closed program needs a library besides libc, libm, the loader and what the static libc++abi needs (libpthread, libgcc_s): {libs}"
  return "a closed --runtime leaner program with an FFI archive that needs libc++abi links and runs through leaner-cc (as Lake links: a response file; and with the arguments inline) and through leanc with the user's -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic, with no Lean library and libc++ static; an object that only holds the text hpl_link_closed does not select the closed line"
