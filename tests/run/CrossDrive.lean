import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def ppCount (c : String) (n : String → Bool) : Nat :=
  (lns c).foldl (fun k l =>
    match l.splitOn "hpl_pool_put(x_" with
    | _ :: rest => k + (rest.filter fun r => match r.splitOn ", " with
        | _ :: tl :: _ => (tl.takeWhile Char.isDigit).toString |> n
        | _ => false).length
    | [] => k) 0

@[expect script "{dir}", msg "^ok: Cross: "]
def main (args : List String) : IO UInt32 := finish "Cross" do
  let d ← fresh args.head!
  let f := "tests/shared/Cross32.lean"
  let rc := d / "ref.c"
  discard <| ok (← exec "lean" #["-c", rc.toString, f]) "lean Cross32"
  discard <| ok (← exec "leanc" #["-O3", rc.toString, "-o", (d / "ref-host").toString]) "leanc ref-host"
  let host ← ok (← exec (d / "ref-host").toString #["7"]) "ref-host"
  let rt := #["--runtime", "leaner", "-Z", "allow-rt"]
  let mut outs : List (String × String) := []
  for tg in ["armv7-linux", "aarch64-linux"] do
    discard <| ok (← exec "runtime/leanrt/cross.sh" ((← jobsFlag) ++ #["cc", tg, rc.toString, (d / s!"ref-{tg}").toString])) s!"Lean's C of tests/shared/Cross32.lean did not build for {tg}"
    let r ← ok (← exec "runtime/leanrt/cross.sh" #["run", tg, (d / s!"ref-{tg}").toString, "7"]) s!"ref run {tg}"
    outs := outs ++ [(tg, r.out)]
    let h ← hplOk d s!"hpl-{tg}" f (rt ++ #["--target", tg])
    discard <| ok (← exec "runtime/leanrt/cross.sh" ((← jobsFlag) ++ #["cc", tg, h.c.toString, (d / s!"hpl-{tg}").toString]) #[("HPL_CROSS_CFLAGS", some "-fsanitize=shift,signed-integer-overflow -fsanitize-trap=all")]) s!"hpl's C of tests/shared/Cross32.lean did not build for {tg}"
    let q ← exec "runtime/leanrt/cross.sh" #["run", tg, (d / s!"hpl-{tg}").toString, "7"]
    must (q.code == 0) s!"hpl's build of tests/shared/Cross32.lean failed on {tg} (exit {q.code}; 132: a sanitizer trap)\n{q.out}{q.err}"
    must (q.out == r.out) s!"tests/shared/Cross32.lean on {tg}: leaner --target {tg} prints other than Lean's build for {tg}\n{r.out}\n---\n{q.out}"
  let arm := (outs.lookup "armv7-linux").get!
  for al in ["mimalloc", "leaner"] do
    let h ← hplOk d s!"hpl-a{al}" f (rt ++ #["--target", "armv7-linux", "--allocator", al])
    discard <| ok (← exec "runtime/leanrt/cross.sh" ((← jobsFlag) ++ #["cc", "armv7-linux", h.c.toString, (d / s!"hpl-a{al}").toString])) s!"hpl's C of tests/shared/Cross32.lean under --allocator {al} did not build for armv7-linux"
    let q ← exec "runtime/leanrt/cross.sh" #["run", "armv7-linux", (d / s!"hpl-a{al}").toString, "7"]
    must (q.code == 0 && q.out == arm) s!"tests/shared/Cross32.lean on armv7-linux under --allocator {al} prints other than Lean's build (exit {q.code})\n{q.out}{q.err}"
  let aa := (outs.lookup "aarch64-linux").get!
  let hl := lns host.out
  let al := lns arm
  let dl := (hl.filter fun l => !al.contains l) ++ (al.filter fun l => !hl.contains l)
  must (dl.length == 2 && (al.filter fun l => l.startsWith "usize 0 " && !hl.contains l).length == 1 && host.out == aa) s!"Lean's builds of tests/shared/Cross32.lean for armv7 and aarch64 differ from the host's beyond armv7's USize line\n{dl}"
  let x86 ← hplOk d "x86" f (rt ++ #["--target", "x86_64-linux"])
  let none' ← hplOk d "none" f rt
  must ((← IO.FS.readFile x86.c) == (← IO.FS.readFile none'.c)) "--target x86_64-linux changed the C"
  let nn ← hplOk d "nonarrow" f (rt ++ #["-Z", "disable=narrow"])
  discard <| ok (← exec "leanc" #["-O1", "-w", nn.c.toString, "-o", (d / "nonarrow").toString]) "leanc nonarrow"
  let nr ← ok (← exec (d / "nonarrow").toString #["7"]) "nonarrow"
  must (nr.out == host.out) "tests/shared/Cross32.lean built with -Z disable=narrow fails or prints other than Lean's build (128-bit words)"
  let armc ← IO.FS.readFile (← hplOk d "pool-armv7" f (rt ++ #["--target", "armv7-linux", "-Z", "disable=dead"])).c
  let x86c ← IO.FS.readFile (← hplOk d "pool-x86" f (rt ++ #["--target", "x86_64-linux", "-Z", "disable=dead"])).c
  must (ppCount armc (· == "16") > 0 && ppCount armc (· == "20") > 0 && ppCount armc (fun s => s == "24" || s == "32") == 0 && ppCount x86c (· == "24") > 0 && ppCount x86c (· == "32") > 0) "the cell pool's sizes of Tr and Ls on armv7-linux are not 4 bytes a field (8 on x86_64)"
  return "tests/shared/Cross32.lean prints Lean's output for armv7-linux and aarch64-linux under leaner --target (qemu-user, shift/overflow traps) and on armv7 under both allocators, Lean's armv7 build differs from the host's only in USize, --target x86_64-linux keeps the C, the cell pool's sizes are 4 bytes a field on armv7"
