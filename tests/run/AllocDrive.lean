import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: Alloc: "]
def main (args : List String) : IO UInt32 := finish "Alloc" do
  let d ← fresh args.head!
  let model ← exec "lean" #["--run", "tests/run/AllocModel.lean"]
  must (hasLine (model.out ++ model.err) fun l => l.startsWith "ok: " && has l " allocations over the model") s!"the allocator over the model (tests/run/AllocModel.lean)\n{model.out}{model.err}"
  let f := "tests/run/AllocThreads.lean"
  let rt := #["--runtime", "leaner", "-Z", "allow-rt", "--allocator", "leaner", "--root", "hpl_rt_live_blocks"]
  let t ← hplOk d "thr" f rt
  let rep ← hplOk d "rep" f (rt ++ #["--report"])
  let rl := (lns rep.text).filter fun l => l.startsWith "tests/run/AllocThreads.lean:? fn HplRt.Alloc." || l.startsWith "tests/run/AllocThreads.lean:? fn HplRt.Mem."
  for fn in ["allocSmallIO", "allocIO", "freeIO", "usableIO", "detachIO", "liveIO"] do
    must (rl.any fun l => has l s!" fn HplRt.Alloc.{fn} loop=") s!"HplRt.Alloc.{fn} is not compiled"
  must (!rl.isEmpty && rl.all fun l => has l " alloc=0 box=0 unbox=0 inc=0 dec=0 uniq=0 bounds=0 bignum=0 lean-call=0 call=" && l.endsWith " reset=0 free=0 conv=0 heap-allocs=0") s!"a function of HplRt.Alloc has a count operation, an allocation or a call into Lean's code\n{"\n".intercalate rl}"
  let atO := d / "at.o"
  discard <| ok (← exec "leanc" #["-O2", "-c", "tests/run/alloc_threads.c", "-o", atO.toString]) "leanc alloc_threads.c"
  let bin := d / "thr"
  linkOk #[← cc t.c, atO] bin #["-lpthread"]
  for i in [1, 2, 3, 4, 5] do
    let r ← run bin
    must (r.code == 0 && hasLn (r.out ++ r.err) "ok") s!"threads on --allocator leaner (tests/run/alloc_threads.c, run {i}): exit {r.code}\n{r.out}{r.err}"
  return s!"HplRt.Alloc over the model (blocks in the regions held, apart, of the size asked), its C without allocation, count or Lean call ({rl.length} functions), blocks freed across threads, a finished thread's heap reused"
