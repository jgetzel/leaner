import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: Memcap: "]
def main (args : List String) : IO UInt32 := finish "Memcap" do
  let d ← fresh args.head!
  let sd ← exec "systemd-run" #["--user", "--scope", "-q", "true"]
  if sd.code != 0 then return "no systemd-run --user here, no memory limit to test"
  let r ← exec "tests/run/memcap_hungry.sh" #[] #[("HPL_MEMCAP", none), ("HPL_MEM_MAX", some "100M")]
  must (r.code != 0 && (← grepQ d "^FAIL: memcap: exit 137 at tests/run/memcap_hungry.sh:4: awk" r.err)
    && (← grepQ d "^FAIL: memcap: 1 process\\(es\\) of tests/run/memcap_hungry.sh .* limit 100M" r.err))
    s!"a 1 GiB allocation under HPL_MEM_MAX=100M was not killed and reported (exit {r.code})\n{r.err}"
  return "a hungry run under HPL_MEM_MAX=100M is killed and reported"
