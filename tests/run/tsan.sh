#!/usr/bin/env bash
. "$(dirname "$0")/../Harness/memcap.sh"
set -uo pipefail
cd "$(dirname "$0")/../.."
ITERS=${1:-200}
lake build leaner >&2 || exit 2
P=$(lean --print-prefix); T=$PWD/.lake/tsan; mkdir -p "$T"
export LEAN_PATH=$PWD/.lake/build/lib/lean:$T
TS=(-fsanitize=thread -g -O1 -w -I "$P/include" -fPIC -fvisibility=hidden)
LIBS=(-L "$P/lib/lean" -L "$P/lib" -Wl,--start-group -lleancpp -lInit -lStd -lleanrt -Wl,--end-group -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -lgmp -luv -lpthread -ldl -lrt -lm)
export TSAN_OPTIONS="suppressions=$PWD/tests/run/tsan.supp print_suppressions=1 halt_on_error=0 exitcode=66"
bad=0
run() {
  local p=$1 th=$2; shift 2
  HPL_THREADS=$th LEAN_BACKTRACE=0 "$@" > "$T/$p$th.out" 2> "$T/$p$th.err"; local rc=$?
  local n; n=$(grep -c '^WARNING: ThreadSanitizer' "$T/$p$th.err")
  echo "tsan prog=$p threads=$th reports=$n suppressed=$(sed -n 's/^ *\([0-9][0-9]*\) race:.*/\1/p' "$T/$p$th.err" | awk '{s+=$1} END {print s+0}') rc=$rc"
  [ "$n" = 0 ] && [ $rc = 0 ] || { grep -A30 -m3 '^WARNING: ThreadSanitizer' "$T/$p$th.err" | head -90 >&2; bad=1; }
}
lean --root=library -o "$T/LeanerPar.olean" -c "$T/LeanerPar.c" library/LeanerPar.lean || exit 2
PD="scale affine matmul ragged shared nested lookup entStep entShared entLoop frozenItems frozenMap"
.lake/build/bin/leaner tests/run/Par.lean --runtime lean -o "$T/par.c" $(printf -- '--decl %s ' $PD) 2> /dev/null || { echo "tsan: FAIL: hpl refused tests/run/Par.lean"; exit 1; }
gcc "${TS[@]}" -c "$T/LeanerPar.c" -o "$T/LeanerPar.o" && gcc "${TS[@]}" -c "$T/par.c" -o "$T/par.o" && gcc -fsanitize=thread "$T/par.o" "$T/LeanerPar.o" "${LIBS[@]}" -o "$T/par" || exit 2
for th in 1 2 3 8; do run par $th "$T/par"; cmp -s "$T/par1.out" "$T/par$th.out" || { echo "tsan: Par's output differs at HPL_THREADS=$th"; bad=1; }; done
.lake/build/bin/leaner tests/run/ParSched.lean --runtime lean -o "$T/ps.c" --strict -Z enable=par-rt 2> /dev/null || { echo "tsan: FAIL: hpl refused tests/run/ParSched.lean"; exit 1; }
gcc "${TS[@]}" -I. -DHPL_TEST_INCLUDE='"tests/run/parsched/driver.h"' -c "$T/ps.c" -o "$T/ps.o" && gcc -fsanitize=thread "$T/ps.o" "${LIBS[@]}" -o "$T/ps" || exit 2
for th in 1 2 4 8; do HPL_SCHED_ITERS=$ITERS run sched $th "$T/ps"; grep -q "^parsched-lean ok iters=$ITERS " "$T/sched$th.out" || { cat "$T/sched$th.out"; bad=1; }; done
gcc "${TS[@]}" -I. -DHPL_TEST_INCLUDE='"tests/run/parsched/driver.h"' -DHPL_TSAN_PLAIN -c "$T/ps.c" -o "$T/ctl.o" && gcc -fsanitize=thread "$T/ctl.o" "${LIBS[@]}" -o "$T/ctl" || exit 2
HPL_THREADS=4 HPL_SCHED_ITERS=20 "$T/ctl" > "$T/ctl.out" 2> "$T/ctl.err"
c=$(grep -c '^WARNING: ThreadSanitizer: data race' "$T/ctl.err"); h=$(grep -c 'HplRt_Par_' "$T/ctl.err")
echo "tsan prog=control threads=4 reports=$c frames_in_HplRt.Par=$h"
[ "$c" -gt 0 ] && [ "$h" -gt 0 ] || { echo "tsan: FAIL: the control (plain loads and stores in HplRt.Par) was not reported"; exit 1; }
[ $bad = 0 ] && echo "tsan: ok (Par at 1 2 3 8, the driver at 1 2 4 8 x $ITERS runs; reports outside tests/run/tsan.supp: 0; the control reported $c times)" || { echo "tsan: FAIL"; exit 1; }
