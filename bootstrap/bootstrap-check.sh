#!/usr/bin/env bash
. "$(dirname "$0")/../tests/Harness/memcap.sh"
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
[ -n "${HPL_NIX_ENV:-}" ] || exec nix develop "$(dirname "$0")/.." -c "$0" "$@"

json=0; steps=(); for a in "$@"; do case $a in --json) json=1 ;; self|corpus|suite) steps+=("$a") ;;
  *) echo "usage: bootstrap/bootstrap-check.sh [--json] [self] [corpus] [suite]" >&2; exit 2 ;; esac; done
[ ${#steps[@]} -gt 0 ] || { steps=(self corpus); [ "${BOOT_SUITE:-1}" = 0 ] || steps+=(suite); }
W=$root/.lake/boot/check; mkdir -p "$W"
cg=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)/memory.peak
rec() {
  if [ $json = 1 ]; then python3 -I -c 'import json,sys; k=sys.argv[1]; a=sys.argv[2:]
d={"kind":k}
for i,x in enumerate(a): kv=x.split("=",1); d.update({kv[0]:kv[1]} if len(kv)==2 and kv[0].isidentifier() else {"f%d"%i:x})
print(json.dumps(d))' "$@"
  else local IFS=$'\t'; echo "$*"; fi
}
mem0() { [ -w "$cg" ] && { exec 9<> "$cg"; echo reset >&9; }; t0=$SECONDS; }
mem1() { [ -r "$cg" ] && python3 -I -c 'import os; os.lseek(9,0,0); print(int(os.read(9,64))//1048576)' 2> /dev/null || echo NA; }
bad=0; summary=

mem0; lake build leaner > "$W/stage1.log" 2>&1 || { tail -5 "$W/stage1.log"; rec step stage1 FAIL "log=$W/stage1.log"; echo "bootstrap-check: FAIL stage 1 does not build: lake build leaner"; exit 1; }
A=$root/.lake/build/bin/leaner; rec step stage1 ok secs=$((SECONDS-t0)) peak_mb=$(mem1) "bin=$A"
if [ -n "${BOOT_STAGE2_BIN:-}" ]; then B=$(realpath "$BOOT_STAGE2_BIN"); rec step stage2 given "bin=$B"
else
mem0; bootstrap/bootstrap.sh stage2 "$A" > "$W/stage2.log" 2>&1 || {
  grep -E '^\S+\.c:[0-9]+:[0-9]+: error: ' "$W/stage2.log" | sed -E 's|^.*/||' | while IFS= read -r l; do rec differ stage2 "${l%%: error: *}" "C of stage 1 does not compile: ${l#*: error: }"; done
  grep -E '^- hpl/' "$W/stage2.log" | while read -r _ t; do rec differ stage2 "$t" "target failed"; done
  rec step stage2 FAIL secs=$((SECONDS-t0)) peak_mb=$(mem1) "log=$W/stage2.log"
  echo "bootstrap-check: FAIL stage 2 does not build (hpl's modules compiled by stage 1): $W/stage2.log names the module"; exit 1; }
B=$root/.lake/boot/stage2/.lake/build/bin/leaner
rec step stage2 ok secs=$((SECONDS-t0)) peak_mb=$(mem1) modules=$(ls .lake/boot/stage2/.lake/build/ir/hpl/*.c | wc -l) "bin=$B"

fi
for s in "${steps[@]}"; do case $s in
self)
  [ -z "${BOOT_STAGE2_BIN:-}" ] || { rec step self skipped "reason=BOOT_STAGE2_BIN"; summary+=" self=skipped"; bad=$((bad+1)); continue; }
  mem0; BOOT_TARGET="+Hpl:leanerC +Main:leanerC" bootstrap/bootstrap.sh stage3c "$B" > "$W/stage3c.log" 2>&1 || {
    tail -5 "$W/stage3c.log"; rec differ self - "stage 3 (C only) fails: $W/stage3c.log"; bad=$((bad+1)); summary+=" self=FAIL"; continue; }
  a=.lake/boot/stage2/.lake/build/ir/hpl; b=.lake/boot/stage3c/.lake/build/ir/hpl
  cmpout=$(bootstrap/compare.sh dirs "$a" "$b"); n=$(sed -n 's/^compare: dirs files=\([0-9]*\) .*/\1/p' <<< "$cmpout"); d=0
  while IFS=$'\t' read -r _ what x; do d=$((d+1)); rec differ self "$x" "$what stage1=$a/$x stage2=$b/$x"; done < <(grep '^differ' <<< "$cmpout")
  rec step self "$([ $d = 0 ] && echo ok || echo FAIL)" secs=$((SECONDS-t0)) peak_mb=$(mem1) files=$n differ=$d
  bad=$((bad+d)); summary+=" self=$d/$n" ;;
corpus)
  mem0; rm -rf "$W/oleans"
  find tests -name '*.lean' -not -path '*/.lake/*' | sort > "$W/corpus.list"
  n=$(grep -c . "$W/corpus.list"); c=$W/corpus
  cmpout=$(mapfile -t fs < "$W/corpus.list"; bootstrap/compare.sh files -w "$c" "$A" "$B" "${fs[@]}")
  d=0; e=$(sed -n 's/.* refused=\([0-9]*\) .*/\1/p' <<< "$cmpout" | tail -1); u=$(sed -n 's/.* unresolved_imports=\([0-9]*\) .*/\1/p' <<< "$cmpout" | tail -1)
  cp "$c/results.tsv" "$W/corpus.tsv"
  while IFS=$'\t' read -r _ what f _ _ dir; do d=$((d+1)); rec differ corpus "$f" "$what dir=$dir"; done < <(grep '^differ' <<< "$cmpout")
  rec step corpus "$([ $d = 0 ] && echo ok || echo FAIL)" secs=$((SECONDS-t0)) peak_mb=$(mem1) files=$n differ=$d stage1_refused=$e stage1_unresolved_imports=$u "log=$W/corpus.tsv"
  bad=$((bad+d)); summary+=" corpus=$d/$n" ;;
suite)
  mem0; q=${BOOT_SUITE_SECTIONS:-*}
  QUICK=$q bootstrap/bootstrap.sh quick "$A" "$B" > "$W/suite.log" 2>&1; rc=$?
  grep '^differ' .lake/boot/quick.tsv 2> /dev/null | while IFS=$'\t' read -r _ what args; do rec differ suite "$args" "$what"; done
  n=$(grep -c . .lake/boot/quick.tsv 2> /dev/null || echo 0); d=$(grep -c '^differ' .lake/boot/quick.tsv 2> /dev/null || true)
  if [ $rc != 0 ] && [ "${d:-0}" = 0 ]; then rec differ suite - "the tests fail with stage 1 itself (not a stage difference): $W/suite.log"; d=1; fi
  rec step suite "$([ "${d:-0}" = 0 ] && echo ok || echo FAIL)" secs=$((SECONDS-t0)) peak_mb=$(mem1) runs=$n differ=${d:-0} "log=.lake/boot/quick.tsv"
  bad=$((bad+${d:-0})); summary+=" suite=${d:-0}/$n" ;;
esac; done
echo "bootstrap-check: $([ $bad = 0 ] && echo ok || echo FAIL)$summary secs=$SECONDS"
[ $bad = 0 ]
