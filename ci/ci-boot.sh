#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
R=${CI_BOOT_SRC:-$CI_SRC_DEFAULT}; W=${CI_BOOT_WORK:-$STATE/boot-work}
LOGS=$STATE/boot-logs; STOP=${BOOT_STOP_AFTER:-}; mkdir -p "$LOGS"
now=$(date +%FT%T); t0=$(date +%s); c10=-
row() {
  printf '%s\t%s\t%s\t%s\t%s\n' "$now" "$c10" "$1" "$2" "$(( $(date +%s) - t0 ))" >> "$STATE/boot.tsv"
  echo "boot run commit=$c10 stage=$1 result=$2 secs=$(( $(date +%s) - t0 ))"
}
finish() { row "$1" "$2"; [ "$2" = ok ] || [ "$2" = stopped ] || [ "$2" = skipped ]; exit; }
[ -d "$W/.git" ] || { ci_clone "$W" "$R" && git -C "$W" remote set-url origin "$(git -C "$R" remote get-url origin)"; } || finish checkout FAIL
timeout 300 git -C "$W" fetch -q origin main || { echo "boot: cannot fetch origin main into $W" >&2; finish checkout FAIL; }
commit=$(git -C "$W" rev-parse origin/main); c10=${commit:0:10}
if [ -z "${FORCE:-}" ] && awk -F'\t' -v c="$c10" '$2 == c && ($4 == "ok" || $4 == "FAIL") {f=1} END{exit !f}' "$STATE/boot.tsv" 2>/dev/null; then
  finish - skipped
fi
ci_checkout "$W" "$commit" || finish checkout FAIL
cd "$W" || finish checkout FAIL
YIELD_PAUSE=$STATE/boot.pause YIELD_LOAD=${BOOT_LOAD:-6} YIELD_LOAD_STRICT=${BOOT_LOAD:-6} YIELD_WAIT=${BOOT_WAIT:-10800}
. "$HERE/ci-yield.sh"
fail_row() { ci_fail_row "$STATE/boot-failures.tsv" "$1" "$2" "$3" "$4" "fixed on main"; }
NIX="nix develop --profile $STATE/boot-devshell . -c"
A=$W/.lake/build/bin/leaner; B=$W/.lake/boot/stage2/.lake/build/bin/leaner; CORPUS=tests/corpus/real/lean
step() {
  local name=$1; shift; log=$LOGS/$c10-$name.log; : > "$log"
  wait_free || finish "$name" gaveup
  stopped=0; yield_run "$log" "$@"
}
step stage1 $NIX lake build leaner || { fail_row stage1 hpl "$(tail -n 3 "$log")" "nix develop -c lake build leaner"; finish stage1 FAIL; }
[ "$STOP" != stage1 ] || finish stage1 stopped
step stage2 env -u BOOT_SKIP -u BOOT_TARGET $NIX bootstrap/bootstrap.sh stage2 "$A" || {
  fail_row stage2 hpl "$(grep -m 3 -E ': error: |^- hpl/' "$log" || tail -n 3 "$log")" "lake build leaner; bootstrap/bootstrap.sh stage2 .lake/build/bin/leaner"; finish stage2 FAIL; }
[ "$STOP" != stage2 ] || finish stage2 stopped
step csv $NIX bash -c 'cd "$1" && exec timeout 1800 "$2" Csv.lean --runtime leaner -o "$3"' _ "$CORPUS" "$B" "$LOGS/$c10-csv.c" || {
  rc=$?; fail_row csv Csv.lean "exit $rc: $(tail -n 3 "$log")" "lake build leaner; bootstrap/bootstrap.sh stage2 .lake/build/bin/leaner; cd $CORPUS; ../../../../.lake/boot/stage2/.lake/build/bin/leaner Csv.lean --runtime leaner -o csv.c"; finish csv FAIL; }
[ "$STOP" != csv ] || finish csv stopped
CMP="bootstrap/compare.sh files ../../../../.lake/build/bin/leaner ../../../../.lake/boot/stage2/.lake/build/bin/leaner"
step same $NIX bash -c 'cd "$1" && exec "$2" files "$3" "$4" *.lean' _ "$CORPUS" "$W/bootstrap/compare.sh" "$A" "$B" && finish same ok
n=0
while IFS=$'\t' read -r _ what f _ exits _; do
  n=$((n + 1)); ra=${exits#exits=}; rb=${ra#*/}; ra=${ra%/*}
  if [ "$ra" != 0 ]; then why="stage 1 itself exits $ra on $f"
  elif [ "$rb" != 0 ]; then why="stage 2 exits $rb: $($NIX bash -c 'cd "$1" && timeout 1800 "$2" "$3" --runtime leaner -o "$(mktemp -d)/o.c" 2>&1 | tail -n 3' _ "$CORPUS" "$B" "$f" < /dev/null)"
  else why="stage 1 and stage 2 differ: $what"; fi
  fail_row same "$f" "$why" "lake build leaner; bootstrap/bootstrap.sh stage2 .lake/build/bin/leaner; cd $CORPUS; ../../../../$CMP $f"
done < <(grep '^differ' "$log")
[ $n -gt 0 ] || fail_row same corpus "$(tail -n 3 "$log")" "cd $CORPUS; ../../../../$CMP *.lean"
finish same FAIL
