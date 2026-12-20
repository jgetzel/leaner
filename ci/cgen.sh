#!/usr/bin/env bash
set -uo pipefail
if [ "$1" = --job ]; then
  tree=$2; out=$3; IFS="|" read -r kind name src args <<< "$4"
  mkdir -p "$out/$kind/.log"
  c="$out/$kind/$name.c"
  cd "$tree" || exit 0
  timeout 600 "$tree/.lake/build/bin/leaner" "$src" -o "$c" $args ${CGEN_ARGS:-} > "$out/$kind/.log/$name.log" 2>&1
  rc=$?
  if [ $rc != 0 ]; then rm -f "$c" "$out/$kind/$name".part*.c; echo "$kind/$name rc=$rc" > "$out/$kind/.log/$name.fail"; fi
  exit 0
fi
usage() { echo "usage: [CGEN_MODE=emit|full] [SHARD=i/n] cgen.sh [-j N] TREE OUTDIR SEEDS(A..B)" >&2; exit 2; }
P=4
[ "${1:-}" != -j ] || { P=${2:?}; shift 2; }
[ $# -ge 3 ] || usage
tree=$(realpath "$1"); out=$2; seeds=$3
s0=${seeds%%..*}; s1=${seeds##*..}
mode=${CGEN_MODE:-emit}
case $mode in emit|full) ;; *) usage ;; esac
shard=${SHARD:-1/1}; si=${shard%%/*}; sn=${shard##*/}
case $si$sn in *[!0-9]*|"") usage ;; esac
[ "$si" -ge 1 ] && [ "$si" -le "$sn" ] || usage
rm -rf "$out"; mkdir -p "$out"; out=$(realpath "$out")
self=$(realpath "$0")
cd "$tree" || exit 2
lake build leaner hpl-fuzz hpltest >&2 || exit 2
export LEAN_PATH="$tree/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
if [ $mode = emit ] && ! lake test -- --emit --list > /dev/null 2>&1; then
  echo "cgen: the test harness of $tree has no --emit; generating in full mode" >&2
  mode=full
fi
names=$(lake test -- --list 2>&1 | grep -E "^compile/[A-Za-z0-9_/]+$" | awk -v i="$si" -v n="$sn" '(NR - 1) % n == i - 1')
[ -n "$names" ] || { echo "cgen: no compile tests listed for shard $shard" >&2; exit 2; }
emitflag=; [ $mode = emit ] && emitflag=--emit
lake test -- $emitflag -j 1 "$(echo "$names" | head -1)" > /dev/null 2>&1
pool=0
if [ $mode = emit ] && lake test -- --emit --hpl-jobs /dev/null --list > /dev/null 2>&1; then pool=1; fi
jp=1; tp=$P
if [ $mode = emit ] && [ $pool = 0 ]; then jp=$(( (P + 4) / 5 )); tp=$(( P > jp ? P - jp : 1 )); fi
jobs=$out/jobs.txt; : > "$jobs"
git ls-files tests/corpus | grep "\.lean$" | LC_ALL=C sort | awk -v i="$si" -v n="$sn" '(NR - 1) % n == i - 1' | while read -r f; do
  n=${f#tests/corpus/}; n=${n%.lean}; n=${n//\//__}
  echo "corpus|$n|$f|--runtime leaner" >> "$jobs"
done
sd="$tree/.lake/cgen-seeds"; rm -rf "$sd"; mkdir -p "$sd"
for s in $(seq "$s0" "$s1"); do
  [ $(( (s - s0) % sn )) = $(( si - 1 )) ] || continue
  .lake/build/bin/hpl-fuzz $s > "$sd/gen-$s.lean" 2>/dev/null || { rm -f "$sd/gen-$s.lean"; echo "gen-$s hpl-fuzz-failed" >> "$out/fuzz-gen.failed"; }
done
for f in "$sd"/gen-*.lean $(ls tests/fuzz/fuzz-failures/*.lean | LC_ALL=C sort | awk -v i="$si" -v n="$sn" '(NR - 1) % n == i - 1'); do
  [ -e "$f" ] || continue
  n=$(basename "$f" .lean); case $f in "$sd"/*) ;; *) n=fail-$n;; esac
  decls=$(head -1 "$f" | sed -n "s/^-- decls: //p")
  args=""; if [ -n "$decls" ]; then for d in $decls; do args="$args --decl $d"; done; fi
  echo "fuzz|$n|$f|--runtime leaner $args" >> "$jobs"
done
poolargs=()
if [ $pool = 1 ]; then
  poolargs=(--hpl-jobs "$jobs" --hpl-jobs-out "$out")
else
  xargs -d "\n" -P "$jp" -n1 "$self" --job "$tree" "$out" < "$jobs" &
  jobpid=$!
  [ $mode = emit ] || wait "$jobpid"
fi
rm -rf .lake/test-lean
with=()
if [ -n "${CGEN_ARGS:-}" ]; then
  wd="$out/.with"; mkdir -p "$wd"
  printf '#!/bin/sh\nexec %q "$@" %s\n' "$tree/.lake/build/bin/leaner" "$CGEN_ARGS" > "$wd/hpl"
  chmod +x "$wd/hpl"
  with=(--with "$wd/hpl")
fi
lake test -- $emitflag -j "$tp" "${poolargs[@]}" "${with[@]}" $names > "$out/compile.testlog" 2>&1
[ $pool = 1 ] || wait "$jobpid" 2> /dev/null
grep -qE "^lake-test: (ok|FAIL) tests=" "$out/compile.testlog" || { echo "cgen: lake test did not run the compile tests:" >&2; tail -5 "$out/compile.testlog" >&2; exit 2; }
grep -E "^test=.* result=(FAIL|fail)" "$out/compile.testlog" | sed "s/ secs=.*//" | LC_ALL=C sort > "$out/compile.failed-tests"
mkdir -p "$out/compile"
( cd .lake/test-lean && find compile -name "*.c" | LC_ALL=C sort ) | while read -r f; do
  n=${f#compile/}; n=${n//\//__}
  cp ".lake/test-lean/$f" "$out/compile/$n"
done
[ -n "$(ls "$out/compile")" ] || { echo "cgen: the compile tests wrote no C" >&2; exit 2; }
cat "$out"/*/.log/*.fail 2>/dev/null | LC_ALL=C sort > "$out/failures.txt"
grep -rlZ --include='*.c' -F "$tree" "$out" 2> /dev/null | T=$tree xargs -0 -r perl -pi -e 's/\Q$ENV{T}\E/TREE/g'
echo "$mode shard=$shard" > "$out/mode"
echo "cgen: mode=$mode shard=$shard compile=$(ls "$out/compile"|wc -l) corpus=$(ls "$out"/corpus/*.c 2>/dev/null|wc -l) fuzz=$(ls "$out"/fuzz/*.c 2>/dev/null|wc -l) failures=$(grep -c . "$out/failures.txt")"
