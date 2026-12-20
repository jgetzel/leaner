#!/usr/bin/env bash
set -uo pipefail
usage() { echo "usage: ci/cgen-merge.sh [--done] OUTDIR SHARDDIR..." >&2; exit 2; }
done=0; [ "${1:-}" = --done ] && { done=1; shift; }
[ $# -ge 2 ] || usage
out=$1; shift
[ ! -e "$out" ] || { echo "cgen-merge: $out exists" >&2; exit 2; }
mode=; n=; seen=
for d in "$@"; do
  [ -f "$d/mode" ] || { echo "cgen-merge: $d has no mode file (not a cgen output)" >&2; exit 2; }
  read -r m sh < "$d/mode"; i=${sh#shard=}; i=${i%%/*}
  [ -z "$mode" ] || [ "$mode" = "$m" ] || { echo "cgen-merge: shards mix modes $mode and $m" >&2; exit 2; }
  mode=$m
  seen="$seen $i"
done
[ "$(printf '%s\n' $seen | LC_ALL=C sort -n | tr '\n' ' ')" = "$(seq -s ' ' 1 $#) " ] || { echo "cgen-merge: the shards given are not 1..$# exactly once: $seen (a cgen shard dir records its SHARD in mode as shard=i/n; give n shards)" >&2; exit 2; }
dup=$(for d in "$@"; do ( cd "$d" && find compile corpus fuzz -type f ); done | LC_ALL=C sort | uniq -d | head -3)
[ -z "$dup" ] || { echo "cgen-merge: a file is in two shards: $dup" >&2; exit 2; }
mkdir -p "$out"
for d in "$@"; do
  cp -a "$d/compile" "$d/corpus" "$d/fuzz" "$out"/ 2> /dev/null || [ $? = 1 ] || { echo "cgen-merge: copy of $d failed" >&2; exit 2; }
done
for f in compile.failed-tests failures.txt fuzz-gen.failed jobs.txt; do
  for d in "$@"; do [ -f "$d/$f" ] && cat "$d/$f"; done | LC_ALL=C sort > "$out/$f"
done
for d in "$@"; do echo "== $d"; cat "$d/compile.testlog"; done > "$out/compile.testlog"
echo "$mode shard=merged" > "$out/mode"
[ $done = 0 ] || touch "$out/.done"
echo "cgen-merge: mode=$mode shards=$# compile=$(ls "$out/compile" | wc -l) corpus=$(ls "$out"/corpus/*.c 2> /dev/null | wc -l) fuzz=$(ls "$out"/fuzz/*.c 2> /dev/null | wc -l) failures=$(grep -c . "$out/failures.txt")"
