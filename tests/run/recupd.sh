#!/usr/bin/env bash
set -euo pipefail
. "$(dirname "$0")/../Harness/memcap.sh"
cd "$(dirname "$0")/../.."
. tests/Harness/leanc.sh
json=0; each=0
while [ $# -gt 0 ]; do case $1 in --json) json=1;; --each) each=1;; -*) echo "usage: $0 [--json] [--each] [CASE ...]" >&2; exit 2;; *) break;; esac; shift; done
all=$(sed -n 's/^-- case \([A-Za-z0-9]*\)$/\1/p' tests/run/RecUpd.lean)
[ $# -gt 0 ] || set -- $all
for c in "$@"; do grep -qx "$c" <<<"$all" || { echo "recupd: no case $c; cases: $(echo $all)" >&2; exit 2; }; done
T=.lake/recupd; mkdir -p "$T"
leanc -c tests/run/recupd.c -o "$T/cnt.o"
W="-Wl,--wrap=lean_alloc_small_object_core -Wl,--wrap=mi_malloc"

one() {
  local tag d drop=() c v
  tag=$(IFS=+; echo "$*"); [ $# -lt $(wc -w <<<"$all") ] || tag=all; d=$T/$(echo "$tag" | cksum | cut -d' ' -f1); mkdir -p "$d"
  for c in $all; do grep -qx "$c" <(printf '%s\n' "$@") || drop+=(-e "s/=> run_$c n\$/=> return 0/"); done
  awk -v keep="$*" 'BEGIN { RS = ""; ORS = "\n\n"; n = split(keep, k, " "); for (i = 1; i <= n; i++) K[k[i]] = 1 }
    { c = ""
      if (match($0, /^-- case [A-Za-z0-9]+/)) c = substr($0, 9, RLENGTH - 8)
      else if (match($0, /^@\[noinline\] def run_[A-Za-z0-9]+/)) c = substr($0, 21, RLENGTH - 20)
      if (c == "" || c in K) print }' tests/run/RecUpd.lean | sed "${drop[@]}" -e '' > "$d/RecUpd.lean"
  lean -c "$d/ref.c" "$d/RecUpd.lean"
  .lake/build/bin/leaner "$d/RecUpd.lean" --runtime lean -o "$d/hpl.c" ${HPLFLAGS:-} 2> "$d/hpl.log" \
    || { grep -v ': note:' "$d/hpl.log" | head -20 >&2; echo "recupd: hpl refused the program of $tag ($d/hpl.log)" >&2; exit 1; }
  for v in ref hpl; do
    leanc -O3 -c "$d/$v.c" -o "$d/$v.o"
    leanc "$d/$v.o" "$T/cnt.o" $W -o "$d/$v"
    "$d/$v" > "$d/$v.out"; "$d/$v" m > "$d/$v.m"
  done
  cmp "$d/ref.out" "$d/hpl.out" >&2 || { echo "recupd: outputs of Lean's backend and hpl differ for $tag ($d/ref.out, $d/hpl.out)" >&2; exit 1; }
  for c in "$@"; do
    echo "$(grep "case=$c " "$d/ref.m" | sed 's/ allocs=/ lean_allocs=/; s/ bytes=/ lean_bytes=/') $(grep "case=$c " "$d/hpl.m" | sed 's/.* allocs=/hpl_allocs=/; s/ bytes=/ hpl_bytes=/') program=$tag"
  done
}

{ if [ $each = 1 ]; then for c in "$@"; do one "$c"; done; else one "$@"; fi; } | {
  if [ $json = 1 ]; then awk '{ printf "{\"record\":\"recupd\""; for (i = 2; i <= NF; i++) { split($i, kv, "="); printf (kv[2] ~ /^-?[0-9]+$/ ? ",\"%s\":%s" : ",\"%s\":\"%s\""), kv[1], kv[2] } print "}" }'; else cat; fi; }
