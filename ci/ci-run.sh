#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
B=${CI_BRANCH:-$(git rev-parse --abbrev-ref HEAD)}; GREEN=green; [ "$B" = main ] || GREEN=$B-green
STATE=${CI_STATE:-$HOME/.cache/hpl-ci}; RED=$STATE/$B.red; mkdir -p "$STATE"
if [ "${1:-}" = status ]; then
  tail -n 5 "$STATE/ci.tsv" 2>/dev/null || echo "no runs recorded in $STATE/ci.tsv"
  for f in "$STATE"/*.red; do [ -e "$f" ] && echo "red branch=$(basename "$f" .red) $(awk '{print "stage="$1" culprit="$2" since="$3" tested="$4"}' "$f")"; done
  exit 0
fi
usage() { echo "usage: ci-run.sh run [-j N] | status" >&2; exit 2; }
[ "${1:-}" = run ] || usage
shift; J=
while [ $# -gt 0 ]; do case $1 in -j) J=${2:?ci-run: -j needs a number}; shift 2 ;; *) usage ;; esac; done
git reset -q --hard HEAD && git clean -qfdx -e .lake -e target || { echo "ci-run: cannot clean the work tree" >&2; exit 2; }
git fetch -q origin "+refs/heads/$GREEN:refs/remotes/origin/$GREEN" 2>/dev/null || true
green=$(git rev-parse -q --verify "origin/$GREEN" || true); head=$(git rev-parse HEAD)
batch=1; [ -z "$green" ] || batch=$(git rev-list --count "$green..$head")
find "${HPL_CHECK_CACHE_DIR:-$HOME/.cache/hpl-check}" -type f -mtime +14 -delete 2> /dev/null || true
tools/lake-cache-prune.sh || true
cache=on; now=$(date +%s)
if [ $((now - $(cat "$STATE/uncached.last" 2> /dev/null || echo 0))) -ge "${CI_UNCACHED_EVERY:-86400}" ]; then cache=off; export CI_TEST_ARGS="--oracle-cache off"; fi
bad=; res=green
for st in build run smoke gate; do
  rc=0; rec=$(ci/ci-bisect.sh ${J:+-j "$J"} here "$st" HEAD) || rc=$?
  echo "$rec"
  [ $rc = 0 ] && continue
  bad=$st; [ $rc = 3 ] && res=regression || res=red
  log=${rec##* log=}
  if [ "$st" = run ] && grep -q '^test=[^ ]* result=FAIL ' "$log"; then
    awk '/^[^ ]/{failed = ($1 ~ /^test=/ && $2 == "result=FAIL")} failed || /^coverage: FAIL |^lake-test: FAIL /' "$log"
  else
    tail -n 40 "$log"
  fi
  break
done
[ "$bad" = build ] || nix develop --profile "$STATE/devshell" . -c ci/compile-metric.sh || true
culprit=-; secs=
if [ -n "$bad" ]; then
  [ "$bad" != run ] || secs=$(sed -n 's/^test=\([^ ]*\) result=FAIL .*/\1/p' "$log" 2> /dev/null | tr '\n' ',' || true)
fi
if [ "$res" = red ]; then
  echo "$secs" > "$RED.sec"
  if [ -e "$RED" ] && read -r s c since _ < "$RED" && [ "$s" = "$bad" ]; then echo "$s $c $since $head" > "$RED"
  else echo "$bad $culprit $(date +%s) $head" > "$RED"; fi
else
  git push -q origin "$head:refs/heads/$GREEN"; rm -f "$RED" "$RED.sec"
  [ $cache = on ] || echo "$now" > "$STATE/uncached.last"
fi
printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$(date +%FT%T)" "$B" "${head:0:10}" "$res" "${bad:--}" "$culprit" "$batch" "$SECONDS" >> "$STATE/ci.tsv"
echo "ci run branch=$B commit=${head:0:10} result=$res stage=${bad:--} culprit=$culprit batch=$batch secs=$SECONDS green=$( [ "$res" = red ] && echo "${green:0:10}" || echo "${head:0:10}") range=${green:0:10}..${head:0:10} tests=${secs:--} cache=$cache"
[ "$res" = green ]
