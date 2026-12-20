#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")/.."
command -v perf > /dev/null || exec nix develop . -c "$0" "$@"
HPL=${HPL:-$PWD/.lake/build/bin/leaner}
STATE=${CI_STATE:-$HOME/.cache/hpl-ci}
TSV=${CM_TSV:-$STATE/compile-metric.tsv}
WORK=${CM_WORK:-$STATE/compile-metric}
LSQL=${LSQL_SRC:-$HOME/workspace/jgetzel-skills}
LSQL_REV=${LSQL_REV:-9b942675:lean-sqlite}
INPUTS=${CM_INPUTS:-"fns200 depth200 LSql.Parse LSql.Plan"}
LIMIT=${CM_LIMIT:-600}
[ -x "$HPL" ] || { echo "compile-metric: no hpl at $HPL" >&2; exit 0; }
mkdir -p "$(dirname "$TSV")"; rm -rf "$WORK"; mkdir -p "$WORK"
c10=$(git rev-parse --short=10 HEAD); now=$(date +%FT%T)
export LEAN_SYSROOT=${LEAN_SYSROOT:-$(lean --print-prefix)}

measure() {
  local input=$1 a b rc=0 n
  shift
  a=$(date +%s%N)
  perf stat -x, -e instructions:u -o "$D/perf.txt" -- timeout "$LIMIT" "$@" 2> "$D/err.txt" > /dev/null || rc=$?
  b=$(date +%s%N)
  n=$(awk -F, '$3 ~ /^instructions/ {print $1}' "$D/perf.txt" 2> /dev/null | head -1)
  case $n in ''|*[!0-9]*) n=-;; esac
  [ $rc = 0 ] || n=-
  {
    printf '%s\t%s\t%s\ttotal\t%s\t%s\n' "$now" "$c10" "$input" $(( (b - a) / 1000000 )) "$n"
    awk -F'\t' -v t="$now" -v c="$c10" -v i="$input" '$1 == "time" && $3 ~ /^[0-9]+$/ {s[$2] += $3; if (!($2 in o)) o[$2] = ++k; nm[o[$2]] = $2} END {for (j = 1; j <= k; j++) printf "%s\t%s\t%s\t%s\t%s\t-\n", t, c, i, nm[j], s[nm[j]]}' "$D/err.txt"
  } >> "$D/rows"
}

generated() {
  python3 -I tools/compile-metric/gen.py "${1%%[0-9]*}" "${1##*[!0-9]}" > "$D/Main.lean"
  (cd "$D" && measure "$1" "$HPL" Main.lean --runtime leaner -o out.c -Z timings)
}

visit() {
  local m=$1 d
  [ -z "${seen[$m]:-}" ] || return 0
  seen[$m]=1
  for d in $(sed -n 's/^import \(LSql\.[A-Za-z.]*\).*/\1/p' "$D/src/${m//.//}.lean"); do visit "$d"; done
  order+=("$m")
}

lsql() {
  local m=$1 d p
  declare -A seen=()
  order=()
  mkdir -p "$D/src"
  git -C "$LSQL" archive "$LSQL_REV" LSql | tar -x -C "$D/src" || { echo "compile-metric: $m skipped, no revision $LSQL_REV in $LSQL" >&2; return 0; }
  visit "$m"
  export LEAN_PATH=$D/lib
  for d in "${order[@]}"; do
    p=${d//.//}
    mkdir -p "$D/hpli/$(dirname "$p")" "$D/lib/$(dirname "$p")"
    if [ "$d" = "$m" ]; then
      (cd "$D/src" && measure "$m" "$HPL" "$p.lean" --runtime leaner -o "$D/hpli/$p.c" --hpli "$D/hpli" --lean-out "$D/lib/$p" -Z timings)
    else
      (cd "$D/src" && "$HPL" "$p.lean" --runtime leaner -o "$D/hpli/$p.c" --hpli "$D/hpli" --lean-out "$D/lib/$p") > "$D/dep-$d.log" 2>&1 || { echo "compile-metric: dependency $d of $m failed; see $D/dep-$d.log" >&2; return 0; }
    fi
  done
}

pids=()
for i in $INPUTS; do
  D=$WORK/$i; mkdir -p "$D"
  case $i in
    LSql.*) if git -C "$LSQL" cat-file -e "$LSQL_REV" 2>/dev/null; then lsql "$i" & pids+=($!); else echo "compile-metric: $i skipped, no $LSQL_REV in $LSQL" >&2; fi;;
    *) generated "$i" & pids+=($!);;
  esac
done
wait "${pids[@]}"
for i in $INPUTS; do cat "$WORK/$i/rows" 2> /dev/null; done | tee -a "$TSV"
exit 0
