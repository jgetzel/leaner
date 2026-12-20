#!/usr/bin/env bash
. "$(dirname "$0")/../../Harness/memcap.sh"
set -euo pipefail
cd "$(dirname "$0")/../../.."; ROOT=$PWD
. tests/Harness/leanc.sh
json=0; [ "${1:-}" = "--json" ] && { json=1; shift; }
K=${1:-10000}; N=${2:-1000}
T=$ROOT/.lake/fgame
cd tests/run/fgame
if [ -z "${NOBUILD:-}" ]; then
  (cd "$ROOT" && { lake -q build hpl >/dev/null 2>&1 || lake build leaner >&2; })
  export LEAN_PATH=$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}
  rm -rf "$T"; mkdir -p "$T"
  leanc -c "$ROOT/tests/shared/annot_stub.c" -o "$T/stub.o"
  leanc -O2 -c ../../Harness/game/cascade.c -o "$T/count.o"
  WRAP=(-Wl,--wrap=lean_dec_ref_cold -Wl,--wrap=mi_free -Wl,--wrap=lean_alloc_object -Wl,--wrap=lean_alloc_small_object_core -Wl,--wrap=lean_io_mono_nanos_now)
  for v in Hand Natural; do
    l=${v,,}
    lean -c "$T/$l-lean.c" $v.lean
    ab=(); [ $v = Natural ] && ab=(-Z allow-boxed)
    "$ROOT"/.lake/build/bin/leaner $v.lean --runtime lean -o "$T/$l-hpl.c" --strict "${ab[@]}" ${HPLFLAGS:-} 2>"$T/$l-hpl.log" \
      || { grep -v ': note:' "$T/$l-hpl.log" >&2; echo "fgame: hpl refused $v.lean; see the lines above" >&2; exit 1; }
    for b in lean hpl; do
      leanc -O3 -DNDEBUG -c "$T/$l-$b.c" -o "$T/$l-$b.o"
      leanc "$T/$l-$b.o" "$T/stub.o" -o "$T/$l-$b"
      leanc "$T/$l-$b.o" "$T/stub.o" "$T/count.o" "${WRAP[@]}" -o "$T/$l-$b-count"
    done
  done
fi
rec() {
  local ns ck; ns=$(sed -n 's/^fgame time step_ns_avg=\([0-9]*\).*/\1/p' "$T/out"); ck=$(sed -n 's/^fgame checksum //p' "$T/out")
  if [ $json = 1 ]; then printf '{"bench":"fgame","variant":"%s","backend":"%s","balls":%s,"steps":%s,"allocs_p50":%s,"allocs_max":%s,"allocs_measured":%s,"cascade_max":%s,"step_ns_avg":%s,"checksum":%s}\n' "$1" "$2" "$K" "$N" "$3" "$4" "$5" "${6:-0}" "$ns" "$ck"
  else echo "fgame variant=$1 backend=$2 balls=$K steps=$N allocs_p50=$3 allocs_max=$4 allocs_measured=$5 cascade_max=${6:-0} step_ns_avg=$ns checksum=$ck"; fi
  grep -v '^fgame time ' "$T/out" > "$T/res.$1-$2"
}
for l in hand natural; do for b in hpl lean; do
  "$T/$l-$b-count" "$K" "$N" > "$T/out" 2> "$T/err" || { cat "$T/err" >&2; echo "fgame: $l-$b-count $K $N failed" >&2; exit 1; }
  rec $l $b $(sed -n 's/^game frame f=\([0-9]*\) .* allocs=\([0-9]*\) .* cascade_max=\([0-9]*\).*/\1 \2 \3/p' "$T/err" | awk -v n="$N" '$1 >= int(n / 10) { a[++m] = $2; s += $2; if ($2 > mx) mx = $2; if ($3 > cm) cm = $3 }
    END { asort(a); print a[int((m + 1) / 2)] + 0, mx + 0, s + 0, cm + 0 }')
done; done
for f in "$T"/res.*; do
  cmp -s "$T/res.hand-hpl" "$f" || { echo "fgame: RESULT MISMATCH between hand-hpl and ${f##*res.}:" >&2; diff "$T/res.hand-hpl" "$f" >&2 || true; exit 1; }
done
echo "fgame results equal across $(ls "$T"/res.* | sed 's/.*res\.//' | tr '\n' ' ')" >&2
