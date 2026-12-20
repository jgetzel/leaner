#!/usr/bin/env bash
. "$(dirname "$0")/../../Harness/memcap.sh"
set -euo pipefail
cd "$(dirname "$0")/../../.."; ROOT=$PWD
. tests/Harness/leanc.sh
lake build leaner >&2
export LEAN_PATH=$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}
T=$ROOT/.lake/game2; rm -rf "$T"; mkdir -p "$T"
LIB=$(lean --print-prefix)/lib/lean
cd tests/ffi/game2
json=""; [ "${1:-}" = "--json" ] && { json=--json; shift; }
leanc -c "$ROOT/tests/shared/annot_stub.c" -o "$T/stub.o"
lean -c "$T/ref.c" Game2.lean
"$ROOT"/.lake/build/bin/leaner Game2.lean -o "$T/hpl.c" --runtime lean --c-header "$T/game2.h" --decl update ${HPLFLAGS:-} 2>/dev/null
INIT=$(sed -n 's/^LEAN_EXPORT lean_object\* \(runtime_initialize_[A-Za-z0-9_]*Game2\)(uint8_t.*/\1/p' "$T/hpl.c")
[ -n "$INIT" ] || { echo "no initializer in hpl.c" >&2; exit 1; }
grep -q "^LEAN_EXPORT lean_object\* $INIT(" "$T/ref.c" || { echo "initializer $INIT missing from ref.c" >&2; exit 1; }
leanc -O3 -ffp-contract=off -DINIT_FN="$INIT" -I"$T" -c host.c -o "$T/host.o"
for v in ref hpl; do
  leanc -O3 -c "$T/$v.c" -o "$T/$v.o"
  leanc "$T/host.o" "$T/$v.o" "$T/stub.o" -o "$T/game2-$v"
done
for v in ref hpl; do
  l=${v/ref/lean}; best=""
  for _ in $(seq "${RUNS:-3}"); do
    o=$("$T/game2-$v" "$l" --json "$@"); t=$(sed 's/.*"total_ns":\([0-9]*\).*/\1/' <<<"$o")
    [ -z "$best" ] || [ "$t" -lt "$bt" ] && { best=$o; bt=$t; }
  done
  echo "$best" > "$T/$l.json"
  if [ -n "$json" ]; then echo "$best"; else
    tr ',' '\n' <<<"${best#\{}" | tr -d '"}' | sed -n "s/^\([a-z_0-9]*\):\(.*\)/game2 $l \1 \2/p"
  fi
done
ck=$(sed 's/.*"checksum":\([0-9]*\).*/\1/' "$T"/*.json | sort -u)
[ "$(wc -l <<<"$ck")" = 1 ] || { echo "CHECKSUM MISMATCH: $(tr '\n' ' ' <<<"$ck")" >&2; exit 1; }
echo "game2 checksum equal across lean and leaner: $ck" >&2
