#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build leaner LeanerPar hpltest >&2
H=$PWD/.lake/build/bin/leaner; T=$PWD/.lake/test/lowopt; rm -rf "$T"; mkdir -p "$T"
export LEAN_PATH="$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
view() { if [ -n "${IDS:-}" ]; then grep -o 'error\[[a-z.]*\]' "$1" | sort -u; else sed 's/first conversion x_[0-9]*/first conversion x_N/' "$1"; fi; }
same() {
  local n=$1 f=$2; shift 2
  for o in 0 1 d; do
    rm -f "$T/$n.c"
    if "$H" "$f" -o "$T/$n.c" $([ $o = d ] || echo -O$o) "$@" 2> "$T/$n.$o.err"; then echo "FAIL: lowopt $n: accepted at -O$o" >&2; exit 1; fi
    [ ! -e "$T/$n.c" ] || { echo "FAIL: lowopt $n: wrote C at -O$o" >&2; exit 1; }
  done
  for o in 0 1; do
    cmp -s <(view "$T/$n.$o.err") <(view "$T/$n.d.err") || { diff "$T/$n.$o.err" "$T/$n.d.err" >&2 || true; echo "FAIL: lowopt $n: diagnostics at -O$o differ from the default" >&2; exit 1; }
  done
  [ -s "$T/$n.d.err" ] || { echo "FAIL: lowopt $n: no diagnostic" >&2; exit 1; }
}
fixture_flags() {
  grep -oP '\bflags(\s+"[^"]*")+' "$1" | awk -F'"' '{for (i=2; i<NF; i+=2) print $i}'
}
for f in tests/reject/m3/reject/*.lean; do
  n=$(basename "$f" .lean); s=$T/src-$n.lean
  { echo "import Leaner.Annot.NoAlloc"; cat "$f"; } > "$s"
  mapfile -t flags < <(fixture_flags "$f")
  same "$n" "$s" "${flags[@]}" $(grep -oP '^(unsafe )?def \K[A-Za-z0-9_]+' "$f" | sed 's/^/--decl /')
done
for fi in capArray capFn traced splitCaptured capEnts; do same "par-$fi" tests/shared/ParReject.lean --decl $fi; done
mapfile -t flags < <(fixture_flags tests/reject/ParLeanCall.lean)
same par-leanCall tests/reject/ParLeanCall.lean "${flags[@]}"
IDS=1 same strict-layout tests/compile/StrictLayout.lean --decl extLoop --strict-layout
"$H" tests/compile/Unbox.lean -o "$T/revloop.c" -O0 --decl revLoop --strict-layout 2> "$T/revloop.err" || { cat "$T/revloop.err" >&2; echo "FAIL: lowopt: revLoop --strict-layout rejected at -O0" >&2; exit 1; }
all=$("$H" -Z list-passes | paste -sd,)
for n in Sha256 Tokenizer; do
  f=tests/corpus/lean/$n.lean
  "$H" "$f" -o "$T/$n.o0.c" --runtime lean -O0 2> /dev/null
  "$H" "$f" -o "$T/$n.min.c" --runtime lean -Z no-unbox -Z disable=$all 2> /dev/null
  cmp -s <(sed 's/^static //' "$T/$n.o0.c") <(sed 's/^static //' "$T/$n.min.c") || { echo "FAIL: lowopt: -O0 of $n is not the minimal pipeline (-Z no-unbox, every pass of -Z list-passes disabled)" >&2; exit 1; }
done
echo "ok: lowopt: $(ls tests/reject/m3/reject/*.lean | wc -l) reject programs, 6 parallel refusals give the same diagnostics at -O0, -O1 and the default, and --strict-layout the same error kinds; -O0 of a plain program is the minimal pipeline"
