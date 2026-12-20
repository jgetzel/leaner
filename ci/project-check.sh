#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${HPL_NIX_ENV:-}" ] || exec nix develop "$ROOT" -c "$0" "$@"
J=3
[ "${1:-}" != -j ] || { J=${2:?project-check: -j needs a number}; shift 2; }
W=${1:-$(mktemp -d)}
D=$W/hello; mkdir -p "$D"; cp -r "$ROOT/examples/project/." "$D/"; chmod -R u+w "$D"
OV=(--override-input hpl "git+file://$ROOT" --no-write-lock-file --cores "$J" --max-jobs 1)
want() {
  grep -qx 'hello: sum of squares below 1000 = 332833500' "$1" \
    && grep -qx 'raylib: ColorToInt RED = -433506305, Fade(RED, 0.5).a = 127' "$1" \
    && grep -qE '^libpq: version [1-9][0-9]{4,}, status of a connection to no server = 1$' "$1"
}
fail() { echo "project-check $1 FAIL $2" >&2; exit 1; }
symtab() { readelf -S "$1" | grep -c '\.symtab' || true; }
cd "$D"
for p in default dev; do
  out=$(nix build "${OV[@]}" ".#$p" --no-link --print-out-paths 2> "$W/build-$p.log") || { tail -30 "$W/build-$p.log" >&2; fail "nix-build-$p" "log=$W/build-$p.log"; }
  "$out/bin/hello" > "$W/run-$p.out" 2>&1 || { cat "$W/run-$p.out" >&2; fail "run-$p" "exit=$?"; }
  want "$W/run-$p.out" || { cat "$W/run-$p.out" >&2; fail "output-$p" "file=$W/run-$p.out"; }
  s=$(symtab "$out/bin/hello"); { [ $p = default ] && [ "$s" = 0 ]; } || { [ $p = dev ] && [ "$s" = 1 ]; } || fail "symbols-$p" ".symtab sections=$s"
  echo "project-check nix-build-$p ok out=$out bytes=$(stat -c %s "$out/bin/hello")"
done
for prof in release dev; do
  nix develop "${OV[@]}" -c lake build -R -Kbuild=$prof > "$W/lake-$prof.log" 2>&1 || { tail -30 "$W/lake-$prof.log" >&2; fail "lake-build-$prof" "log=$W/lake-$prof.log"; }
  .lake/build/bin/hello > "$W/lake-$prof.out" 2>&1 || { cat "$W/lake-$prof.out" >&2; fail "lake-run-$prof" "exit=$?"; }
  want "$W/lake-$prof.out" || { cat "$W/lake-$prof.out" >&2; fail "lake-output-$prof" "file=$W/lake-$prof.out"; }
  for m in Main Hello.Native; do [ -s ".lake/build/ir/hpl/$m.c" ] || fail "lake-hpl-$prof" "no .lake/build/ir/hpl/$m.c"; done
  echo "project-check lake-build-$prof ok"
done
echo "project-check: ok dir=$D"
