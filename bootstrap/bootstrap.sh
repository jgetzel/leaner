#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${HPL_NIX_ENV:-}" ] || exec nix develop "$(dirname "$0")/.." -c "$0" "$@"
if [ "${1:-}" = quick ]; then
  export HPL_A=$(realpath "$2") HPL_B=$(realpath "$3") HPL_BOTH_LOG=$root/.lake/boot/quick.tsv; : > "$HPL_BOTH_LOG"; rm -f "$HPL_BOTH_LOG".hash.A "$HPL_BOTH_LOG".hash.B
  both=$root/.lake/boot/hpl-both; mkdir -p "$(dirname "$both")"; printf '#!%s\nexec %q %q "$@"\n' "$(command -v bash)" "$(command -v bash)" "$root/bootstrap/bootstrap-both.sh" > "$both"; chmod +x "$both"
  export HPL_BOTH_PATH=$PATH
  cd "$root"; set -f
  lake test -- --with "$both" -j 1 ${QUICK:-compile/Heap compile/IO compile/Sum} > .lake/boot/quick.log 2>&1 || { tail -3 .lake/boot/quick.log; echo "bootstrap: quick FAIL (tests, compiler A): .lake/boot/quick.log"; exit 1; }
  set +f
  n=$(grep -c . "$HPL_BOTH_LOG" || true); bad=$(grep -c '^differ' "$HPL_BOTH_LOG" || true); grep '^differ' "$HPL_BOTH_LOG" | cut -c1-300 || true
  echo "bootstrap: quick runs=$n differ=$bad log=$HPL_BOTH_LOG"; [ "$bad" = 0 ] && [ "$n" -gt 0 ]; exit
fi
stage=${1:?usage: bootstrap/bootstrap.sh STAGE [HPL] | quick A B}
if [ -n "${2:-}" ]; then LEANER_EXE=$(realpath -e "$2") || { echo "bootstrap: $stage: no hpl at $2" >&2; exit 2; }; export LEANER_EXE; else unset LEANER_EXE; fi
G=$(cd "$root" && lake query leanercc); export PATH=$G/bin:$PATH LEAN_CC=$G/bin/leaner-cc
d=$root/.lake/boot/$stage; mkdir -p "$d"; cp "$root/lean-toolchain" "$d/"
for x in runtime third-party; do ln -sfn "$root/$x" "$d/$x"; done
cd "$d"; [ -f hot.txt ] || : > hot.txt
boot() { lake -f "$root/lakefile.lean" "$@"; }
boot -R -Kstage=2 -Khplcc="$G" -Khot="$d/hot.txt" -Kpasscache=0 ${BOOT_SKIP:+-Kbootskip="$BOOT_SKIP"} build HplRt:irArts
boot build ${BOOT_TARGET:-hpl}
if [ -z "${BOOT_TARGET:-}" ] && [ .lake/build/bin/leaner -nt hot.txt ]; then
  "$root/bootstrap/hot-order.sh" .lake/build/bin/leaner "$root/tests/corpus/real/lean/Csv.lean" > hot.new
  if cmp -s hot.new hot.txt; then rm hot.new; else mv hot.new hot.txt; boot build hpl; fi
  touch hot.txt
fi
echo "bootstrap: $stage ok hpl=${LEANER_EXE:-lean} bin=$d/.lake/build/bin/leaner"
