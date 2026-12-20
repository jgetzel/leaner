#!/usr/bin/env bash
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
OUT=${1:?usage: tools/cshare/csize.sh OUT [FILE.lean ...]}; shift
mkdir -p "$OUT/csize"; OUT=$(cd "$OUT" && pwd)
HPL=${HPL:-$ROOT/.lake/build/bin/leaner}
RTS=${RTS:-lean hpl}
G=$(cd "$ROOT" && lake query leanercc) || { echo "csize: lake query leanercc failed"; exit 1; }
export PATH=$G/bin:$PATH LEAN_CC=$G/bin/leaner-cc LEAN_PATH=$ROOT/.lake/build/lib/lean HPL OUT
cci() { perf stat -x, -e instructions:u "$@" 2>&1 > /dev/null | awk -F, '/instructions/{print $1}'; }
export -f cci
one() {
  local f=$1 rt=$2 n b fl=()
  n=$(basename "$f" .lean); b=$OUT/csize/$n-$rt
  fl=(--runtime "$rt")
  (cd "$(dirname "$f")" && "$HPL" "$(basename "$f")" -o "$b.c" "${fl[@]}" > "$b.log" 2>&1) \
    || { [ "$rt" = leaner ] && (cd "$(dirname "$f")" && "$HPL" "$(basename "$f")" -o "$b.c" "${fl[@]}" -Z allow-rt >> "$b.log" 2>&1); } \
    || { echo "csize prog=$n rt=$rt build=FAIL"; return; }
  local m
  m=$(grep -n -m1 -F '/* hpl: ' "$b.c" | cut -d: -f1)
  [ -n "$m" ] || { echo "csize prog=$n rt=$rt mark=none"; return; }
  m=$((m - 1))
  head -n "$m" "$b.c" > "$b.pre.c"
  echo "csize prog=$n rt=$rt bytes=$(wc -c < "$b.c") prelude_bytes=$(wc -c < "$b.pre.c") cc_thin=$(cci leanc -O3 -DNDEBUG -c "$b.c" -o "$b.o") cc_thin_prelude=$(cci leanc -O3 -DNDEBUG -c "$b.pre.c" -o "$b.pre.o") cc_o3=$(cci leanc --lto=0 -O3 -DNDEBUG -c "$b.c" -o "$b.o3.o") cc_o3_prelude=$(cci leanc --lto=0 -O3 -DNDEBUG -c "$b.pre.c" -o "$b.pre.o3.o") cc_o0=$(cci leanc --lto=0 -O0 -c "$b.c" -o "$b.o0.o") cc_o0_prelude=$(cci leanc --lto=0 -O0 -c "$b.pre.c" -o "$b.pre.o0.o")"
}
export -f one
files=("$@")
if [ $# = 0 ]; then
  printf 'def main : IO Unit := IO.println "Hello, world!"\n' > "$OUT/HelloWorld.lean"
  files=("$OUT/HelloWorld.lean" $(cd "$ROOT" && ls tests/run/*.lean | grep -v -e Drive -e /Check -e Lib | xargs grep -L "^import" | xargs grep -l "def main" | sed "s|^|$ROOT/|"))
fi
parallel -j "${JOBS:-4}" --line-buffer one ::: "${files[@]}" ::: $RTS | tee "$OUT/csize.txt"
