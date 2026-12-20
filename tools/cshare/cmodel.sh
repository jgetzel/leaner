#!/usr/bin/env bash
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
. "$ROOT/tools/cshare/progs.sh"
OUT=${1:?usage: tools/cshare/cmodel.sh OUT [PROGRAM ...]}; shift
mkdir -p "$OUT/cmodel"; OUT=$(cd "$OUT" && pwd)
HPL=${HPL:-$ROOT/.lake/build/bin/leaner}
RTS=${RTS:-lean hpl}
export LEAN_PATH=$ROOT/.lake/build/lib/lean HPL ROOT OUT
progs=("$@"); [ $# -gt 0 ] || progs=($(cshare_progs))
one() {
  local p=$1 rt=$2 b=$OUT/cmodel/$1-$2 dir src fl=()
  cshare_where "$p"
  fl=(--runtime "$rt")
  (cd "$(dirname "$src")" && "$HPL" Main.lean -o "$b.c" "${fl[@]}" -T c-model) > "$b.log" 2>&1 \
    || { [ "$rt" = leaner ] && (cd "$(dirname "$src")" && "$HPL" Main.lean -o "$b.c" "${fl[@]}" -Z allow-rt -T c-model) > "$b.log" 2>&1; } \
    || { echo "cmodel prog=$p rt=$rt build=FAIL"; return; }
  grep '^c-model' "$b.log" | sed "s/^/$p\t$rt\t/"
}
export -f one
parallel -j "${JOBS:-4}" one ::: "${progs[@]}" ::: $RTS > "$OUT/cmodel.tsv"
