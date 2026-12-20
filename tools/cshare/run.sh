#!/usr/bin/env bash
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
. "$ROOT/tools/cshare/progs.sh"
OUT=${1:?usage: tools/cshare/run.sh OUT [PROGRAM ...]}; shift
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HPL=${HPL:-$ROOT/.lake/build/bin/leaner}
RTS=${RTS:-lean hpl}
G=$(cd "$ROOT" && lake query leanercc) || { echo "cshare: lake query leanercc failed"; exit 1; }
export PATH=$G/bin:$PATH LEAN_CC=$G/bin/leaner-cc LEAN_PATH=$ROOT/.lake/build/lib/lean HPL ROOT OUT
progs=("$@"); [ $# -gt 0 ] || progs=($(cshare_progs))
leanc -c "$LB/tools/annot_stub.c" -o "$OUT/stub.o" || exit 1
one() {
  local p=$1 rt=$2 b=$OUT/$1-$2 dir src fl=()
  cshare_where "$p"
  fl=(--runtime "$rt")
  (cd "$(dirname "$src")" && "$HPL" Main.lean -o "$b.c" "${fl[@]}") > "$b.log" 2>&1 \
    || { [ "$rt" = leaner ] && (cd "$(dirname "$src")" && "$HPL" Main.lean -o "$b.c" "${fl[@]}" -Z allow-rt) >> "$b.log" 2>&1; } \
    || { echo "cshare prog=$p rt=$rt build=FAIL hpl"; return; }
  { leanc -O3 -DNDEBUG -g -c "$b.c" -o "$b.o" && leanc "$b.o" "$OUT/stub.o" -o "$b"; } >> "$b.log" 2>&1 || { echo "cshare prog=$p rt=$rt build=FAIL cc"; return; }
  local args sha stack
  args=$(. "$dir/spec"; echo "$args"); sha=$(. "$dir/spec"; echo "$sha256"); stack=$(. "$dir/spec"; echo "${stack_kb:-8192}")
  ( cd "$dir"; ulimit -S -s "$stack"; eval "a=($args)"
    ok=BAD; [ "$("$b" "${a[@]}" | sha256sum | cut -d' ' -f1)" = "$sha" ] && ok=ok
    ins=$(perf stat -x, -e instructions:u "$b" "${a[@]}" 2>&1 > /dev/null | awk -F, '/instructions/{print $1}')
    valgrind --tool=callgrind --main-stacksize=$((stack * 1024)) --dump-instr=yes --dump-line=no --callgrind-out-file="$b.cg" "$b" "${a[@]}" > /dev/null 2> "$b.vg"
    echo "cshare prog=$p rt=$rt output=$ok instr_u=${ins:-NA}" )
}
export -f one
parallel -j "${JOBS:-4}" --line-buffer one ::: "${progs[@]}" ::: $RTS | tee -a "$OUT/runs.txt"
python3 "$ROOT/tools/cshare/share.py" "$OUT" > "$OUT/share.tsv"
