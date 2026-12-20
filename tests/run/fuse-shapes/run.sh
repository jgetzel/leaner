#!/usr/bin/env bash
set -euo pipefail
json=0; check=0; for a in "$@"; do case $a in --json) json=1;; --check) check=1;; *) echo "fuse-shapes: unknown argument $a (usage: [--json] [--check])" >&2; exit 2;; esac; done
R=$(cd "$(dirname "$0")/../../.." && pwd)
. "$R/tests/Harness/leanc.sh"
export LEAN_PATH=$R/.lake/build/lib/lean
[ -n "${NOBUILD:-}" ] || (cd "$R" && { lake -q build hpl >/dev/null 2>&1 || lake build leaner >&2; })
T=$(mktemp -d "${TMPDIR:-/tmp}/fuse-shapes.XXXXXX"); cp "$R/lean-toolchain" "$T"; cd "$T"; echo "fuse-shapes: work dir $T" >&2
modes="${MODES:-lrange lreplicate lzipidx arange aoffn lflatmap llength lreverse lstring aextract amapfilter lmapfilter lmapmap afoldpush azipwith aany lfiltermap lzip2 ltakewhile lenum lforin lforbreak lmapm lform mixedal mixedla lsum lfoldr lany lappend lpartition umapmap umapfilter umaptr urange ureplicate uunfold ufiltermap uzip2 uflatmap ulength upush ucount udown optchain exceptchain vpairres vpairrec vsplit voptrec vstate2 vformut vstruct vstack vstaterec vboxacc vboxfloat vboxelem vclosure vpairlist vsum voptstate lmax asum lcontains lzipwith ltake aenum aslice liter umaplfold lmapusum vstate2u vparse vexceptrec vfloatpair vboxopt vstatelean lmapuniq}"
K=1000; R1=200; R2=600
cp "$R/tests/run/fuse-shapes/FuseShapes.lean" FuseShapes.lean
leanc -O2 -c "$R/tests/run/inplace/count.c" -o count.o
lean -c lean.c FuseShapes.lean
"$R/.lake/build/bin/leaner" FuseShapes.lean --runtime lean -o hpl.c ${HPLARGS:-} --explain 2>explain.txt || { grep -v ': note:' explain.txt | tail -20 >&2; exit 1; }
wraps=; for f in mi_malloc mi_malloc_small mi_zalloc mi_zalloc_small mi_calloc mi_realloc lean_alloc_small_object_core; do wraps="$wraps -Wl,--wrap=$f"; done
for b in lean hpl; do leanc -O3 -DNDEBUG -c $b.c -o $b.o
  leanc $b.o count.o $wraps -o fs-$b; done
run() {
  perf stat -x, -e instructions:u -o perf.txt ./fs-$1 $2 $K $3 >out.$1 2>err.txt || { echo "fuse-shapes: mode=$2 backend=$1 failed: $(tail -1 err.txt)" >&2; exit 1; }
  echo "$(sed -n 's/^[a-z]*-count allocs=\([0-9]*\) bytes=\([0-9]*\)/\1 \2/p' err.txt) $(awk -F, '/instructions/{print $1}' perf.txt)"
}
: > got.tsv
for m in $modes; do
  for b in lean hpl; do
    set -- $(run $b $m $R1) $(run $b $m $R2)
    [ $b = lean ] && cp out.lean sum.lean || cmp -s sum.lean out.$b || { echo "fuse-shapes: RESULT MISMATCH mode=$m backend=$b: $(cat out.$b) vs lean $(cat sum.lean)" >&2; exit 1; }
    awk -v js=$json -v m=$m -v b=$b -v d=$(((R2 - R1) * K)) -v a1=$1 -v b1=$2 -v i1=$3 -v a2=$4 -v b2=$5 -v i2=$6 -v got=got.tsv 'BEGIN{
      A=(a2-a1)/d; B=(b2-b1)/d; I=(i2-i1)/d; f=(A<0.05 && B<1)?"yes":"no"
      if (b == "hpl") print m "\t" f >> got
      if (js) printf "{\"bench\":\"fuse-shapes\",\"mode\":\"%s\",\"backend\":\"%s\",\"allocs_per_elem\":%.3f,\"bytes_per_elem\":%.1f,\"instr_per_elem\":%.1f,\"fused\":\"%s\"}\n", m, b, A, B, I, f
      else printf "fuse-shapes mode=%s backend=%s allocs_per_elem=%.3f bytes_per_elem=%.1f instr_per_elem=%.1f fused=%s\n", m, b, A, B, I, f}'
  done
done
if [ $check = 1 ]; then
  bad=0
  while IFS=$'\t' read -r m g; do
    e=$(awk -F'\t' -v m=$m '$1==m{print $2}' "$R/tests/run/fuse-shapes/expect.tsv")
    [ "$e" = "$g" ] || { echo "fuse-shapes-check mode=$m expected=${e:-missing} got=$g"; bad=1; }
  done < got.tsv
  [ $bad = 0 ] || { echo "fuse-shapes: hpl's fused differs from tests/run/fuse-shapes/expect.tsv (fix the regression, or update the file when a gap closed)" >&2; exit 1; }
  echo "fuse-shapes-check ok modes=$(wc -l < got.tsv)"
fi
