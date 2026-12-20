#!/usr/bin/env bash
set -euo pipefail
json=0; check=0; for a in "$@"; do case $a in --json) json=1;; --check) check=1;; *) echo "inplace: unknown argument $a (usage: [--json] [--check])" >&2; exit 2;; esac; done
R=$(cd "$(dirname "$0")/../../.." && pwd)
. "$R/tests/Harness/leanc.sh"
[ -n "${NOBUILD:-}" ] || (cd "$R" && { lake -q build hpl >/dev/null 2>&1 || lake build leaner >&2; })
T=$(mktemp -d "${TMPDIR:-/tmp}/inplace.XXXXXX"); cp "$R/lean-toolchain" "$T"; cd "$T"; echo "inplace: work dir $T" >&2
export LEAN_PATH=$T:$R/.lake/build/lib/lean
modes="${MODES:-elem elemrec modify nested viafn field fieldfn hfind hmodify halter tfind tmodify talter hrec opt sum optelem elemread elemloop nested2 elemq herase hcount tcount hpush hboth hnest bfind afind hvac tvac bvac avac hcountr hcount1 hfind1 tcountr tcount1 tcount1m tfind1 bcount bcount1 bfind1 handoff xhandoff xmixed}"
M=64; K1=64; K2=1024; N1=20000; N2=60000
cp "$R/tests/run/inplace/"{InPlace,InPlaceLib,InPlaceMid,InPlaceX}.lean .
leanc -O2 -c "$R/tests/run/inplace/count.c" -o count.o
lean -c lean.c InPlace.lean
lean -o InPlaceLib.olean -c lib.lean.c InPlaceLib.lean
lean -o InPlaceMid.olean -c mid.lean.c InPlaceMid.lean
lean -c x.lean.c InPlaceX.lean
mkdir hpli
hplc() {
  "$R/.lake/build/bin/leaner" $1.lean --runtime lean -o $2.c ${HPLARGS:-} --hpli hpli 2>$2.log || { grep -v ': note:' $2.log >&2; exit 1; }
  [ ! -f $2.hpli ] || cp $2.hpli hpli/$1.hpli
}
hplc InPlace hpl
hplc InPlaceLib lib.hpl
hplc InPlaceMid mid.hpl
wraps=; for f in mi_malloc mi_malloc_small mi_zalloc mi_zalloc_small mi_calloc mi_realloc lean_alloc_small_object_core; do wraps="$wraps -Wl,--wrap=$f"; done
for c in lean hpl lib.lean lib.hpl mid.lean mid.hpl x.lean; do leanc -O3 -DNDEBUG -c $c.c -o $c.o; done
for b in lean hpl; do leanc $b.o count.o $wraps -o inplace-$b
  leanc x.lean.o mid.$b.o lib.$b.o count.o $wraps -o inplace-x-$b; done
exe() { case $2 in x*) echo inplace-x-$1;; *) echo inplace-$1;; esac; }
run() {
  perf stat -x, -e instructions:u -o perf.txt ./$(exe $1 $2) $2 $M $3 $4 >out.$1 2>err.txt
  echo "$(sed -n 's/^inplace-count allocs=\([0-9]*\) bytes=\([0-9]*\)/\1 \2/p' err.txt) $(awk -F, '/instructions/{print $1}' perf.txt)"
}
for m in $modes; do
  for b in lean hpl; do
    set -- $(run $b $m $K1 $N1) $(run $b $m $K1 $N2) $(run $b $m $K2 $N1) $(run $b $m $K2 $N2)
    cp out.$b sum.$b
    [ $b = lean ] || cmp -s sum.lean sum.$b || { echo "inplace: RESULT MISMATCH mode=$m backend=$b: $(cat sum.$b) vs lean $(cat sum.lean)" >&2; exit 1; }
    awk -v m=$m -v b=$b -v k1=$K1 -v k2=$K2 -v i11=$3 -v i12=$6 -v i21=$9 -v i22=${12} -v d=$((N2 - N1)) 'BEGIN{ if (b == "hpl") print m "\t" ((((i22-i21)-(i12-i11))/d/(k2-k1) < 0.05) ? "yes" : "no") }' >> got.tsv
    awk -v js=$json -v m=$m -v b=$b -v k1=$K1 -v k2=$K2 -v d=$((N2 - N1)) -v a11=$1 -v b11=$2 -v i11=$3 -v a12=$4 -v b12=$5 -v i12=$6 \
        -v a21=$7 -v b21=$8 -v i21=$9 -v a22=${10} -v b22=${11} -v i22=${12} 'BEGIN{
      A1=(a12-a11)/d; A2=(a22-a21)/d; B1=(b12-b11)/d; B2=(b22-b21)/d; I1=(i12-i11)/d; I2=(i22-i21)/d; C=(I2-I1)/(k2-k1); ip=(C<0.05)?"yes":"no"
      if (js) printf "{\"bench\":\"inplace\",\"mode\":\"%s\",\"backend\":\"%s\",\"k\":[%d,%d],\"allocs_per_update\":[%.2f,%.2f],\"bytes_per_update\":[%.0f,%.0f],\"instr_per_update\":[%.0f,%.0f],\"instr_per_elem\":%.2f,\"in_place\":\"%s\"}\n", m, b, k1, k2, A1, A2, B1, B2, I1, I2, C, ip
      else printf "inplace mode=%s backend=%s k=%d,%d allocs_per_update=%.2f,%.2f bytes_per_update=%.0f,%.0f instr_per_update=%.0f,%.0f instr_per_elem=%.2f in_place=%s\n", m, b, k1, k2, A1, A2, B1, B2, I1, I2, C, ip}'
  done
done
if [ $check = 1 ]; then
  bad=0
  while IFS=$'\t' read -r m g; do
    e=$(awk -F'\t' -v m=$m '$1==m{print $2}' "$R/tests/run/inplace/expect.tsv")
    [ "$e" = "$g" ] || { echo "inplace-check mode=$m expected=${e:-missing} got=$g"; bad=1; }
  done < got.tsv
  [ $bad = 0 ] || { echo "inplace: hpl's in_place differs from tests/run/inplace/expect.tsv (fix the regression, or update the file when a gap closed)" >&2; exit 1; }
  echo "inplace-check ok modes=$(wc -l < got.tsv)"
fi
