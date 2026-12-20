#!/usr/bin/env bash
. "$(dirname "$0")/../Harness/memcap.sh"
set -uo pipefail
cd "$(dirname "$0")/../.."
. tests/Harness/tmo.sh
MUT=0; [ "${1:-}" = --mutants ] && { MUT=1; shift; }
N=${1:?N}; SEED=${2:?SEED}; JOBS=${3:-${HPL_FUZZ_JOBS:-4}}
lake build leaner hpl-fuzz hpltest >&2 || exit 2
ROOT=$PWD; T=$ROOT/.lake/fuzz-annot; rm -rf "$T"; mkdir -p "$T"
export LEAN_PATH="$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}" ROOT T
one() {
  s=$1; d=$T/b$s; mkdir -p "$d"; cd "$d" || return 1
  "$ROOT/.lake/build/bin/hpl-fuzz" annot-break "$s" > p.lean
  read -r _ _ kind id < <(sed -n 2p p.lean); decls=$("$ROOT/.lake/build/bin/hpltest" --directive decls p.lean)
  tmo "$ROOT/.lake/build/bin/leaner" -T certify ${FUZZ_MUTANT:-} p.lean -o out.c $(for f in $decls; do printf -- '--decl %s ' $f; done) > /dev/null 2> err; rc=$?
  ids=$(grep -o 'error\[[a-z.-]*\]' err | sed 's/error\[\(.*\)\]/\1/' | sort -u | tr '\n' ,)
  if [ $rc = 0 ]; then echo "break $s $kind $id ACCEPTED"
  elif [ -e out.c ]; then echo "break $s $kind $id WROTE-C"
  elif grep -Eq "error\[($id)\]" err; then echo "break $s $kind $id rejected"
  elif [ -n "$ids" ]; then echo "break $s $kind $id rejected-other $ids"
  else echo "break $s $kind $id NO-DIAG: $(head -c 200 err | tr '\n' ' ')"; fi
}
export -f one tmo
broken() { seq "$SEED" $((SEED + N - 1)) | xargs -P "$JOBS" -I{} bash -c 'one {}' | sort -k2,2n; }
if [ $MUT = 0 ]; then
  ANNOT=1 tests/fuzz/fuzz.sh "$N" "$SEED" "$JOBS"; lin=$?
  broken | tee "$T/broken.log"
  bad=$(grep -cE ' (ACCEPTED|WROTE-C|NO-DIAG)' "$T/broken.log")
  echo "fuzz-annot: $N linear seeds $SEED..$((SEED + N - 1)) (fuzz.sh exit $lin), $N broken: $(grep -c ' rejected$' "$T/broken.log") rejected with the expected id, $(grep -c ' rejected-other ' "$T/broken.log") with another id, $bad failed"
  [ $lin = 0 ] && [ $bad = 0 ]
else
  for m in proj liveness borrow join; do
    export FUZZ_MUTANT="-T mutant-unique=$m"
    broken > "$T/m-$m.log"
    acc=$(grep -c ' ACCEPTED' "$T/m-$m.log"); kinds=$(grep ' ACCEPTED' "$T/m-$m.log" | awk '{print $3}' | sort | uniq -c | awk '{printf "%s=%s ", $2, $1}')
    rs=$(lake test -- --with "$FUZZ_MUTANT" reject/m3 2>&1 | grep -c '^FAIL'); [ "$rs" = 0 ] && rs=ok || rs="FAIL=$rs"
    echo "mutant $m broken ACCEPTED=$acc of $N (kinds: ${kinds:-none}) reject-suite $rs"
  done
fi
