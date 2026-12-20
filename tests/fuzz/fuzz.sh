#!/usr/bin/env bash
. "$(dirname "$0")/../Harness/memcap.sh"
set -uo pipefail
cd "$(dirname "$0")/../.."
AT=""
if [ "${1:-}" = --at ]; then
  AT=$(git rev-parse --short=9 "${2:?--at REV}") || exit 2; shift 2
  W=$PWD/.lake/fuzz-at/$AT
  if [ ! -d "$W" ]; then
    mkdir -p "$W" && git archive "$AT" | tar -x -C "$W" || exit 2
    [ -d .lake/build ] && mkdir -p "$W/.lake" && cp -a .lake/build "$W/.lake/build"
  fi
  (cd "$W" && lake build leaner >&2) || { echo "fuzz: lake build leaner failed at $AT (in $W)" >&2; exit 2; }
  (cd "$W" && lake build hpl-check >&2) || echo "fuzz: $AT has no hpl-check: its hpl runs -T oracle" >&2
  export HPL_BIN=$W/.lake/build/bin/leaner HPL_CHECK_BIN=$W/.lake/build/bin/hpl-check
  [ -x "$HPL_CHECK_BIN" ] || HPL_CHECK_BIN=$HPL_BIN
fi
REV=${AT:-${HPL_REV:-$([ -n "${HPL_BIN:-}" ] && echo unknown || git rev-parse --short=9 HEAD 2> /dev/null || echo unknown)}}
. tests/Harness/leanc.sh
. tests/Harness/tmo.sh
MODE=gen; TABLE=; CLASSIFY=
case ${1:-} in --table) MODE=file; TABLE=${2:?--table FILE}; shift 2;; --classify) MODE=file; CLASSIFY=1; shift;; --files) MODE=file; shift;; esac
if [ $MODE = gen ]; then
  N=${1:?usage: tests/fuzz/fuzz.sh [--at REV] N SEED [JOBS] | [--at REV] (--files | --classify | --table TABLE) FILE-OR-SEED...}; SEED=${2:?SEED}; JOBS=${3:-${HPL_FUZZ_JOBS:-$([ -n "${ALIAS:-}" ] && echo 3 || echo 4)}}; BATCH=${HPL_FUZZ_BATCH:-$([ -n "${ALIAS:-}" ] && echo 5 || echo 25)}
fi
lake build leaner hpl-fuzz hpltest >&2 || exit 2
ROOT=$PWD; mkdir -p "$ROOT/tests/fuzz/fuzz-failures"
if [ $MODE = gen ]; then T=${HPL_FUZZ_DIR:-$ROOT/.lake/fuzz}; rm -rf "$T"; else T=$ROOT/.lake/fuzz-file; fi
mkdir -p "$T"
CACHE=${HPL_FUZZ_CACHE:-$HOME/.cache/hpl-fuzz}; mkdir -p "$CACHE"
LIB=$(lean --print-prefix)/lib/lean
leanc -c tests/Harness/live.c -o "$T/live.o" || exit 2
AO=""; [ -n "${ANNOT:-}${ALIAS:-}" ] && { leanc -c .lake/build/ir/Leaner/Annot.c -o "$T/annot.o" || exit 2; AO="$T/annot.o"; }
export AO
TOOL=$( (lean --version; leanc --version 2>&1 | head -1; sed -n 's/^cc=//p' "$HPL_TEST_GEN/config.sh"; cat tests/Harness/live.c) | sha256sum | cut -c1-16)
hpl_passes() {
  local b=${HPL_BIN:-$PWD/.lake/build/bin/leaner} out
  out=$("$b" -Z list-passes 2> /dev/null) || out=""
  [ -n "$out" ] || out=$("$b" -Z disable=no-such-pass 2>&1 | sed -n 's/.*(known: \(.*\)).*/\1/p' | tr -d ' ' | tr ',' '\n')
  [ -n "$out" ] || { echo "fuzz: cannot list the passes of $b" >&2; return 1; }
  echo "$out"
}
GEN=""; VARIANTS=all
if [ -n "${PASSES:-}" ]; then
  GEN=stress
  if [ "$MODE" = gen ] && [ -z "${SPLIT:-}${HPL_FUZZ_VARIANTS:-}" ]; then
    passes=$(hpl_passes | tr '\n' ' ') || exit 2
    VARIANTS="all ${passes}nounbox"
  fi
fi
if [ -n "${ANNOT:-}" ]; then GEN=annot; export LEAN_PATH="$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"; fi
if [ -n "${ALIAS:-}" ]; then GEN=alias; export LEAN_PATH="$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"; export ORACLE=${ORACLE:-1}; fi
HPL_BIN=${HPL_BIN:-$ROOT/.lake/build/bin/leaner}
export HPL_BIN HPL_CHECK_BIN=${HPL_CHECK_BIN:-$HPL_BIN} ASAN=${ASAN:-} ORACLE=${ORACLE:-}; [ "$ORACLE" != 0 ] || ORACLE=""
[ -z "$ASAN" ] || export ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0}
SPLIT=${SPLIT:-}; [ -n "$SPLIT" ] && { VARIANTS="all noclone split3"; [ -z "${ANNOT:-}${ALIAS:-}" ] || { echo "fuzz: SPLIT=1 has no annot generator; unset ANNOT" >&2; exit 2; }; }
[ $MODE = gen ] || { SPLIT=; VARIANTS=all; }
VARIANTS=${HPL_FUZZ_VARIANTS:-$VARIANTS}
RUNTIME=${RUNTIME:-lean}; ALLOC=${ALLOC:-mimalloc}; RTF="--runtime lean"; HLIVE="$T/live.o"; HMI="$LIB/libmimalloc_paranoid.a"; HCF=""
if [ "$RUNTIME" = hpl ]; then
  [ -z "$SPLIT" ] || { echo "fuzz: RUNTIME=leaner has no SPLIT=1 (a library module has no start)" >&2; exit 2; }
  RTF="--runtime leaner -Z allow-rt --allocator $ALLOC --root hpl_rt_live_blocks"; HLIVE="$T/live-hpl.o"; HMI=""; [ "$ALLOC" != mimalloc ] || HCF="-DHPL_MI_SECURE=3"
  leanc -DHPL_RUNTIME_HPL -c tests/Harness/live.c -o "$HLIVE" || exit 2
elif [ "$RUNTIME" != lean ]; then echo "fuzz: RUNTIME is lean or leaner, not $RUNTIME" >&2; exit 2; fi
TARGET=${TARGET:-}; RUN=""
if [ -n "$TARGET" ]; then
  [ "$RUNTIME" = hpl ] || { echo "fuzz: TARGET needs RUNTIME=leaner" >&2; exit 2; }
  [ -n "${HPL_CROSS_SHELL:-}" ] || { echo "fuzz: TARGET needs the cross shell: nix develop .#cross -c tests/fuzz/fuzz.sh ..." >&2; exit 2; }
  RTF="$RTF --target $TARGET"; RUN="$ROOT/runtime/leanrt/cross.sh run $TARGET"
  [ -z "${ANNOT:-}${ALIAS:-}" ] || { echo "fuzz: TARGET has no ANNOT/ALIAS generator (Leaner.Annot's C is the host's)" >&2; exit 2; }
  XLIB=$(runtime/leanrt/cross.sh lib "$TARGET") || exit 2
  TOOL=$(echo "$TOOL $TARGET $XLIB" | sha256sum | cut -c1-16)
fi
export ROOT T LIB CACHE TOOL GEN VARIANTS SPLIT RUNTIME RTF HLIVE HMI HCF TARGET RUN MODE
bad() { echo "$2"; echo "$1" > class; return 1; }
refused() { bad "refused $(grep -om1 'error\[[^]]*\]' "$1" 2> /dev/null | head -1 || true)" "$2"; }
run_one() {
  d=$1; shift; mkdir -p "$d"; cd "$d" || return 2
  rm -f class; [ $# = 0 ] || tmo "$ROOT/.lake/build/bin/hpl-fuzz" "$@" > p.lean
  decls=$("$ROOT/.lake/build/bin/hpltest" --directive decls p.lean)
  src=p.lean; lo=""; sp=$SPLIT
  [ $MODE = file ] && grep -q '^-- user$' p.lean && sp=1
  if [ -n "$sp" ]; then
    sed '/^-- user$/,$d' p.lean > FuzzLib.lean; sed '1,/^-- user$/d' p.lean > FuzzUser.lean; src=FuzzUser.lean; lo=lib.ref.o
    export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
    lean -o FuzzLib.olean -c lib.ref.c FuzzLib.lean > lib.ref.log 2>&1 || { bad lean-rejects "lean rejected the generated library (generator bug): $(grep -m1 error lib.ref.log | head -c 200)"; return 1; }
  fi
  key=$( (echo "$TOOL"; cat p.lean) | sha256sum | cut -c1-32)
  if [ -f "$CACHE/$key.out" ] && [ -f "$CACHE/$key.err" ]; then cp "$CACHE/$key.out" ref.out; cp "$CACHE/$key.rc" ref.rc; cp "$CACHE/$key.err" ref.err; echo hit > cache
  else
    echo miss > cache
    lean -c ref.c $src > ref.log 2>&1 || { bad lean-rejects "lean rejected the generated program (generator bug): $(grep -m1 error ref.log | head -c 200)"; return 1; }
    if [ -n "$TARGET" ]; then
      "$ROOT/runtime/leanrt/cross.sh" cc "$TARGET" ref.c ref.exe "$ROOT/tests/Harness/live.c" > ref.cc.log 2>&1 || { bad fail "C compile of ref for $TARGET failed: $(head -c 300 ref.cc.log)"; return 1; }
    else
      leanc -O3 -c ref.c -o ref.o && { [ -z "$lo" ] || leanc -O3 -c lib.ref.c -o $lo; } && leanc ref.o $lo "$T/live.o" $AO "$LIB/libmimalloc_paranoid.a" -o ref.exe || { bad fail "C compile of ref failed"; return 1; }
    fi
    timeout 120 $RUN ./ref.exe > ref.out 2> ref.err < /dev/null; echo $? > ref.rc
    [ "$(cat ref.rc)" = 137 ] && { bad fail "Lean's own build was killed (exit 137: memory limit HPL_MEM_MAX=${HPL_MEMCAP:-none}?), not cached"; return 1; }
    cp ref.out "$CACHE/$key.out.$$"; cp ref.rc "$CACHE/$key.rc.$$"; cp ref.err "$CACHE/$key.err.$$"
    mv "$CACHE/$key.rc.$$" "$CACHE/$key.rc"; mv "$CACHE/$key.err.$$" "$CACHE/$key.err"; mv "$CACHE/$key.out.$$" "$CACHE/$key.out"
  fi
  [ "$(cat ref.rc)" = 124 ] && { bad fail "Lean's own build timed out (runaway program)"; return 3; }
  for v in $VARIANTS; do
    case $v in all) dis="";; nounbox) dis="-Z no-unbox";; soaall) dis="-Z soa=all";; noclone) dis="-Z disable=clone";; split3) dis="--split 3";; *) dis="-Z disable=$v";; esac
    dis="-T certify $dis $RTF ${HPL_FLAGS:-}"
    h=hpl-$v; cs=$h.c
    if [ -n "$sp" ]; then
      mkdir -p $h.d; cs="$h.d/FuzzLib.c $h.c"
      hpc FuzzLib.lean -o $h.d/FuzzLib.c $dis > $h.log 2>&1 \
        && hpc FuzzUser.lean -o $h.c --hpli $h.d $dis >> $h.log 2>&1 \
        && [ -s $h.d/FuzzLib.hpli ] || { refused $h.log "hpl ($v): $(head -c 300 $h.log)"; return 1; }
    else
    for try in 1 2 3 4 5 6 7; do
      hpc p.lean -o $h.c $dis $(for f in $decls; do [ "$RUNTIME" = hpl ] || printf -- '--decl %s ' $f; done) > $h.log 2>&1 && break
      [ "$GEN" = alias ] && [ $try -lt 7 ] && grep -qE 'error\[(unique|annot)\.' $h.log || { refused $h.log "hpl ($v): $(head -c 300 $h.log)"; return 1; }
      names=$(grep -E 'error\[(unique|annot)\.' $h.log | grep -oE '\bs[0-9]+[fg][0-9]+\b' | sort -u); [ -n "$names" ] || names=$(grep -oE '/-u s[0-9]+[fg][0-9]+-/' p.lean | sed 's#/-u \(.*\)-/#\1#' | sort -u)
      [ -n "$names" ] || { refused $h.log "hpl ($v): refused a program with no annotation left: $(head -c 300 $h.log)"; return 1; }
      for n in $names; do sed -i "s#/-u $n-/unique##g; s#/-c $n-/u\([A-Z]\)#p\1#g; s#/-m $n-/copy#id#g" p.lean; echo $n >> stripped; done
    done
    fi
    cs="$cs $(ls $h.d/FuzzLib.part*.c $h.part*.c 2>/dev/null)"
    for f in $decls; do
      [ "$(for c in $cs; do sed -n '/generated by hpl/,$p' $c; done | grep -c "^/\* hpl: $f \*/\$")" = 1 ] || { refused $h.log "$f not defined by hpl ($v)"; return 1; }
    done
    lo=""; [ -z "$sp" ] || { lo=$h.d/FuzzLib.o; leanc -O3 -c $h.d/FuzzLib.c -o $lo; for c in $h.d/FuzzLib.part*.c; do [ -f $c ] || continue; leanc -O3 -c $c -o ${c%.c}.o && lo="$lo ${c%.c}.o"; done; } || { bad fail "C compile of hpl's library ($v) failed"; return 1; }
    san=""; sanl=""; [ -z "$ASAN" ] || { san="-fsanitize=address -fno-omit-frame-pointer"; sanl="$san -static-libasan"; }
    if [ -n "$TARGET" ]; then
      HPL_CROSS_CFLAGS="$HCF -DHPL_RUNTIME_HPL" "$ROOT/runtime/leanrt/cross.sh" cc "$TARGET" $h.c $h.exe $(ls $h.part*.c 2>/dev/null) "$ROOT/tests/Harness/live.c" > $h.cc.log 2>&1 || { bad fail "C compile of hpl ($v) for $TARGET failed: $(head -c 300 $h.cc.log)"; return 1; }
    else
    po=""; for c in $h.part*.c; do [ -f $c ] && leanc -O3 $san $HCF -c $c -o ${c%.c}.o && po="$po ${c%.c}.o"; done; leanc -O3 $san $HCF -c $h.c -o $h.o && leanc $sanl $h.o $po $lo "$HLIVE" $AO $HMI -o $h.exe || { bad fail "C compile of hpl ($v) failed: $(grep -m1 error $h.cc.log 2> /dev/null | head -c 200)"; return 1; }
    fi
    timeout 120 $RUN ./$h.exe > $h.out 2> $h.err < /dev/null; echo $? > $h.rc
    grep -v ' *leak ' ref.out > ref.nl; grep -v ' *leak ' $h.out > $h.nl
    grep -Ev '^backtrace:|^Error: index out of bounds|\+0x[0-9a-f]+\) \[0x' ref.err > ref.errf; grep -Ev '^backtrace:|^Error: index out of bounds|\+0x[0-9a-f]+\) \[0x' $h.err > $h.errf
    { [ -z "$(LC_ALL=C comm -23 <(LC_ALL=C sort ref.errf) <(LC_ALL=C sort $h.errf))" ] && { [ "$(wc -l < ref.errf)" != "$(wc -l < $h.errf)" ] || cmp -s ref.errf $h.errf; }; } || { bad fail "stderr differs, passes off: $v (: a dropped or reordered panic): $(diff ref.errf $h.errf | head -4 | tr '\n' ' ')"; return 1; }
    cmp -s ref.nl $h.nl && cmp -s ref.rc $h.rc || { bad fail "outputs differ, passes off: $v (rc $(cat ref.rc) vs $(cat $h.rc)): $(diff ref.nl $h.nl | head -4 | tr '\n' ' ')"; return 1; }
    [ "$(grep -c ' *leak ' $h.out)" = "${EXPECT_LEAKS:-$(grep -c ' *leak ' ref.out)}" ] && ! grep ' *leak ' $h.out | grep -qv 'leak 0$' \
      || { bad fail "live heap blocks changed, passes off: $v: $(grep ' *leak ' $h.out | grep -v 'leak 0$' | head -3 | tr '\n' ' ')"; return 1; }
  done
  if [ -n "$ORACLE" ] && [ -z "$sp" ]; then
    sed 's/^  let \([ab]\) ← liveBlocks$/  let \1 : Nat := 0/' p.lean > o.lean
    (STEP_TIMEOUT=${ORACLE_TIMEOUT:-600} tmo "$HPL_CHECK_BIN" o.lean -T oracle ${ORACLE_FLAGS:-} -T cases=2 --only main $(for x in f0 f1 f2 f3 f4 g0 g1 g2; do grep -qE "def [A-Za-z0-9_]*$x( |\$)" o.lean && printf -- '--only %s ' $x; done) -T oracle-main) > o.log 2>&1; orc=$?
    if [ $orc = 137 ] || grep -qE '^FAIL: .*(timed out after|killed)' o.log; then echo skip > oskip; return 0; fi
    grep -qP '^oracle\t(mismatch|bug|leak)\t' o.log && { bad fail "oracle: $(grep -P '^oracle\t(mismatch|bug|leak)\t' o.log | head -2 | cut -f2,4,5 | tr '\t\n' '  ') $(grep -P '^oracle\t(mismatch|bug|leak)\t' o.log | grep -o 'after=bug: [^\t]*' | head -1 | cut -c1-200)"; return 1; }
    [ $orc = 0 ] || [ $orc = 1 ] || { bad fail "oracle: -T oracle exit $orc: $(tail -c 300 o.log | tr '\n' ' ')"; return 1; }
  fi
}
hpc() {
  if [ "${FUZZ_PASSCACHE:-}" != 1 ]; then tmo "$HPL_BIN" "$@"; return; fi
  tmo "$HPL_BIN" "$@" --pass-cache pc || return
  tmo "$HPL_BIN" "$@" --pass-cache pc -T pass-cache-check -Z timings 2> pc.err > /dev/null \
    && grep -q 'passcache	hit' pc.err || { echo "pass cache: no checked hit: $(grep -v '^time' pc.err | head -c 300)"; return 1; }
}
export -f run_one tmo hpc bad refused
alias_line() {
  [ "$GEN" != alias ] || echo "alias $1+$2 stripped=$(sort -u "$3/stripped" 2>/dev/null | wc -l)/$(head -1 "$3/p.lean" 2>/dev/null | grep -oE '\bs[0-9]+[fg][0-9]+\b' | wc -l) oracle=$(grep -cP '^oracle\tmain\t' "$3/o.log" 2>/dev/null) oskip=$([ -f "$3/oskip" ] && echo 1 || echo 0)"
}
export -f alias_line
batch() {
  local s=$1 c=$2 d why rc h r1 r2 fx one mode=batch; d=$T/b$s-$c; EXPECT_LEAKS=$c; export EXPECT_LEAKS
  fx=$ROOT/tests/fuzz/fuzz-failures/seed-$s; one="$s"; [ -z "$SPLIT" ] || { fx=$fx.split; one="split $s 1"; mode=split; }
  [ -z "$TARGET" ] || fx=$fx.$TARGET
  [ "$GEN" != alias ] || fx=$fx.alias
  if [ "$c" = 1 ]; then
    rm -f "$fx.lean"
    why=$(run_one "$d" $one $GEN); rc=$?; echo "cache $s $(cat "$d/cache" 2>/dev/null)"
    alias_line "$s" 1 "$d"
    [ $rc = 0 ] || [ -n "$why" ] || why="no reason (exit $rc): $(cat "$d"/*.log 2>/dev/null | grep -m1 '^FAIL: ')"
    [ $rc = 0 ] && { rm -rf "$d"; return 0; }
    [ $rc = 3 ] && { echo "SKIP seed $s: $why"; rm -rf "$d"; return 0; }
    cp "$d/p.lean" "$fx.lean"
    echo "FAIL seed $s: $why"; return 1
  fi
  why=$(run_one "$d" $mode "$s" "$c" $GEN); rc=$?; echo "cache $s+$c $(cat "$d/cache" 2>/dev/null)"
  [ $rc = 0 ] || [ -n "$why" ] || why="no reason (exit $rc): $(cat "$d"/*.log 2>/dev/null | grep -m1 '^FAIL: ')"
  alias_line "$s" "$c" "$d"
  [ $rc = 0 ] && { rm -rf "$d"; return 0; }
  echo "batch $s+$c failed ($why); halving"
  if [ "$GEN" = alias ]; then rm -rf "$d.f"; mv "$d" "$d.f"; else rm -rf "$d"; fi
  h=$((c / 2)); batch "$s" "$h"; r1=$?; batch $((s + h)) $((c - h)); r2=$?
  [ $r1 = 0 ] && [ $r2 = 0 ] && echo "FAIL batch $s+$c: $why; neither half fails alone; reproduce: hpl-fuzz $mode $s $c $GEN > p.lean, then as tests/fuzz/fuzz.sh run_one" \
    && [ "$GEN" = alias ] && cp "$d.f/p.lean" "$ROOT/tests/fuzz/fuzz-failures/batch-$s+$c.alias.lean"
  rm -rf "$d.f"
  return 1
}
export -f batch
fileone() {
  local a=$1 exp=$2 n src d s cls detail why rc got ok
  if [ -f "$a" ]; then n=$(basename "$a" .lean); src=$(realpath "$a"); else n=seed-$a; src=$ROOT/tests/fuzz/fuzz-failures/seed-$a.lean; fi
  d=$T/$n; rm -rf "$d"; mkdir -p "$d"
  if [ -f "$src" ]; then cp "$src" "$d/p.lean"; else tmo "$ROOT/.lake/build/bin/hpl-fuzz" "$a" $GEN > "$d/p.lean"; fi
  s=${n#seed-}
  [[ $s =~ ^[0-9]+$ ]] && [ -f "$src" ] && ! tmo "$ROOT/.lake/build/bin/hpl-fuzz" "$s" | cmp -s - "$d/p.lean" && echo "$n generator-drift"
  cls=ok; detail=-
  why=$(run_one "$d"); rc=$?
  [ $rc = 0 ] || { cls=$(cat "$d/class" 2> /dev/null || echo fail); detail=$why; }
  if [ -n "$CLASSIFY" ]; then printf '%s\t%s\n' "$a" "$cls"; return 0; fi
  if [ -n "$TABLE" ]; then
    got=$cls
    if [ "${exp%% *}" = refused ] && [ "$exp" != "refused " ]; then ok=; [ "$got" = "$exp" ] && ok=1; else ok=; [ "${got%% *}" = "${exp%% *}" ] && ok=1; fi
    if [ -n "$ok" ]; then echo "$n ok ($got)"; else echo "$n FAIL expected '$exp', got '$got': $detail"; return 1; fi
    return 0
  fi
  if [ "$cls" = ok ]; then echo "$n ok"; else echo "$n FAIL $cls: $detail"; return 1; fi
}
fileline() { local f cls id; IFS=$'\t' read -r f cls id <<< "$1"; fileone "$f" "$cls $id"; }
if [ $MODE = file ]; then
  export CLASSIFY TABLE
  export -f fileone fileline
  if [ -n "$TABLE" ]; then grep -v '^$' "$TABLE"; else [ $# = 0 ] || printf '%s\n' "$@"; fi \
    | xargs -d '\n' -P "${HPL_FUZZ_JOBS:-4}" -n1 bash -c 'fileline "$1"' _
  exit $(( $? != 0 ))
fi
last=$((SEED + N - 1))
for ((s = SEED; s <= last; s += BATCH)); do c=$BATCH; ((s + c - 1 > last)) && c=$((last - s + 1)); echo "$s $c"; done \
  | xargs -P "$JOBS" -L1 bash -c 'batch $0 $1' | tee "$T/log" >&2
KN=tests/fuzz/fuzz-known${SPLIT:+-split}${ALIAS:+-alias}.txt; touch "$KN"; f=0
for k in $(sed -n 's/^FAIL [a-z]* \([0-9+]*\):.*/\1/p' "$T/log"); do
  if grep -q "^$k " "$KN"; then echo "KNOWN seed $k $(grep "^$k " "$KN" | cut -d' ' -f2)"; else f=$((f + 1)); fi
done
while read -r k _; do
  [ -n "$k" ] && [ "${k%%+*}" -ge "$SEED" ] && [ "${k%%+*}" -le "$last" ] && ! grep -q "^FAIL [a-z]* $k:" "$T/log" && echo "FIXED seed $k passes now: remove it from $KN"
done < "$KN"
h=$(grep -c '^cache .* hit' "$T/log"); b=$(grep -c '^cache ' "$T/log")
echo "fuzz: $N programs,${SPLIT:+ two modules,} seeds $SEED..$last, $f failed (batch $BATCH, ref cache $h/$b hits)"
[ "$GEN" != alias ] || awk -v rev="$REV" -v s="$SEED" -v n="$N" '
  /^alias / { split($3, a, "[=/]"); st[$2] = a[2]; tot[$2] = a[3]; split($2, bc, "+"); sk[$2] = ($5 == "oskip=1") ? bc[2] : 0 }
  /^batch .* failed/ { bad[$2] = 1 }
  /^FAIL seed / { k = $3; sub(/:$/, "", k); fails = fails (fails ? "," : "") k; f++; bad[k "+1"] = 1 }
  /^FAIL batch / { k = $3; sub(/:$/, "", k); fails = fails (fails ? "," : "") k; f++ }
  END { for (b in st) if (!(b in bad)) { ks += st[b]; ts += tot[b]; os += sk[b] }
        printf "alias-fuzz\tcommit=%s\tseeds=%d..%d\tprograms=%d\tfailed=%d\tstripped=%d/%d\toracle_skipped=%d\tfailing=%s\n", rev, s, s + n - 1, n, f, ks, ts, os, (fails ? fails : "-") }' "$T/log"
[ "$f" = 0 ]
