#!/usr/bin/env bash
. "$(dirname "$0")/../Harness/memcap.sh"
set -uo pipefail
cd "$(dirname "$0")/../.."
. tests/Harness/leanc.sh
leanc() { command leanc --lto=0 "$@"; }; export -f leanc
N=${1:-20}; SEED=${2:-1}; JOBS=${3:-4}
lake build leaner hpl-fuzz hpltest >&2 || exit 2
ROOT=$PWD; T=$ROOT/.lake/memcheck; rm -rf "$T"; mkdir -p "$T"
export ROOT T
stripx() { sed -e '/^import Leaner.Annot.Expect$/d' -e 's/^@\[expect decl\] //' -e 's/, expect decl\]/]/' -e '/^@\[expect \(run\|decl\),/,/^def main/{/^def main/!d}' "$1"; }
decls() { sed -nE 's/^@\[([^]]*,)? *(expect )?decl *(,[^]]*)?\] *(.* )?def ([^ (:]+).*/\5/p' "$1"; }
leanc -c tests/run/memshim.c -o "$T/memshim.o" && leanc -c tests/Harness/live.c -o "$T/live.o" || exit 2
RUNTIME=${RUNTIME:-lean}; ALLOC=${ALLOC:-platform}; RTF="--runtime lean"; HLIVE="$T/live.o"; SHIM="$T/memshim.o -Wl,--allow-multiple-definition"; HCF=""
if [ "$RUNTIME" = hpl ]; then
  RTF="--runtime leaner -Z allow-rt --allocator $ALLOC"; HLIVE="$T/live-hpl.o"; SHIM=""; [ "$ALLOC" != mimalloc ] || HCF="-DHPL_MI_SECURE=3"
  leanc -DHPL_RUNTIME_HPL -c tests/Harness/live.c -o "$HLIVE" || exit 2
elif [ "$RUNTIME" != lean ]; then echo "memcheck: RUNTIME is lean or leaner, not $RUNTIME" >&2; exit 2; fi
OWNHEAP=0; case "$RUNTIME/$ALLOC" in leaner/mimalloc|leaner/leaner) OWNHEAP=1;; esac
export RTF HLIVE SHIM HCF RUNTIME ALLOC
hplc() { "$ROOT/.lake/build/bin/leaner" "$@" $RTF; }
export -f hplc

vg() {
  local d=$1
  leanc -O1 ${VG_CFLAGS:-} $HCF -c "$d/hpl.c" -o "$d/hpl.o" && leanc "$d/hpl.o" "$HLIVE" ${VG_EXTRA:-} $SHIM -o "$d/hpl.vg" || return 2
  local lk=definite; [ -z "${VG_DEFINITE:-}" ] || lk=none
  valgrind -q --error-exitcode=9 --suppressions="$ROOT/tests/run/memcheck.supp" --leak-check=full --errors-for-leak-kinds=$lk --show-leak-kinds=definite \
    "$d/hpl.vg" ${VG_ARGS:-} > "$d/vg.out" 2> "$d/vg.log"; local rc=$?
  [ $rc = 0 ] || return $rc
  [ -z "${VG_DEFINITE:-}" ] || [ "$(grep -c ' are definitely lost in loss record ' "$d/vg.log")" = "$VG_DEFINITE" ] || return 8
  [ ! -e "$d/ref.out" ] || cmp -s "$d/ref.out" "$d/vg.out"
}
export -f vg

d=$T/Heap; mkdir -p "$d"
stripx tests/compile/Heap.lean > "$d/ref.lean" && lean -c "$d/ref.c" "$d/ref.lean" && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" || { echo "FAIL: Heap reference build"; exit 2; }
hplc -T certify tests/compile/Heap.lean -o "$d/hpl.c" $(printf -- '--decl %s ' $(decls tests/compile/Heap.lean)) || exit 2
vg "$d" || { echo "FAIL: Heap under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: Heap clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"

for spec in "compile/Narrow:sumTo sumLit loopN getAt prodLoop" "compile/Version:sumRange loopN loopS rowSum scaleRow matmul keepRange" \
    "compile/Inline:evalA mulAv evalSum mix mixLoop" "compile/BorrowStride:mk heapify afterSet fieldAfter shared oob" "compile/JpBorrow:count mixed consts valOf grow pick unread pickIO unreadIO" \
    "compile/Slice:ext rev app revShared appShared appSelf appLoop pflip pflipS pflipKeep pflipBoth flips rotate insertAt swapHalves dup cat2 revTree revTree2 rotAll rotateS rotateBoth inPlace" \
    "compile/Hoist:axpy bump xorBytes keepOld readOld readAfter callIn" \
    "compile/Sum:find useFind mk area bump bump2 twice chain exc useExc optF useOptF optP exP optS exS nest useAll libFind libIdx viaLoop pairLoop twicePair usePair mkPair" \
    "compile/Reuse:Tree.insert Tree.find Tree.sum flipAB abSum bump mapAdd revAcc swapPairs pairsSum" \
    "compile/Fuse:mapSum mapFloat mapNat filtSum dot keepIn chain chain2 chain3 countBig across buildSum fbuildSum bbuildSum panicky twice part viaFn" \
    "shared/Closure:strs strLen strEq cfg cfgShow papScalar papFloat papBool papBorrow papLib papExt mkOp runOp runOps pickOp over over2 hApply hApplyF hApplyB hApplyN useConsts" \
    "compile/ListFuse:rangeSum rangeFilter rangeTwice zipIdxSum zipOther zipTwice queens safe mapFilter filterMapSum flatSum toListSum big panicky usedTwice callStep exits collect arrToList u64s panickyList sharedAfter peek" \
    "compile/Trmc:bump insertSorted mapNT keepOdd app ones pmap Tree.ins Tree.inc bump64" \
    "compile/Lambda:sumMap scaleAll tagAll countIf mkLam mkF mkCap runOp runF ops applyAll runOps dropped twice knownCall knownField sortBy viaTable pick compose useOpt mkG1 runG1 mkG2 runG2 iter callIter add3" "run/Audit:wrapGuard cnt stp shrink swapArr alias2 midPanic rev tri le bump swaps bsum viaJp panicky bigLoop usePair big useOver fillOpt"; do
  p=${spec%%:*}; n=${p##*/}; d=$T/$n; mkdir -p "$d"
  stripx "tests/$p.lean" > "$d/src.lean" && lean -c "$d/ref.c" "$d/src.lean" && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" 2> /dev/null || { echo "FAIL: $n reference build"; exit 2; }
  hplc -T certify "$d/src.lean" -o "$d/hpl.c" $(printf -- '--decl %s ' ${spec#*:}) || exit 2
  vg "$d" || { echo "FAIL: $n under valgrind (or stdout differs from the reference)"; head -30 "$d/vg.log"; exit 1; }
  echo "ok: $n clean under valgrind"
done
d=$T/Unbox; mkdir -p "$d"
lean -c "$d/ref.c" tests/compile/Unbox.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" 2>/dev/null || { echo "FAIL: Unbox reference build"; exit 2; }
hplc -T certify tests/compile/Unbox.lean -o "$d/hpl.c" $(printf -- '--decl %s ' $(decls tests/compile/Unbox.lean)) 2>/dev/null || exit 2
vg "$d" || { echo "FAIL: Unbox under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: Unbox clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"
d=$T/Par; mkdir -p "$d"
lean --root=library -o "$d/LeanerPar.olean" -c "$d/LeanerPar.c" library/LeanerPar.lean && leanc -O1 -c "$d/LeanerPar.c" -o "$d/LeanerPar.o" || { echo "FAIL: LeanerPar build"; exit 2; }
LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}" lean -c "$d/ref.c" tests/run/Par.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$d/LeanerPar.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" 2>/dev/null || { echo "FAIL: Par reference build"; exit 2; }
pt=""; vd=""; [ "$RUNTIME" != leaner ] || { pt="--threads 3"; vd=2; [ "$OWNHEAP" = 0 ] || vd=0; }
LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}" hplc -T certify tests/run/Par.lean -o "$d/hpl.c" $(printf -- '--decl %s ' scale affine matmul ragged shared nested lookup) $pt || exit 2
HPL_THREADS=4 VG_DEFINITE=$vd VG_EXTRA="$d/LeanerPar.o" vg "$d" || { echo "FAIL: Par under valgrind"; grep -v 'index out of bounds' "$d/vg.log" | head -30; exit 1; }
echo "ok: Par clean under valgrind on 4 threads ($(grep -c . "$d/vg.out") lines equal to the reference)$([ "${vd:-0}" = 0 ] || echo "; the 2 frozen values its 2 definite losses")"
d=$T/ParNat; mkdir -p "$d"
(lake -q build LeanerPar > /dev/null 2>&1 || lake build LeanerPar >&2) && leanc -O1 -c .lake/build/ir/LeanerPar.c -o "$d/LeanerPar.o" || { echo "FAIL: ParNat: LeanerPar build"; exit 2; }
LEAN_PATH="$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}" lean -c "$d/ref.c" tests/run/ParNat.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$d/LeanerPar.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" 2>/dev/null || { echo "FAIL: ParNat reference build"; exit 2; }
pt=""; [ "$RUNTIME" != leaner ] || pt="--threads 3"
LEAN_PATH="$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}" hplc -T certify tests/run/ParNat.lean -o "$d/hpl.c" --decl shift $pt || exit 2
HPL_THREADS=4 VG_EXTRA="$d/LeanerPar.o" vg "$d" || { echo "FAIL: ParNat under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: ParNat clean under valgrind on 4 threads ($(grep -c . "$d/vg.out") lines equal to the reference)"
d=$T/IO; mkdir -p "$d"
stripx tests/compile/IO.lean > "$d/ref.lean" && lean -c "$d/ref.c" "$d/ref.lean" && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" || { echo "FAIL: IO reference build"; exit 2; }
hplc -T certify tests/compile/IO.lean -o "$d/hpl.c" $(printf -- '--decl %s ' $(decls tests/compile/IO.lean)) || exit 2
vg "$d" || { echo "FAIL: IO under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: IO clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"

if [ "$RUNTIME" = hpl ]; then echo "skip: Defer: with main compiled by hpl the defer queue grows"; else
d=$T/Defer; mkdir -p "$d"
stripx tests/compile/Defer.lean > "$d/ref.lean" && lean -c "$d/ref.c" "$d/ref.lean" && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" || { echo "FAIL: Defer reference build"; exit 2; }
hplc -T certify tests/compile/Defer.lean -o "$d/hpl.c" --decl step --decl build --decl sum --defer-free step=64 2>/dev/null || exit 2
vg "$d" || { echo "FAIL: Defer under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: Defer clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"
fi

export LEAN_PATH="$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
d=$T/Drop; mkdir -p "$d"
stripx tests/compile/Drop.lean > "$d/src.lean" && lean -c "$d/ref.c" "$d/src.lean" && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$ROOT/.lake/build/ir/Leaner/Annot.c.o.export" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" || { echo "FAIL: Drop reference build"; exit 2; }
hplc -T certify "$d/src.lean" -o "$d/hpl.c" 2>/dev/null || exit 2
for fl in "" -DHPL_POOL_BYTES=0 -DHPL_POOL_BYTES=24; do
  VG_CFLAGS="$fl" VG_EXTRA="$ROOT/.lake/build/ir/Leaner/Annot.c.o.export" vg "$d" || { echo "FAIL: Drop under valgrind${fl:+ at $fl}"; head -30 "$d/vg.log"; exit 1; }
done
echo "ok: Drop clean under valgrind at the pool's default, bound 0 and one cell ($(grep -c . "$d/vg.out") lines equal to the reference)"
d=$T/Consume; mkdir -p "$d"
stripx tests/compile/Consume.lean > "$d/ref.lean" && lean -c "$d/ref.c" "$d/ref.lean" && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" || { echo "FAIL: Consume reference build"; exit 2; }
hplc -T certify tests/compile/Consume.lean -o "$d/hpl.c" 2>/dev/null || exit 2
for fl in "" -DHPL_POOL_BYTES=0; do
  VG_CFLAGS="$fl" vg "$d" || { echo "FAIL: Consume under valgrind${fl:+ at $fl}"; head -30 "$d/vg.log"; exit 1; }
done
echo "ok: Consume clean under valgrind at the pool's default and bound 0 ($(grep -c . "$d/vg.out") lines equal to the reference)"

d=$T/FFI; mkdir -p "$d"
.lake/build/bin/leaner --c-header "$d/ffi.h" tests/ffi/FFI.lean && leanc -O1 -c -I"$d" tests/ffi/ffi.c -o "$d/ffi.o" && leanc -c tests/shared/annot_stub.c -o "$d/stub.o" || exit 2
lean -c "$d/ref.c" tests/ffi/FFI.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$d/ffi.o" "$d/stub.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" 2>/dev/null || { echo "FAIL: FFI reference build"; exit 2; }
hplc -T certify tests/ffi/FFI.lean -o "$d/hpl.c" -Z allow-boxed --decl ptrTest --decl mkVtx --decl scaleUnique --decl scaleShared --decl frames --decl ownedRead --decl mixedTest --decl axpyTest 2>/dev/null || exit 2
VG_EXTRA="$d/ffi.o $d/stub.o" vg "$d" || { echo "FAIL: FFI under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: FFI clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"

d=$T/Soa; mkdir -p "$d"
lean -c "$d/ref.c" tests/compile/Soa.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$ROOT/.lake/build/ir/Leaner/Annot.c.o.export" -o "$d/ref" && "$d/ref" > "$d/ref.out" 2>/dev/null || { echo "FAIL: Soa reference build"; exit 2; }
hplc -T certify tests/compile/Soa.lean -o "$d/hpl.c" $(printf -- '--decl %s ' build step sumX ops qs nonlin copied bumpU viaCopy) 2>/dev/null || exit 2
grep -q planar "$d/hpl.c" || { echo "FAIL: Soa: no planar array"; exit 1; }
VG_EXTRA="$ROOT/.lake/build/ir/Leaner/Annot.c.o.export" vg "$d" || { echo "FAIL: Soa under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: Soa clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"

d=$T/Stride; mkdir -p "$d"
lean -c "$d/ref.c" tests/compile/Stride.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" 2>/dev/null || { echo "FAIL: Stride reference build"; exit 2; }
hplc -T certify tests/compile/Stride.lean -o "$d/hpl.c" $(printf -- '--decl %s ' hpush hpop heapSort names triples bump total mixed) 2>/dev/null || exit 2
grep -q 'strided' "$d/hpl.c" || { echo "FAIL: Stride: no strided array"; exit 1; }
vg "$d" || { echo "FAIL: Stride under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: Stride clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"
for n in StructSum StructSumUaf; do
  d=$T/$n; mkdir -p "$d"
  lean -c "$d/ref.c" "tests/run/$n.lean" && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$T/live.o" -o "$d/ref" && "$d/ref" > "$d/ref.out" || { echo "FAIL: $n reference build"; exit 2; }
  hplc -T certify "tests/run/$n.lean" -o "$d/hpl.c" 2>/dev/null || exit 2
  grep -q 'switch (x_[0-9]*\.f0\.tag)' "$d/hpl.c" || { echo "FAIL: $n: no count by tag of the struct's sum field"; exit 1; }
  vg "$d" || { echo "FAIL: $n under valgrind (or stdout differs from the reference)"; head -30 "$d/vg.log"; exit 1; }
  echo "ok: $n clean under valgrind"
done
if [ "$RUNTIME" = hpl ]; then echo "skip: Unique, Spine: their shared arguments come from a library Lean compiles, which needs Lean's runtime"; else
leanlib() { mkdir -p "$1/o/tests/compile" && lean -o "$1/o/tests/compile/$2.olean" -c "$1/lib.c" "tests/compile/$2.lean" && leanc -O1 -c "$1/lib.c" -o "$1/lib.o"; }
d=$T/Unique; mkdir -p "$d"; A=$ROOT/.lake/build/ir/Leaner/Annot.c.o.export
leanlib "$d" UniqueLib && LEAN_PATH="$d/o:$LEAN_PATH" lean -c "$d/ref.c" tests/compile/Unique.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$d/lib.o" "$A" -o "$d/ref" && "$d/ref" > "$d/ref.out" || { echo "FAIL: Unique reference build"; exit 2; }
LEAN_PATH="$d/o:$LEAN_PATH" hplc -T certify tests/compile/Unique.lean -o "$d/hpl.c" 2>/dev/null || exit 2
VG_EXTRA="$d/lib.o $A" vg "$d" || { echo "FAIL: Unique under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: Unique clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"
d=$T/Spine; mkdir -p "$d"
leanlib "$d" SpineLib && LEAN_PATH="$d/o:$LEAN_PATH" lean -c "$d/ref.c" tests/compile/Spine.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$d/lib.o" "$A" -o "$d/ref" && "$d/ref" > "$d/ref.out" || { echo "FAIL: Spine reference build"; exit 2; }
LEAN_PATH="$d/o:$LEAN_PATH" hplc -T certify tests/compile/Spine.lean -o "$d/hpl.c" 2>/dev/null || exit 2
VG_EXTRA="$d/lib.o $A" vg "$d" || { echo "FAIL: Spine under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: Spine clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"
fi

d=$T/Callback; mkdir -p "$d"
.lake/build/bin/leaner --c-header "$d/callback.h" tests/ffi/Callback.lean && leanc -O1 -c -I"$d" tests/ffi/callback.c -o "$d/cb.o" || exit 2
lean -c "$d/ref.c" tests/ffi/Callback.lean && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$d/cb.o" "$T/FFI/stub.o" -lpthread -o "$d/ref" \
  && "$d/ref" 1000 > "$d/ref.out" 2>/dev/null || { echo "FAIL: Callback reference build"; exit 2; }
hplc -T certify tests/ffi/Callback.lean -o "$d/hpl.c" -Z allow-boxed --decl audio --decl fill --decl mix --decl grow --decl decay 2>/dev/null || exit 2
VG_ARGS=1000 VG_EXTRA="$d/cb.o $T/FFI/stub.o -lpthread" vg "$d" || { echo "FAIL: Callback under valgrind"; head -30 "$d/vg.log"; exit 1; }
echo "ok: Callback clean under valgrind ($(grep -c . "$d/vg.out") lines equal to the reference)"

[ "$OWNHEAP" = 0 ] || { echo "skip: planted bugs: provider $ALLOC's blocks are not the C library's, valgrind sees no free of them"; plant() { :; }; }
[ "$OWNHEAP" = 1 ] || plant() {
  local p=$T/plant-$1; mkdir -p "$p"
  awk -v fn="$2" "$3" "$T/Heap/hpl.c" > "$p/hpl.c"
  cmp -s "$p/hpl.c" "$T/Heap/hpl.c" && { echo "FAIL: plant $1: edit did not apply"; exit 1; }
  if vg "$p"; then echo "FAIL: plant $1 not detected"; exit 1; fi
  grep -qE "$4" "$p/vg.log" || { echo "FAIL: plant $1: no '$4' in report"; head -20 "$p/vg.log"; exit 1; }
  echo "ok: planted $1 detected: $(grep -m1 -E "$4" "$p/vg.log" | sed 's/^==[0-9]*== //')"
}
dd=listSum; [ "$RUNTIME" != leaner ] || dd=treeSum
plant double-dec $dd '$0=="/* hpl: " fn " */"{f=1} f&&$0=="x_2 = lean_ctor_get(x_0, 0);"{print "lean_dec(x_0);"; f=0} {print}' 'Invalid (free|read|write)'
plant missing-inc treeMirror '$0=="/* hpl: " fn " */"{f=1} f&&$0=="lean_inc(x_3);"{f=0; next} {print}' 'Invalid (free|read|write)'

one() {
  s=$1; d=$T/f$s; mkdir -p "$d"
  "$ROOT/.lake/build/bin/hpl-fuzz" "$s" > "$d/p.lean"
  decls=$(.lake/build/bin/hpltest --directive decls "$d/p.lean")
  lean -c "$d/ref.c" "$d/p.lean" > "$d/log" 2>&1 && leanc -O1 -c "$d/ref.c" -o "$d/ref.o" && leanc "$d/ref.o" "$T/live.o" -o "$d/ref" \
    && hplc -T certify "$d/p.lean" -o "$d/hpl.c" ${HPL_MEMCHECK_FLAGS:-} $(for f in $decls; do printf -- '--decl %s ' $f; done) >> "$d/log" 2>&1 \
    || { echo "FAIL seed $s: build: $(head -c 200 "$d/log")"; return 1; }
  timeout 60 "$d/ref" > "$d/ref.out" 2>/dev/null
  vg "$d" || { echo "FAIL seed $s: valgrind (see $d/vg.log): $(grep -m1 -E '^==[0-9]+== [A-Z]' "$d/vg.log")"; return 1; }
  rm -rf "$d"
}
export -f one
seq "$SEED" $((SEED + N - 1)) | xargs -P "$JOBS" -I{} bash -c 'one {}' | tee "$T/log"
f=$(grep -c '^FAIL' "$T/log")
pb="2 planted bugs"; [ "$OWNHEAP" = 0 ] || pb="no planted bugs"
echo "memcheck: Heap, $pb, $N fuzz programs (seeds $SEED..$((SEED + N - 1))), $f failed"
[ "$f" = 0 ]
