#!/usr/bin/env bash
#
set -euo pipefail
need() { for c in "$@"; do command -v "$c" > /dev/null || return 1; done; }
if ! need lean cmake make zstd nm cc git curl patch; then
  [ -z "${HPL_LEANRT_NIX:-}" ] || { echo "leanrt: missing one of lean cmake make zstd nm cc git curl patch in the nix shell" >&2; exit 2; }
  exec env HPL_LEANRT_NIX=1 nix develop "$(dirname "$0")/../.." -c bash "$0" "$@"
fi
DIRONLY=; LTOV=
while [ $# -gt 0 ]; do case $1 in
  --dir) DIRONLY=1 ;;
  --lto) LTOV=${2:-}; shift ;;
  *) echo "usage: runtime/leanrt/leanrt.sh [--dir] [--lto thin|full]" >&2; exit 2 ;;
esac; shift; done
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "$ROOT"
T=$(lean --print-prefix)
COMMIT=$(lean --version | sed -n 's/.*commit \([0-9a-f]\{40\}\).*/\1/p')
TAG=$(sed 's/.*://' lean-toolchain)
[ -n "$COMMIT" ] || { echo "leanrt: no commit in 'lean --version'" >&2; exit 1; }
CACHE=${HPL_LEANRT_CACHE:-$HOME/.cache/hpl-leanrt}
case $LTOV in thin|full|"") ;; *) echo "leanrt: --lto takes thin or full" >&2; exit 2 ;; esac
LTO=${LTOV:+-lto-$LTOV}
PATCHES=("$ROOT"/runtime/leanrt/patches/*.patch)
DIR=$CACHE/${TAG}-${COMMIT:0:12}-$(cat "$0" "$ROOT"/runtime/leanrt/patches/* | sha256sum | cut -c1-12)$LTO
if [ -f "$DIR/libleanrt.a" ] && [ -f "$DIR/libuv.a" ]; then
  [ -z "$DIRONLY" ] || { echo "$DIR"; exit 0; }
  echo "leanrt dir=$DIR cached=1"; exit 0
fi
DL=$CACHE/dl; mkdir -p "$DL"
W=$(mktemp -d "$CACHE/build.XXXXXX")
log() { echo "leanrt: $*" >&2; }

L4=$DL/lean4-$COMMIT
if [ ! -d "$L4/src/runtime" ]; then
  log "fetching the Lean source at $TAG ($COMMIT)"
  git clone -q --depth 1 --filter=blob:none --sparse --branch "$TAG" https://github.com/leanprover/lean4 "$W/lean4" 2> /dev/null
  git -C "$W/lean4" sparse-checkout set --no-cone /src/runtime/ /src/include/ /src/util/ /src/CMakeLists.txt /CMakeLists.txt \
    /flake.nix /.github/workflows/ci.yml
  [ "$(git -C "$W/lean4" rev-parse HEAD)" = "$COMMIT" ] || { echo "leanrt: tag $TAG is not the toolchain's commit $COMMIT" >&2; exit 1; }
  mv "$W/lean4" "$L4"
fi
MI_TAG=$(awk '/FetchContent_Declare\(/{m=0} /^ *mimalloc$/{m=1} m&&/GIT_TAG/{print $2; exit}' "$L4/CMakeLists.txt")
LLVM_URL=$(grep -o '"llvm-url": "[^"]*x86_64-linux-gnu[^"]*"' "$L4/.github/workflows/ci.yml" | head -1 | sed 's/.*: "//; s/"$//')
UV_VER=$(awk '/[A-Za-z]+ = [A-Za-z.]*libuv\.overrideAttrs/{m=1} m&&/version = "/{gsub(/[";]/, "", $3); print $3; exit}' "$L4/flake.nix")
[ -n "$MI_TAG" ] && [ -n "$LLVM_URL" ] && [ -n "$UV_VER" ] || { echo "leanrt: could not read mimalloc tag ($MI_TAG), lean-llvm url ($LLVM_URL) or libuv version ($UV_VER) from the Lean source" >&2; exit 1; }
fetch() { [ -s "$DL/$1" ] || { log "fetching $2"; curl -fsSL -o "$DL/$1.part" "$2"; mv "$DL/$1.part" "$DL/$1"; }; }
LLVM_NAME=$(basename "$(dirname "$LLVM_URL")")
fetch "lean-llvm-$LLVM_NAME.tar.zst" "$LLVM_URL"
fetch "mimalloc-$MI_TAG.tar.gz" "https://github.com/microsoft/mimalloc/archive/refs/tags/$MI_TAG.tar.gz"
fetch "libuv-v$UV_VER.tar.gz" "https://github.com/libuv/libuv/archive/refs/tags/v$UV_VER.tar.gz"
LL=$DL/lean-llvm-$LLVM_NAME
if [ ! -d "$LL/include/c++/v1" ]; then
  mkdir -p "$W/ll"
  zstd -dc "$DL/lean-llvm-$LLVM_NAME.tar.zst" | tar x -C "$W/ll" --strip-components 1 --wildcards 'lean-llvm/include/c++' \
    'lean-llvm/include/x86_64-unknown-linux-gnu' 'lean-llvm/lib/clang/*/include'
  mv "$W/ll" "$LL"
fi
RES=$(ls -d "$LL"/lib/clang/*); TRIPLE_INC=$LL/include/x86_64-unknown-linux-gnu/c++/v1
mkdir -p "$W/mi" "$W/uv"; tar xzf "$DL/mimalloc-$MI_TAG.tar.gz" -C "$W/mi" --strip-components 1; tar xzf "$DL/libuv-v$UV_VER.tar.gz" -C "$W/uv" --strip-components 1
CLANG_VER=$("$T/bin/clang" --version | head -1)
case "$CLANG_VER" in *"version ${LLVM_NAME%%-*} "*) ;; *) echo "leanrt: the toolchain's clang ($CLANG_VER) is not lean-llvm $LLVM_NAME" >&2; exit 1 ;; esac
GMP=$(nix build nixpkgs#gmp.dev --no-link --print-out-paths 2> /dev/null | head -1)/include
GMP_VER=$(sed -n 's/^#define __GNU_MP_VERSION\(_MINOR\|_PATCHLEVEL\)\? *\([0-9]*\).*/\2/p' "$GMP/gmp.h" | paste -sd.)
grep -aq "$GMP_VER" "$T/lib/libgmp.a" || { echo "leanrt: nixpkgs gmp.h is $GMP_VER, not the toolchain's libgmp.a version" >&2; exit 1; }
GLIBC_INC=$(echo | cc -E -v -x c - 2>&1 | sed -n '/^#include <...>/,/^End/p' | grep '^ /.*glibc' | head -1 | sed 's/^ //')
[ -d "$GLIBC_INC" ] || { echo "leanrt: no glibc include directory in cc's search path" >&2; exit 1; }
mkdir -p "$W/gen"; echo "#define LEAN_GITHASH \"$COMMIT\"" > "$W/gen/githash.h"
SRC=$W/src; cp -r "$L4/src" "$SRC"
for p in "${PATCHES[@]}"; do
  patch -d "$W" -p1 --fuzz=0 --forward --batch -s --dry-run < "$p" > /dev/null && patch -d "$W" -p1 --fuzz=0 --forward --batch -s < "$p" ||
    { echo "leanrt: $p does not apply to the runtime of Lean $TAG: rewrite it against that source (build kept in $W)" >&2; exit 1; }
done

CXX=("$T/bin/clang" -nostdinc -nostdinc++ -isystem "$TRIPLE_INC" -isystem "$LL/include/c++/v1" -isystem "$RES/include" -idirafter "$GLIBC_INC"
  -D LEAN_USE_GMP -Wall -Wextra -std=c++20 -D LEAN_MMAP -ffp-contract=off -D LEAN_MULTI_THREAD '-DLEAN_BUILD_TYPE="Release"'
  -DLEAN_EXPORTING -D__CLANG__ -fPIC -ftls-model=initial-exec -fvisibility=hidden -fvisibility-inlines-hidden -O3 -DNDEBUG
  -I "$SRC" -I "$W/gen" -I "$T/include" -I "$GMP" -I "$W/uv/include" -ftls-model=local-exec -w
  -ffunction-sections -fdata-sections ${LTO:+-flto=$LTOV})
RT=$(awk '/^ *RUNTIME_OBJS$/{m=1; next} m&&/^\)/{exit} m{print $1}' "$L4/src/runtime/CMakeLists.txt")
[ -n "$RT" ] || { echo "leanrt: no RUNTIME_OBJS in src/runtime/CMakeLists.txt" >&2; exit 1; }
mkdir -p "$W/rt"
"${CXX[@]}" -I "$W/mi/include" -I "$W/mi/src" -DMI_SHARED_LIB -DMI_SHARED_LIB_EXPORT -O3 -DNDEBUG -DMI_WIN_NOREDIRECT \
  -DMI_MAX_ALIGN_SIZE=8 -Wno-unused-function -Wno-deprecated -DMI_SECURE=0 -ftls-model=local-exec \
  -c "$SRC/runtime/mimalloc.cpp" -o "$W/rt/mimalloc.cpp.o" & pids=($!)
for f in $RT; do
  o=$W/rt/${f//\//_}.o
  case $f in openssl.cpp|cadical.cpp) (cd "$W/rt" && ar x "$T/lib/lean/libleanrt.a" "$f.o"); continue ;; esac
  "${CXX[@]}" -c "$SRC/runtime/$f" -o "$o" & pids+=($!)
  [ ${#pids[@]} -lt 3 ] || { wait "${pids[0]}"; pids=("${pids[@]:1}"); }
done
for p in "${pids[@]}"; do wait "$p"; done

cmake -S "$W/uv" -B "$W/uvb" -DCMAKE_BUILD_TYPE=None -DLIBUV_BUILD_SHARED=OFF -DLIBUV_BUILD_TESTS=OFF -DLIBUV_BUILD_BENCH=OFF \
  -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DCMAKE_C_COMPILER=cc -DCMAKE_C_FLAGS="-O2 -ffunction-sections -fdata-sections -ffile-prefix-map=$W/uv=libuv" -Wno-dev \
  > "$W/uv.log" 2>&1 && cmake --build "$W/uvb" -j 3 >> "$W/uv.log" 2>&1 || { tail -5 "$W/uv.log" >&2; echo "leanrt: libuv build failed ($W/uv.log)" >&2; exit 1; }

syms() { if [ -n "$LTO" ] && [ "$1" = "$W/out/libleanrt.a" ]; then nm --print-armap "$1" 2> /dev/null | sed -n 's/^\([^ ]*\) in .*/\1/p' | sort -u
  else nm -g --defined-only "$1" 2> /dev/null | awk 'NF==3 && $2 ~ /[TDBRVW]/ {print $3}' | sort -u; fi; }
mkdir -p "$W/out"; (cd "$W/rt" && ${LTO:+"$T/bin/llvm-"}ar rcsD "$W/out/libleanrt.a" ./*.o); cp "$W/uvb/libuv.a" "$W/out/libuv.a"
for a in libleanrt.a libuv.a; do
  old=$T/lib/lean/$a; [ -f "$old" ] || old=$T/lib/$a
  miss=$(comm -23 <(syms "$old") <(syms "$W/out/$a") | grep -vx free_sized | sed -E 's/B[0-9]+nqe[0-9]+/Bnqe/g' | grep -vxF -f <(cat /dev/null "$ROOT"/runtime/leanrt/patches/*.gone 2> /dev/null | sed -E 's/B[0-9]+nqe[0-9]+/Bnqe/g') | { [ -z "$LTO" ] && cat || grep -vx 'DW\.ref\.__gxx_personality_v0'; } | head -5 | tr '\n' ' ' || true)
  [ -z "$miss" ] || { echo "leanrt: $a lacks the toolchain's symbols: $miss(build kept in $W)" >&2; exit 1; }
done
printf 'lean=%s commit=%s lean-llvm=%s mimalloc=%s libuv=%s gmp.h=%s glibc-include=%s\n' "$TAG" "$COMMIT" "$LLVM_NAME" "$MI_TAG" "$UV_VER" "$GMP_VER" "$GLIBC_INC" > "$W/out/BUILD"
mv -T "$W/out" "$DIR" 2> /dev/null || [ -f "$DIR/libleanrt.a" ]
rm -rf "$W"
echo "leanrt: built $DIR" >&2
[ -z "$DIRONLY" ] || { echo "$DIR"; exit 0; }
echo "leanrt dir=$DIR members=$(ar t "$DIR/libleanrt.a" | wc -l) uv_members=$(ar t "$DIR/libuv.a" | wc -l)"
