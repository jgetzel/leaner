#!/usr/bin/env bash
#
set -euo pipefail
shopt -s inherit_errexit
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
[ -n "${HPL_CROSS_SHELL:-}" ] || exec nix develop "$ROOT#cross" -c bash "$0" "$@"
J=3
[ "${1:-}" != -j ] || { J=${2:?cross: -j needs a number}; shift 2; }
cmd=${1:-}; T=${2:-}; V=${T//-/_}
cv=HPL_CROSS_${V}_CC; [ -n "${!cv:-}" ] || { echo "cross: no target '$T' (x86_64-linux aarch64-linux armv7-linux)" >&2; exit 2; }
CC=${!cv}; v=HPL_CROSS_${V}_CXX; CXX=${!v}
v=HPL_CROSS_${V}_GMP; GMP_INC=${!v%%:*}; GMP_LIB=${!v##*:}
v=HPL_CROSS_${V}_UV; UV_INC=${!v%%:*}; UV_LIB=${!v##*:}
LT=$(lean --print-prefix)
COMMIT=$(lean --version | sed -n 's/.*commit \([0-9a-f]\{40\}\).*/\1/p')
CACHE=${HPL_LEANRT_CACHE:-$HOME/.cache/hpl-leanrt}
L4=$CACHE/dl/lean4-$COMMIT
log() { echo "cross: $*" >&2; }
LEAN32=$(sed -n '/^#if UINTPTR_MAX == UINT32_MAX && !defined(LEAN_EMSCRIPTEN)$/,/^#endif$/p' "$ROOT/Hpl/Back/RtC.lean")
[ -n "$LEAN32" ] || { echo "cross: no '#if UINTPTR_MAX == UINT32_MAX && !defined(LEAN_EMSCRIPTEN)' block in Hpl/Back/RtC.lean (RtC.lean32)" >&2; exit 1; }
SELF=$(cat "$0" "$ROOT"/runtime/leanrt/patches/* <(echo "$LEAN32") | sha256sum | cut -c1-12)

LIBS="Std Init"
modc() {
  local L=$1 D=$CACHE/${1,,}c-${COMMIT:0:12}-v1
  if [ ! -f "$D/DONE" ]; then
    log "writing $L's C ($LT/src/lean, $J at a time)"
    local W; W=$(mktemp -d "$CACHE/${L,,}c.XXXXXX")
    (cd "$LT/src/lean" && { echo "$L.lean"; find "$L" -name '*.lean'; } | sort) > "$W/mods"
    LEAN_PATH=$LT/lib/lean xargs -P "$J" -I{} sh -c 'mkdir -p "$(dirname "$1/c/$2")" && lean -R "$3" -c "$1/c/${2%.lean}.c" "$3/$2" > "$1/c/${2%.lean}.log" 2>&1 || { echo "cross: lean -c $2 failed ($1/c/${2%.lean}.log)" >&2; exit 255; }' _ "$W" {} "$LT/src/lean" < "$W/mods"
    touch "$W/c/DONE"; mv -T "$W/c" "$D" 2> /dev/null || [ -f "$D/DONE" ]
    rm -rf "$W"
  fi
  echo "$D"
}

lib() {
  local DIR=$CACHE/cross-$T-${COMMIT:0:12}-$SELF
  if [ -f "$DIR/DONE" ]; then echo "$DIR"; return; fi
  [ -d "$L4/src/runtime" ] || "$ROOT/runtime/leanrt/leanrt.sh" --dir > /dev/null
  local W; W=$(mktemp -d "$CACHE/cross-build.XXXXXX")
  local MI_TAG; MI_TAG=$(awk '/FetchContent_Declare\(/{m=0} /^ *mimalloc$/{m=1} m&&/GIT_TAG/{print $2; exit}' "$L4/CMakeLists.txt")
  mkdir -p "$W/mi" "$W/gen" "$W/rt" "$W/out/include"
  local MINMAX=builtin
  if ! printf 'double f(double a, double b) { return __builtin_elementwise_minimum(a, b); }\ndouble g(double a, double b) { return __builtin_elementwise_maximum(a, b); }\n' | "$CC" -x c -O2 -c - -o /dev/null 2> /dev/null; then
    MINMAX=fallback; mkdir -p "$W/out/include/lean"
    sed 's/__has_builtin(__builtin_elementwise_\(minimum\|maximum\))/0/' "$LT/include/lean/lean.h" > "$W/out/include/lean/lean.h"
    log "$CC cannot lower f64 minimum/maximum: lean.h's fallback for $T"
  fi
  tar xzf "$CACHE/dl/mimalloc-$MI_TAG.tar.gz" -C "$W/mi" --strip-components 1
  echo "#define LEAN_GITHASH \"$COMMIT\"" > "$W/gen/githash.h"
  cp -r "$L4/src" "$W/src"
  for p in "$ROOT"/runtime/leanrt/patches/*.patch; do patch -d "$W" -p1 --fuzz=0 --forward --batch -s < "$p"; done
  local CXXF=(-std=c++20 -O3 -DNDEBUG -D LEAN_USE_GMP -D LEAN_MMAP -ffp-contract=off -D LEAN_MULTI_THREAD '-DLEAN_BUILD_TYPE="Release"'
    -DLEAN_EXPORTING -fPIC -fvisibility=hidden -fvisibility-inlines-hidden -ffunction-sections -fdata-sections -w
    -I "$W/src" -I "$W/gen" -I "$W/out/include" -I "$LT/include" -I "$GMP_INC" -I "$UV_INC")
  local RT; RT=$(awk '/^ *RUNTIME_OBJS$/{m=1; next} m&&/^\)/{exit} m{print $1}' "$L4/src/runtime/CMakeLists.txt" | grep -vx openssl.cpp)
  log "compiling Lean's runtime for $T"
  compile() { local src=$1 o=$2; shift 2; "$CXX" "${CXXF[@]}" "$@" -c "$src" -o "$o" 2> "$o.log" || { echo "cross: $src: $(head -3 "$o.log")" >&2; return 1; }; }
  local pids=() f
  compile "$W/src/runtime/mimalloc.cpp" "$W/rt/mimalloc.o" -I "$W/mi/include" -I "$W/mi/src" -DMI_SHARED_LIB -DMI_SHARED_LIB_EXPORT \
    -DMI_WIN_NOREDIRECT -DMI_MAX_ALIGN_SIZE=8 -DMI_SECURE=0 & pids+=($!)
  for f in $RT; do
    compile "$W/src/runtime/$f" "$W/rt/$(echo "$f" | tr / _).o" & pids+=($!)
    [ ${#pids[@]} -lt "$J" ] || { wait "${pids[0]}"; pids=("${pids[@]:1}"); }
  done
  for f in "${pids[@]}"; do wait "$f"; done
  { echo '#include <lean/lean.h>'; echo "$LEAN32"; } > "$W/out/lean32.h"
  llvm-ar rcs "$W/out/libleanrt.a" "$W"/rt/*.o
  local L IC
  for L in $LIBS; do
    IC=$(modc "$L")
    log "compiling $L for $T"
    mkdir -p "$W/$L"
    (cd "$IC" && find . -name '*.c' | sort) |
      xargs -P "$J" -I{} sh -c 'o=$(echo "$1" | sed "s|^./||; s|/|_|g; s|\.c$|.o|"); "$2" -c -O3 -DNDEBUG -fPIC -ffunction-sections -fdata-sections -w -I "$7" -I "$3" -include "$4" "$5/$1" -o "$6/$o" || exit 255' _ {} "$CC" "$LT/include" "$W/out/lean32.h" "$IC" "$W/$L" "$W/out/include"
    llvm-ar rcs "$W/out/lib$L.a" "$W/$L"/*.o
  done
  touch "$W/out/DONE"
  printf 'target=%s commit=%s cc=%s gmp=%s uv=%s mimalloc=%s minmax=%s\n' "$T" "$COMMIT" "$CC" "$GMP_LIB" "$UV_LIB" "$MI_TAG" "$MINMAX" > "$W/out/BUILD"
  mv -T "$W/out" "$DIR" 2> /dev/null || [ -f "$DIR/DONE" ]
  rm -rf "$W"
  echo "$DIR"
}

case $cmd in
  lib) d=$(lib); echo "cross lib target=$T dir=$d";;
  cc)
    [ $# -ge 4 ] || { echo "usage: runtime/leanrt/cross.sh [-j N] cc T IN.c OUT [MORE.c..]" >&2; exit 2; }
    d=$(lib); out=$4; objs=(); i=0
    for c in "$3" "${@:5}"; do
      inc=(); grep -qxF '#if UINTPTR_MAX == UINT32_MAX && !defined(LEAN_EMSCRIPTEN)' "$c" || inc=(-include "$d/lean32.h")
      "$CC" -O3 -DNDEBUG ${HPL_CROSS_CFLAGS:-} -I "$d/include" -I "$LT/include" "${inc[@]}" -c "$c" -o "$out.$i.o"; objs+=("$out.$i.o"); i=$((i + 1))
    done
    "$CXX" "${objs[@]}" -o "$out" -L"$d" -Wl,--start-group $(for L in $LIBS; do echo "-l$L"; done) -lleanrt -Wl,--end-group -L"$GMP_LIB" -lgmp -L"$UV_LIB" -luv \
      -Wl,-rpath,"$GMP_LIB":"$UV_LIB" -Wl,--gc-sections -lpthread -lm -ldl
    rm "${objs[@]}";;
  run)
    shift 2
    ulimit -c 0
    case $T in armv7-linux) exec qemu-arm "$@";; aarch64-linux) exec qemu-aarch64 "$@";; *) exec "$@";; esac;;
  *) echo "usage: runtime/leanrt/cross.sh [-j N] lib|cc|run T ..." >&2; exit 2;;
esac
