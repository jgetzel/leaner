#!/usr/bin/env bash
caller=$PATH; PATH=${HPL_BOTH_PATH:-$PATH}
out=; prev=; for a in "$@"; do [ "$prev" = -o ] && out=$a; prev=$a; done
t=$(mktemp -d)
hid() {
  local f=${HPL_BOTH_LOG}.hash.$1 b=$HPL_A; [ $1 = B ] && b=$HPL_B
  [ -s "$f" ] || { local w; w=$(dirname "$HPL_BOTH_LOG")/probe$1; mkdir -p "$w"; echo 'def hplBothProbe (n : Nat) : Nat := n + 1' > "$w/P.lean"
    (cd "$(dirname "$HPL_BOTH_LOG")/../.." && "$b" "${w#$PWD/}/P.lean" -o "$w/P.c" > /dev/null 2>&1); sed -n '1s/.*"hpl":"\([0-9a-f]*\)".*/\1/p' "$w/P.hpli" | head -1 > "$f"; }
  cat "$f"
}
setid() {
  local h o dirs=() d; h=$(hid $1); o=$(hid $([ $1 = A ] && echo B || echo A)); [ -n "$h" ] && [ -n "$o" ] || return 0
  IFS=: read -ra dirs <<< "${LEAN_PATH:-}"; local prev=
  for a in "${ARGS[@]}"; do [ "$prev" = --hpli ] && dirs+=("$a"); prev=$a; done; [ -n "$out" ] && dirs+=("$(dirname "$out")")
  for d in "${dirs[@]}"; do [ -d "$d" ] && find "$d" -maxdepth 2 -name '*.hpli' -print0 2> /dev/null | xargs -0 -r sed -i -E "1s/\"hpl\":\"$o\"/\"hpl\":\"$h\"/"; done
}
ARGS=("$@")
bargs=(); prev=; for a in "$@"; do
  [ "$prev" = --pass-cache ] && a=$a.B
  if [ "$prev" = -T ]; then case $a in check-log=*) unset 'bargs[-1]'; prev=; continue;; oracle-cache=*) a=$a.B;; esac; fi
  bargs+=("$a"); prev=$a; done
setid B; env PATH="$caller" "$HPL_B" "${bargs[@]}" > "$t/out" 2> /dev/null; rb=$?
[ -n "$out" ] && [ -f "$out" ] && mv "$out" "$t/c"
setid A; PATH=$caller "$HPL_A" "$@" > "$t/outA" 2> "$t/errA"; ra=$?
w=
[ $ra = $rb ] || w+=" exit:$ra/$rb"
cmp -s "$t/out" "$t/outA" || w+=" stdout"
if [ -n "$out" ] && { [ -f "$out" ] || [ -f "$t/c" ]; }; then cmp -s "$out" "$t/c" || w+=" c"; fi
printf '%s\t%s\t%s\n' "$([ -z "$w" ] && echo same || echo differ)" "${w:- -}" "$*" >> "$HPL_BOTH_LOG"
cat "$t/outA"; cat "$t/errA" >&2; rm -r "$t"; exit $ra
