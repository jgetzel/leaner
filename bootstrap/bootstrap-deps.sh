#!/usr/bin/env bash
set -uo pipefail
out=$(realpath -m "$1"); f=$2; top=$PWD
declare -A seen
key() { echo "$out/$(echo "${1#$top}" | tr / _ | sed 's/^_*//')_"; }
roots() { local p; p=$(realpath "$(dirname "$1")"); while :; do echo "$p"; [ "$p" = "$top" ] && break; p=$(dirname "$p"); [ "$p" = / ] && break; done; }
imports() { sed -nE 's/^(public |meta )*import( all)?[[:space:]]+([A-Za-z0-9_.]+).*/\3/p' "$1"; }
inpath() {
  local d; for d in $(echo "${LEAN_PATH:-}" | tr ':' ' '); do [ -f "$d/${1//.//}.olean" ] && return 0; done; return 1; }
paths=""
need() {
  local s=$1 m r rel got lp=""
  for m in $(imports "$s"); do
    rel=${m//.//}.lean; got=
    inpath "$m" && continue
    for r in $(roots "$s"); do [ -f "$r/$rel" ] && { got=$r; break; }; done
    [ -n "$got" ] || { got=$(find tests -path '*/.lake' -prune -o -path "*/$rel" -print 2> /dev/null | sort | sed -n 1p); [ -z "$got" ] || got=$(realpath "${got%/$rel}"); }
    [ -n "$got" ] || continue
    local k; k=$(key "$got"); lp+=":$k"; paths+=":$k"
    build "$got" "$m"; paths+=":$(cat "$k/${m//.//}.olean.deps" 2> /dev/null)"
  done
}
build() {
  local r=$1 m=$2 k o; k=$(key "$r"); o=$k/${m//.//}.olean
  [ -n "${seen[$o]:-}" ] && return; seen[$o]=1
  mkdir -p "$(dirname "$o")"
  exec 8> "$o.lock"; flock 8
  if [ ! -f "$o" ]; then
    local sub; sub=$( cd "$top"; paths=; need "$r/${m//.//}.lean"; echo "$paths" )
    echo "$sub" | tr ':' '\n' | awk 'NF && !s[$0]++' | paste -sd: > "$o.deps"
    ( cd "$r" && LEAN_PATH="$(echo "$sub" | sed 's/^://')${LEAN_PATH:+:$LEAN_PATH}" lean -o "$o" "${m//.//}.lean" > "$o.log" 2>&1 ) || { rm -f "$o" "$o".ir "$o".ir.sig "$o".server "$o".private; echo "bootstrap-deps: $m (root $r) does not build: $o.log" >&2; }
  fi
  flock -u 8; exec 8>&-
}
need "$f"
echo "$paths" | tr ':' '\n' | awk 'NF && !s[$0]++' | paste -sd:
