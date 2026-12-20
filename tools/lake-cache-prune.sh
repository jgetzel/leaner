#!/usr/bin/env bash
set -euo pipefail
dry=0
[ "${1:-}" = -n ] && { dry=1; shift; }
dir=${LAKE_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/lake}
cap=${1:-${HPL_LAKE_CACHE_GB:-100}}
age=${2:-2}
[ -d "$dir/artifacts" ] || exit 0
total=$(du -sb "$dir/artifacts" | cut -f1)
limit=$((cap * 1024 * 1024 * 1024))
freed=0 n=0
while read -r _ s p; do
  [ "$total" -le "$limit" ] && break
  [ $dry = 1 ] || rm -f -- "$p"
  total=$((total - s)) freed=$((freed + s)) n=$((n + 1))
done < <(find "$dir/artifacts" -type f -links 1 -mmin +$((age * 1440)) -printf '%T@ %s %p\n' | sort -n)
echo "lake-cache-prune: $dir: $( [ $dry = 1 ] && echo would remove || echo removed ) $n unlinked artifacts older than $age days, $((freed >> 30)) GiB; $((total >> 30)) GiB left (cap $cap GiB)"
