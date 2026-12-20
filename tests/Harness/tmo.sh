tmo() {
  local rc=0 lim=${STEP_TIMEOUT:-600}
  timeout "$lim" "$@" || rc=$?
  if [ "$rc" = 124 ]; then echo "FAIL: $(echo "${*:1:6}" | sed 's|[^ ]*/||g'): timed out after ${lim}s" >&2; exit 1; fi
  if [ "$rc" = 137 ]; then echo "FAIL: $(echo "${*:1:6}" | sed 's|[^ ]*/||g'): killed (exit 137; out of memory under HPL_MEM_MAX=${HPL_MEMCAP:-none}?)" >&2; fi
  return "$rc"
}
