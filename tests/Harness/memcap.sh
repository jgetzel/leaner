if [ -z "${HPL_MEMCAP:-}" ]; then
  export HPL_MEMCAP=${HPL_MEM_MAX:-12G}
  if [ "$HPL_MEMCAP" = off ]; then :
  elif systemd-run --user --scope -q true 2> /dev/null; then
    exec systemd-run --user --scope -q -p MemoryMax="$HPL_MEMCAP" -p MemorySwapMax=0 ${HPL_CPU_MAX:+-p CPUQuota="$HPL_CPU_MAX"} -p OOMPolicy=continue -- bash -c '
      bash "$0" "$@"; rc=$?
      n=$(awk "/^oom_kill /{print \$2}" "/sys/fs/cgroup$(sed -n "s/^0:://p" /proc/self/cgroup)/memory.events")
      [ "${n:-0}" = 0 ] && exit $rc
      echo "FAIL: memcap: $n process(es) of $0 $* killed at the memory limit $HPL_MEMCAP (set HPL_MEM_MAX to change it); the \"exit 137\" or FAIL line above names the command: rerun that input alone" >&2
      [ $rc = 0 ] && rc=1; exit $rc' "$0" "$@"
  else echo "memcap: no working 'systemd-run --user --scope' here: $0 runs WITHOUT a memory limit; watch its memory or run it on a machine with systemd" >&2
  fi
else
  set -E; trap 'memcap_rc=$?; [ $memcap_rc != 137 ] || echo "FAIL: memcap: exit 137 at $0:$LINENO: $BASH_COMMAND (killed; at the memory limit $HPL_MEMCAP if a memcap line follows)" >&2' ERR
fi
