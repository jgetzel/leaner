CLAIM=${CLAIM:-$HOME/.local/bin/claim}
whole() {
  local j n; j=$("$CLAIM" show --json here 2>/dev/null) || return 1
  case $j in *'"exclusive":true'*) return 0 ;; esac
  n=${j#*\"ncpu\":}; n=${n%%[,\}]*}
  case $j in *"\"cores\":$n,"*|*"\"cores\":$n}"*) return 0 ;; esac
  return 1
}
busy() {
  [ -e "$YIELD_PAUSE" ] && { echo "paused: $YIELD_PAUSE exists (touch it to hold the run before its next step, rm it to go on)"; return; }
  case $(date +%H) in 02|03) echo "reserved window 02:00-04:00 (timing jobs)"; return ;; esac
  [ -n "${1:-}" ] && awk -v m="$YIELD_LOAD_STRICT" '$1 > m {f=1} END{exit !f}' /proc/loadavg && { echo "load over $YIELD_LOAD_STRICT for a strict step"; return; }
  whole && { echo "a whole-machine claim (timing) is waiting or active"; return; }
  awk -v m="$YIELD_LOAD" '$1 > m {print "load " $1}' /proc/loadavg
}
wait_free() {
  while [ -n "$(busy "${1:-}")" ]; do
    [ $(( $(date +%s) - t0 )) -gt "$YIELD_WAIT" ] && return 1
    sleep 60
  done
}
stopped=0
yield_run() {
  local log=$1 pid st=0 t=0; shift
  setsid "$@" >> "$log" 2>&1 & pid=$!
  trap 'kill -CONT -- -$pid 2>/dev/null; kill -TERM -- -$pid 2>/dev/null; exit 143' TERM INT HUP
  while kill -0 "$pid" 2>/dev/null; do
    if whole; then [ $st = 0 ] && { kill -STOP -- -"$pid" 2>/dev/null; st=1; t=$(date +%s); }
    elif [ $st = 1 ]; then kill -CONT -- -"$pid" 2>/dev/null; st=0; stopped=$((stopped + $(date +%s) - t)); fi
    sleep 2
  done
  [ $st = 1 ] && stopped=$((stopped + $(date +%s) - t))
  wait "$pid"; local rc=$?; trap - TERM INT HUP; return $rc
}
