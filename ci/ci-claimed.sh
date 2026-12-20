#!/usr/bin/env bash
set -u
cd "$(dirname "$0")/.."
JOBFILE=${CI_JOBFILE:-${CI_STATE:-$HOME/.cache/hpl-ci}/claimed.pids}; GRACE=${CI_KILL_GRACE:-5}
cancel() {
  local pg
  [ -z "${watch:-}" ] || kill "$watch" 2> /dev/null
  read -r pg < "$JOBFILE" 2> /dev/null || return 0
  kill -TERM -- "-$pg" 2> /dev/null
  sleep "$GRACE"
  kill -KILL -- "-$pg" 2> /dev/null
  rm -f "$JOBFILE"
}
if [ "${1:-}" = --cancel ]; then cancel; exit 0; fi
mkdir -p "$(dirname "$JOBFILE")"
trap 'cancel; exit 143' TERM INT HUP
setsid "${CLAIM:-$HOME/.local/bin/claim}" run --cores "${CI_CORES:-8}" --mem "${CI_MEM:-16}" --who "${CI_WHO:-hpl-ci}" -- ${CI_CMD:-ci/ci-run.sh} "$@" -j '{cores}' &
job=$!
echo "$job" > "$JOBFILE"
setsid bash -c 'while s=$(ps -o stat= -p "$1" 2> /dev/null); [ -n "$s" ] && [ "${s#Z}" = "$s" ]; do sleep 2; done
  kill -TERM -- "-$2" 2> /dev/null; sleep "$3"; kill -KILL -- "-$2" 2> /dev/null; [ "$(cat "$4" 2> /dev/null)" != "$2" ] || rm -f "$4"' _ "$$" "$job" "$GRACE" "$JOBFILE" &
watch=$!
wait "$job"; rc=$?
kill "$watch" 2> /dev/null
kill -TERM -- "-$job" 2> /dev/null
rm -f "$JOBFILE"
tf=$(mktemp); times > "$tf"
awk -v w=$SECONDS -v rc=$rc 'NR==2 { split($1,u,/[ms]/); split($2,s,/[ms]/); c=u[1]*60+u[2]+s[1]*60+s[2]; printf "ci-claimed cpu_secs=%.0f wall_secs=%d avg_cores=%.2f rc=%d\n", c, w, c/(w?w:1), rc }' "$tf" >&2; rm -f "$tf"
exit $rc
