#!/usr/bin/env bash
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
[ -n "${HPL_NIX_ENV:-}" ] || exec nix develop "$root" -c "$0" "$@"
usage() { echo "usage: ci/check.sh [-j N] cdiff REV [cdiff.sh options] | self | all REV [cdiff.sh options]" >&2; exit 2; }
J=
[ "${1:-}" != -j ] || { J=${2:?check: -j needs a number}; shift 2; }
self() {
  local t0=$SECONDS out
  lake build leaner > .lake/check-self.log 2>&1 || { tail -5 .lake/check-self.log; echo "check self: FAIL stage 1 does not build secs=$((SECONDS-t0))"; return 1; }
  bootstrap/bootstrap.sh stage2 .lake/build/bin/leaner > .lake/check-self-stage2.log 2>&1 || { grep -m 5 -E ': error: |^- hpl/' .lake/check-self-stage2.log || tail -5 .lake/check-self-stage2.log; echo "check self: FAIL stage 2 does not build log=$root/.lake/check-self-stage2.log secs=$((SECONDS-t0))"; return 1; }
  out=$(cd tests/corpus/real/lean && ../../../../bootstrap/compare.sh files ${J:+-j "$J"} ../../../../.lake/build/bin/leaner ../../../../.lake/boot/stage2/.lake/build/bin/leaner *.lean); local rc=$?
  grep '^differ' <<< "$out"
  echo "check self: $([ $rc = 0 ] && echo ok || echo FAIL) stage2=ok $(tail -1 <<< "$out" | sed 's/^compare: //') secs=$((SECONDS-t0))"
  return $rc
}
cdiff() { local r; r=$(ci/cdiff.sh "$1" ${J:+-j "$J"} "${@:2}"); local rc=$?; echo "$r"; echo "check cdiff: $([ $rc = 0 ] && echo ok || echo FAIL) $(head -1 <<< "$r" | sed 's/^cdiff //; s/ out=.*//')"; return $rc; }
case ${1:-} in
  cdiff) shift; [ $# -ge 1 ] || usage; cdiff "$@"; exit ;;
  self) self; exit ;;
  all) shift; [ $# -ge 1 ] || usage; rc=0; cdiff "$@" || rc=1; self || rc=1; echo "check all: $([ $rc = 0 ] && echo ok || echo FAIL)"; exit $rc ;;
  *) usage ;;
esac
